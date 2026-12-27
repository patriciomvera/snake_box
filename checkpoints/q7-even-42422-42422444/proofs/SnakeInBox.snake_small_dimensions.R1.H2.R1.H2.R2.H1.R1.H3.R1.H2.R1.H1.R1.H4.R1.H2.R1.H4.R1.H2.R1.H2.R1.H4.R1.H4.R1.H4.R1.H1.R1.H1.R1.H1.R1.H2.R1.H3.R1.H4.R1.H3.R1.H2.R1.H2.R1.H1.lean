import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s40767 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 8191264187117543702566) (lf 57349)) (node (lf 56628540137507) (lf 8412580072309605793816) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912455614661) (lf 9371864833728054919240) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781959) (lf 7305793433487435923464) (lf 16577781959) (lf 16577781959))) (node (node (lf 110511187370117) (lf 3219847) (lf 999907975236354118) (lf 110511187370117)) (node (lf 7449468971) (lf 1008918473160097832) (lf 7449468971) (lf 7449468971)) (node (lf 14966989007) (lf 9371981942711529554020) (lf 14966989007) (lf 14966989007)) (node (lf 974899) (lf 909804096448970764) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 1026915282369413164) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 8412670155297269645356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14966907031) (lf 1103486373316771876) (lf 14966907031) (lf 14966907031)) (node (lf 14093884496544365527102) (lf 108861583982662) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 19059671052) (lf 1117002668079775816) (lf 19059671052) (lf 19059671052)) (node (lf 14161600707) (lf 125357211287616) (lf 14161600707) (lf 14161600707)) (node (lf 15101321435) (lf 747678911131074568) (lf 15101321435) (lf 15101321435)) (node (lf 3375389) (lf 7305658340891777351716) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597573) (lf 3490133) (lf 936849889374634032) (lf 1597573)) (node (lf 26940786647049) (lf 9371954879332323426328) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410416455883) (lf 8412670172889455689804) (lf 120410416455883) (lf 120410416455883)) (node (lf 1876169) (lf 765693309909024780) (lf 1876169) (lf 1876169))) (node (node (lf 5167751181) (lf 774702701744422923) (lf 5167751181) (lf 5167751181)) (node (lf 26941189365801) (lf 1035951066443415592) (lf 26941189365801) (lf 26941189365801)) (node (lf 12396644407632502259728) (lf 134699301928968) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859763) (lf 84672328171546) (lf 1859763) (lf 1859763))) (node (node (lf 116558434312338) (lf 1116992772206690358) (lf 116558434312338) (lf 116558434312338)) (node (lf 69823350956079) (lf 9372062976718496792620) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332287234073) (lf 1103496269055787046) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249018081) (lf 7453223278585886048278) (lf 17249018081) (lf 17249018081))) (node (node (lf 14966579351) (lf 1117009264881107028) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853827) (lf 126457528238156) (lf 117111478853827) (lf 117111478853827)) (node (lf 12986944728738600517712) (lf 675614716802023432) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457321) (lf 792723700276658212) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 891820490707484740) (lf 4630618117)) (node (lf 24741897609229) (lf 12214255656) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162573) (lf 9371981929517390020684) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 7453178237092054122508) (lf 1957999) (lf 1957999))) (node (node (lf 1187979) (lf 100064618266664) (lf 1187979) (lf 1187979)) (node (lf 417827) (lf 9150404810258172526636) (lf 417827) (lf 417827)) (node (lf 15101206673) (lf 1103503963892465676) (lf 15101206673) (lf 15101206673)) (node (lf 17114783975) (lf 909818394126663718) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282159251) (lf 15033491552) (lf 12282159251) (lf 12282159251)) (node (lf 1144019320927797406) (lf 8265042165009354391606) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 122610245001371) (lf 134703329247300) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178761) (lf 7453340372176197894166) (lf 3178761) (lf 3178761))) (node (node (lf 2617548835) (lf 1117018060974129252) (lf 2617548835) (lf 2617548835)) (node (lf 8412634141899923931268) (lf 136354475212896) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504023779) (lf 828753600028393480) (lf 15504023779) (lf 15504023779)) (node (lf 3391797) (lf 891802892078989348) (lf 3391797) (lf 3391797)))) (node (node (node (lf 319495) (lf 3285391) (lf 7674728344649111994430) (lf 319495)) (node (lf 103915728511141) (lf 15301640232) (lf 103915728511141) (lf 103915728511141)) (node (lf 990906280989769868) (lf 8486511200076538052698) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17114718383) (lf 7453277316283856453644) (lf 17114718383) (lf 17114718383))) (node (node (lf 1140957193) (lf 126452897726504) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957911) (lf 7527172396562072010796) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544200349672429731908) (lf 1103472078725873686) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1007725) (lf 108864000393286) (lf 1007725) (lf 1007725))) (node (node (lf 12416393365) (lf 900825483422728203) (lf 12416393365) (lf 12416393365)) (node (lf 12953526449) (lf 9150566945342316298294) (lf 12953526449) (lf 12953526449)) (node (lf 761941) (lf 134703731114058) (lf 761941) (lf 761941)) (node (lf 3326223) (lf 828753601236353050) (lf 3326223) (lf 3326223))) (node (node (lf 55528357437477) (lf 8043555118842196099096) (lf 55528357437477) (lf 55528357437477)) (node (lf 15503794375) (lf 9150539929242110165056) (lf 15503794375) (lf 15503794375)) (node (lf 1603340847750348836) (lf 7305703361494888349704) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3408193) (lf 855785095410728998) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548869) (lf 3342667) (lf 1071947978161979430) (lf 548869)) (node (lf 88859811120685952419553286) (lf 9150485864056349065240) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912455614601) (lf 9150539933640156676168) (lf 114912455614601) (lf 114912455614601)) (node (lf 127008828350631) (lf 7674737322161552801800) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 900803497552822404) (lf 3441021) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11879702699) (lf 981901273039798312) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 630578722877046792) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 738672812193251350) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 12214255627) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297241) (lf 8265123224305089069100) (lf 136901614297241) (lf 136901614297241)) (node (lf 122059885166742) (lf 1103496268921569316) (lf 122059885166742) (lf 122059885166742)) (node (lf 140204310257855) (lf 999910177883537482) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6375596059) (lf 954875276826345483) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 112163608428616) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114603743) (lf 855765302188163080) (lf 17114603743) (lf 17114603743)) (node (lf 3490077) (lf 6494019616045590200356) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3277145) (lf 7674728336952530599984) (lf 1204363)) (node (lf 1400875) (lf 819749693805658152) (lf 1400875) (lf 1400875)) (node (lf 14698520779) (lf 8265123241897275113548) (lf 14698520779) (lf 14698520779)) (node (lf 16040878283) (lf 882786900220870668) (lf 16040878283) (lf 16040878283))) (node (node (lf 774698310208405636) (lf 864774695634010123) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11215841098488869093392) (lf 1144039658134208552) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027448525) (lf 1103472078054785036) (lf 14027448525) (lf 14027448525)) (node (lf 2007269) (lf 855774099086491684) (lf 2007269) (lf 2007269))) (node (node (lf 1237015) (lf 12886040640) (lf 1237015) (lf 1237015)) (node (lf 106115691372719) (lf 116560447045686) (lf 106115691372719) (lf 106115691372719)) (node (lf 12691900407449987383320) (lf 1103492970789290026) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 17248821441) (lf 6494019608349008805910) (lf 17248821441) (lf 17248821441))) (node (node (lf 15101075615) (lf 1008926172627337306) (lf 15101075615) (lf 15101075615)) (node (lf 125908377182403) (lf 123159530176596) (lf 125908377182403) (lf 125908377182403)) (node (lf 1585320401323098192) (lf 693629115311538184) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3260715) (lf 909828290805055524) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074084997) (lf 3391845) (lf 936857586492899398) (lf 11074084997)) (node (lf 59926672416781) (lf 981884780365135912) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724082885) (lf 9150566961834990714964) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958119) (lf 7010501415318493364236) (lf 1958119) (lf 1958119))) (node (node (lf 1695889) (lf 327691) (lf 1695889) (lf 1695889)) (node (lf 100067571941522) (lf 112161729380396) (lf 100067571941522) (lf 100067571941522)) (node (lf 6107586579) (lf 134701315686438) (lf 6107586579) (lf 6107586579)) (node (lf 16577781943) (lf 101166479474730) (lf 16577781943) (lf 16577781943))) (node (node (lf 48929945346057) (lf 15301959780) (lf 48929945346057) (lf 48929945346057)) (node (lf 21475369008) (lf 8043699250522946633782) (lf 21475369008) (lf 21475369008)) (node (lf 999920078253801626) (lf 16443179096) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293449) (lf 882787996242837526) (lf 3293449) (lf 3293449))) (node (node (lf 11208532131) (lf 1144040758250029158) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 136354877866086) (lf 1630279) (lf 1630279)) (node (lf 1892579) (lf 7453232278088559411208) (lf 1892579) (lf 1892579)) (node (lf 3522869) (lf 8191264186018032074788) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1368199) (lf 3359091) (lf 7674755366246876266558) (lf 1368199)) (node (lf 846773498580123812) (lf 900825483422728232) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5436465227) (lf 9150612001129799385178) (lf 5436465227) (lf 5436465227)) (node (lf 1958097) (lf 882806691430170636) (lf 1958097) (lf 1958097))) (node (node (lf 5435957257) (lf 819749693805658123) (lf 5435957257) (lf 5435957257)) (node (lf 101717107859607) (lf 8412616112101741101100) (lf 101717107859607) (lf 101717107859607)) (node (lf 1531274456747122756) (lf 1103492969447112726) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 2105589) (lf 130854232948846) (lf 2105589) (lf 2105589))) (node (node (lf 1269787) (lf 918844284206678088) (lf 1269787) (lf 1269787)) (node (lf 9445602264933595545776) (lf 9371954895824997842998) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 14832853197) (lf 134706147213400) (lf 14832853197) (lf 14832853197)) (node (lf 3277079) (lf 909828290133966874) (lf 3277079) (lf 3277079))) (node (node (lf 88255274378863047984037892) (lf 100065759117336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 8486484164185122619456) (lf 1646665) (lf 1646665)) (node (lf 1099004218327990436) (lf 855785093397463048) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3547567) (lf 936849888703545382) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3178833) (lf 909828291207708714) (lf 286739)) (node (lf 819750800901554310) (lf 8412634115505134338072) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490495625) (lf 8412724213885960978504) (lf 13490495625) (lf 13490495625)) (node (lf 9076870067985174806694) (lf 936823495189987336) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 221195) (lf 3359103) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 1117009263874179112) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 1103473177297993736) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 855766402505097238) (lf 2023669) (lf 2023669))) (node (node (lf 14161207443) (lf 900819990092513334) (lf 14161207443) (lf 14161207443)) (node (lf 1116998273120780440) (lf 9371927868729675431980) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1108007568218308758) (lf 1103512761596231716) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1153061708849987774) (lf 122055723565144) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1302683) (lf 1117004866834595916) (lf 1302683) (lf 1302683)) (node (lf 55530505183301) (lf 125357748158536) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967070927) (lf 936830095480979464) (lf 14967070927) (lf 14967070927)) (node (lf 3309861) (lf 7674611236765148987428) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3440987) (lf 936845485422542896) (lf 1597587)) (node (lf 1342097980609806346) (lf 918828887084204072) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 8043708269824413548682) (lf 9371927886321861476428) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15973761226) (lf 81373256417292) (lf 15973761226) (lf 15973761226))) (node (node (lf 918828891447050372) (lf 981868287690473483) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953460911) (lf 100067101294636) (lf 12953460911) (lf 12953460911)) (node (lf 123709085556937) (lf 1103478675124649996) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147495) (lf 936838892379308068) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256632912558071889926) (lf 13691314252) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 140200686117023) (lf 126456051843126) (lf 140200686117023) (lf 140200686117023)) (node (lf 104576584825608357357961242) (lf 1103489672657010736) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3252619) (lf 765694405930991638) (lf 3252619) (lf 3252619))) (node (node (lf 15101075601) (lf 1026943869403299936) (lf 15101075601) (lf 15101075601)) (node (lf 125908377215173) (lf 139652204838996) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101321425) (lf 828752500516749320) (lf 15101321425) (lf 15101321425)) (node (lf 3440941) (lf 1071957877390688292) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221601413) (lf 3539301) (lf 111063023157322) (lf 13221601413)) (node (lf 11068532857727317475340) (lf 1116992771199516712) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 112713566560397) (lf 9371954912317672259668) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 8781388846397831544844) (lf 17114718439) (lf 17114718439))) (node (node (lf 1302663) (lf 112159246352424) (lf 1302663) (lf 1302663)) (node (lf 2523172) (lf 125355869110316) (lf 2523172) (lf 2523172)) (node (lf 14295916691) (lf 134703328952388) (lf 14295916691) (lf 14295916691)) (node (lf 25233924214) (lf 101166882127920) (lf 25233924214) (lf 25233924214))) (node (node (lf 153937533673480) (lf 16643981319) (lf 153937533673480) (lf 153937533673480)) (node (lf 106115691389105) (lf 8043735279319965663286) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510321755) (lf 1103490773510832196) (lf 6510321755) (lf 6510321755)) (node (lf 3244301) (lf 7674755344256643710998) (lf 3244301) (lf 3244301))) (node (node (lf 11476983971) (lf 10200875032) (lf 11476983971) (lf 11476983971)) (node (lf 12027628456416746422278) (lf 7822320312737077985344) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1859747) (lf 6494019600652427411464) (lf 1859747) (lf 1859747)) (node (lf 3522871) (lf 999889283538681892) (lf 3522871) (lf 3522871)))) (node (node (node (lf 40133852274697) (lf 3375481) (lf 999903577189843006) (lf 40133852274697)) (node (lf 846773498580074636) (lf 918844280247222312) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5302214727) (lf 9372063002007264231514) (lf 5302214727) (lf 5302214727)) (node (lf 16040730801) (lf 101164465717260) (lf 16040730801) (lf 16040730801))) (node (node (lf 11879456909) (lf 900814488306286599) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841239) (lf 8043699245025388494892) (lf 105015642841239) (lf 105015642841239)) (node (lf 1098999269653364884) (lf 1103472078994309146) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007229) (lf 891820488291565636) (lf 2007229) (lf 2007229))) (node (node (lf 981871590588432522) (lf 954873081494143048) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5570601027) (lf 9150620988537844842550) (lf 5570601027) (lf 5570601027)) (node (lf 1008927827197329612) (lf 828739306377019400) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3424537) (lf 7674755346455666966554) (lf 3424537) (lf 3424537))) (node (node (lf 125355869642914) (lf 112160387203096) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933703852103) (lf 9150611986836148224064) (lf 48933703852103) (lf 48933703852103)) (node (lf 13208400242012121219142) (lf 936849886690279432) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342661) (lf 7453340380972290916390) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1106053) (lf 3375445) (lf 909820589123387434) (lf 1106053)) (node (lf 8486322024707295297670) (lf 9150539907251877609496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 9371972920119112007752) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040039) (lf 675621317361451020) (lf 2040039) (lf 2040039))) (node (node (lf 1269899) (lf 3539327) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 1035947767908483112) (lf 16040452263) (lf 16040452263)) (node (lf 53331750363153) (lf 1103489669972656136) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023651) (lf 747682210471264282) (lf 2023651) (lf 2023651))) (node (node (lf 117108257235091) (lf 1008906381149601846) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953559213) (lf 9371954890327439704108) (lf 12953559213) (lf 12953559213)) (node (lf 66526426865737) (lf 1103486373450989606) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105599) (lf 6272631657866327261206) (lf 2105599) (lf 2105599))) (node (node (lf 10671579287) (lf 1026937272333533268) (lf 10671579287) (lf 10671579287)) (node (lf 97926090784102505085681668) (lf 116561923440716) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114587295) (lf 6272568599774962565128) (lf 17114587295) (lf 17114587295)) (node (lf 3260711) (lf 7231916400593078714404) (lf 3260711) (lf 3260711)))) (node (node (node (lf 872488965) (lf 3318163) (lf 909831590682116158) (lf 872488965)) (node (lf 783720904639398026) (lf 1026915279751708712) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 42336231399437) (lf 9371954907919625748556) (lf 42336231399437) (lf 42336231399437)) (node (lf 130857051963562) (lf 6493929530858903093260) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 647185) (lf 1035911486239457304) (lf 647185) (lf 647185)) (node (lf 12953460881) (lf 7822239236948668891180) (lf 12953460881) (lf 12953460881)) (node (lf 14027432081) (lf 1103490769752735756) (lf 14027432081) (lf 14027432081)) (node (lf 7986798647) (lf 792724803814817830) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268893331) (lf 14227767307) (lf 10268893331) (lf 10268893331)) (node (lf 1144019871287656622) (lf 9150449851752004452406) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 122610379350171) (lf 134701986283568) (lf 122610379350171) (lf 122610379350171)) (node (lf 3449251) (lf 7674638250666331865110) (lf 3449251) (lf 3449251))) (node (node (lf 123158188507280) (lf 1117015861950873696) (lf 123158188507280) (lf 123158188507280)) (node (lf 125907840311429) (lf 136354072559706) (lf 125907840311429) (lf 125907840311429)) (node (lf 1153045214564942032) (lf 7453223270889304653832) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211569) (lf 7674728330355460833316) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7231862348606289805445) (lf 3539303) (lf 1071971072872398928) (lf 7231862348606289805445)) (node (lf 97318390292621) (lf 13690830888) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301325) (lf 9150621005030519259220) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718439) (lf 7453250294686092181516) (lf 17114718439) (lf 17114718439))) (node (node (lf 1695903) (lf 123154362794024) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578646) (lf 7822284272944942678060) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698569923) (lf 134704134258768) (lf 14698569923) (lf 14698569923)) (node (lf 17249018041) (lf 936845489449074736) (lf 17249018041) (lf 17249018041))) (node (node (lf 10268893321) (lf 17046683655) (lf 10268893321) (lf 10268893321)) (node (lf 17248559295) (lf 9371900852629469298742) (lf 17248559295) (lf 17248559295)) (node (lf 6510321749) (lf 1103496271203270726) (lf 6510321749) (lf 6510321749)) (node (lf 3211535) (lf 936831191771381782) (lf 3211535) (lf 3211535))) (node (node (lf 15235113123) (lf 94568200896536) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106338197510) (lf 7822338327135587500096) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1603340847750594628) (lf 8191120055436793167880) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3277119) (lf 7305703377987562766374) (lf 3277119) (lf 3277119)))) (node (node (node (lf 79791760533807327459983364) (lf 3473785) (lf 1071964470836396100) (lf 79791760533807327459983364)) (node (lf 4228259887) (lf 1117002666804314152) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 9150621011627589025888) (lf 7449731143) (lf 7449731143)) (node (lf 140753461969072) (lf 7453376395475658784780) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 14026940553) (lf 954857684640038923) (lf 14026940553) (lf 14026940553)) (node (lf 7010591510958326464662) (lf 9150503889449974857772) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967005383) (lf 1103473179177041956) (lf 14967005383) (lf 14967005383)) (node (lf 69826438225983) (lf 999906879348654148) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 19059130380) (lf 1008916277022687304) (lf 19059130380) (lf 19059130380)) (node (lf 13624713411) (lf 112163071557696) (lf 13624713411) (lf 13624713411)) (node (lf 69825364451359) (lf 630578720528236552) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195163) (lf 6272640672762163413028) (lf 3195163) (lf 3195163))) (node (node (lf 125355869642884) (lf 125354526933016) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535120437257) (lf 8265060189303468556360) (lf 44535120437257) (lf 44535120437257)) (node (lf 15504007367) (lf 7453340364479616499720) (lf 15504007367) (lf 15504007367)) (node (lf 3260743) (lf 7674737338654227218470) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90117) (lf 3195211) (lf 8781559997477323096102) (lf 90117)) (node (lf 56628540203047) (lf 7527172385566955733016) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512069) (lf 8265096218100487585864) (lf 13490512069) (lf 13490512069)) (node (lf 16577781927) (lf 7453367386077380771848) (lf 16577781927) (lf 16577781927))) (node (node (lf 684626317392527492) (lf 3375485) (lf 936859779073704010) (lf 684626317392527492)) (node (lf 4228243495) (lf 1026932871938015272) (lf 4228243495) (lf 4228243495)) (node (lf 16040730831) (lf 9372063007504822370404) (lf 16040730831) (lf 16040730831)) (node (lf 1007715) (lf 8191264172823892541452) (lf 1007715) (lf 1007715))) (node (node (lf 1812127763) (lf 1144008871808172043) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 8486457131592242069548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577716375) (lf 1103489671851704356) (lf 16577716375) (lf 16577716375)) (node (lf 141304358887615) (lf 999907978860281926) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1302559) (lf 1144024265575612488) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 126456722931776) (lf 15235342531) (lf 15235342531)) (node (lf 123710025195727) (lf 765693309640589320) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391773) (lf 7453232293481722200100) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204359) (lf 3539285) (lf 101166881636400) (lf 1204359)) (node (lf 1333091880732508196) (lf 8486529178191163850776) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 13893214411) (lf 8486457149184428113996) (lf 13893214411) (lf 13893214411)) (node (lf 16711983305) (lf 792714907673296908) (lf 16711983305) (lf 16711983305))) (node (node (lf 81000834017446539126980612) (lf 819738704125280280) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416605737) (lf 1117015860944044072) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396644407632368042000) (lf 1103512759717183496) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1728691) (lf 747687708029403172) (lf 1728691) (lf 1728691))) (node (node (lf 954846693886673028) (lf 1116992772475125814) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823350956063) (lf 105565330604086) (lf 69823350956063) (lf 69823350956063)) (node (lf 66526963769369) (lf 134701315194918) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249018049) (lf 738672808166719510) (lf 17249018049) (lf 17249018049))) (node (node (lf 14966841503) (lf 1144030862645379156) (lf 14966841503) (lf 14966841503)) (node (lf 125907571876035) (lf 136353133035596) (lf 125907571876035) (lf 125907571876035)) (node (lf 1585320401457348696) (lf 8191029983444245594120) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162411) (lf 855785095276511268) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 909834889216999492) (lf 4630814725)) (node (lf 59926403964965) (lf 900819985864507432) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551661581) (lf 9372062994310682837068) (lf 59928551661581) (lf 59928551661581)) (node (lf 1648378493358686254) (lf 6125057699778824273932) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1187975) (lf 100059182333963) (lf 1187975) (lf 1187975)) (node (lf 417811) (lf 9371765739143089799212) (lf 417811) (lf 417811)) (node (lf 8265082710607389065360) (lf 1103512759985618956) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2089207) (lf 936839991890935846) (lf 2089207) (lf 2089207))) (node (node (lf 12282224791) (lf 15033524320) (lf 12282224791) (lf 12282224791)) (node (lf 1581121) (lf 8486403093894271664182) (lf 1581121) (lf 1581121)) (node (lf 120410684874907) (lf 134703463465030) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211529) (lf 855766398478565398) (lf 3211529) (lf 3211529))) (node (node (lf 2885984291) (lf 1144039658738401380) (lf 2885984291) (lf 2885984291)) (node (lf 8412670170696942895236) (lf 139653010145376) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876195) (lf 7010510420318724866056) (lf 1876195) (lf 1876195)) (node (lf 3424565) (lf 8191246171619522560036) (lf 3424565) (lf 3424565)))) (node (node (node (lf 581639) (lf 3309935) (lf 882809986475393086) (lf 581639)) (node (lf 97318390243469) (lf 15435874344) (lf 97318390243469) (lf 97318390243469)) (node (lf 990904631520952460) (lf 9150593986731289870426) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140203773452495) (lf 7674638245168773726220) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3288473613) (lf 126453166161960) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091751) (lf 7822320301741961707564) (lf 105015777091751) (lf 105015777091751)) (node (lf 1531274456747122770) (lf 1103478675795738646) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 1007709) (lf 111063023648842) (lf 1007709) (lf 1007709))) (node (node (lf 101715094446217) (lf 981890277923356683) (lf 101715094446217) (lf 101715094446217)) (node (lf 141300197695665) (lf 8412724203990356328502) (lf 141300197695665) (lf 141300197695665)) (node (lf 761933) (lf 134704133767248) (lf 761933) (lf 761933)) (node (lf 3162391) (lf 7453232287984164061210) (lf 3162391) (lf 3162391))) (node (node (lf 6778331173) (lf 8264916047727113371672) (lf 6778331173) (lf 6778331173)) (node (lf 15503777987) (lf 9371900858127027437632) (lf 15503777987) (lf 15503777987)) (node (lf 15369789637) (lf 7453277314084833198088) (lf 15369789637) (lf 15369789637)) (node (lf 3440961) (lf 882806693175001126) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155659) (lf 3391821) (lf 7453277332776530870314) (lf 155659)) (node (lf 88859811120685952352403462) (lf 9371846792941266337816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512009) (lf 9371900862525073948744) (lf 13490512009) (lf 13490512009)) (node (lf 135805726941383) (lf 891787498916200456) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 900803498022609030) (lf 3473789) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11879702695) (lf 1008922871206674472) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 134700107628552) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 747680011448008726) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 12214951990) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184537) (lf 8412697176895033917484) (lf 136902151184537) (lf 136902151184537)) (node (lf 135254830104726) (lf 936838890701586468) (lf 135254830104726) (lf 135254830104726)) (node (lf 140203773386943) (lf 114359142121552) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4228112407) (lf 1026932874555457612) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 116561655005256) (lf 1613893) (lf 1613893)) (node (lf 15101321375) (lf 882786899952435208) (lf 15101321375) (lf 15101321375)) (node (lf 3522845) (lf 7010528450110397169700) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3342681) (lf 882802289893998640) (lf 1335435)) (node (lf 10994466657705893576714) (lf 11543085096) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893198019) (lf 8412697194487219961932) (lf 13893198019) (lf 13893198019)) (node (lf 16040878251) (lf 891794099475628044) (lf 16040878251) (lf 16040878251))) (node (node (lf 918813498284261508) (lf 900803497418096664) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11215908654132681342992) (lf 1117019159478976552) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085573321) (lf 738667312957390860) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007253) (lf 882795696850763812) (lf 2007253) (lf 2007253))) (node (node (lf 30238650343447) (lf 13422878792) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115691372703) (lf 119858981978166) (lf 106115691372703) (lf 106115691372703)) (node (lf 1794139) (lf 134701583630378) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 7010528442413815775254) (lf 3187075) (lf 3187075))) (node (node (lf 12953264273) (lf 1026940570868416602) (lf 12953264273) (lf 12953264273)) (node (lf 117111747322053) (lf 125358553464916) (lf 117111747322053) (lf 117111747322053)) (node (lf 123710025212113) (lf 8191047997842755108872) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309867) (lf 936849888569327652) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221568645) (lf 3424613) (lf 108863999901766) (lf 13221568645)) (node (lf 59926403915789) (lf 1008906378532012072) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301387) (lf 9371927890719907987540) (lf 121510062301387) (lf 121510062301387)) (node (lf 2089199) (lf 7305649320498383061004) (lf 2089199) (lf 2089199))) (node (node (lf 1302667) (lf 1138728) (lf 1302667) (lf 1302667)) (node (lf 20669939748) (lf 116559775957036) (lf 20669939748) (lf 20669939748)) (node (lf 1745107) (lf 134701986775088) (lf 1745107) (lf 1745107)) (node (lf 2023607) (lf 882798995385647146) (lf 2023607) (lf 2023607))) (node (node (lf 153933305790472) (lf 15436144742) (lf 153933305790472) (lf 153933305790472)) (node (lf 106115691421881) (lf 8265060179407863906358) (lf 106115691421881) (lf 106115691421881)) (node (lf 990912328639266970) (lf 134705074077790) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326217) (lf 7453376400973216923670) (lf 3326217) (lf 3326217))) (node (node (lf 11476967587) (lf 1144040758518464614) (lf 11476967587) (lf 11476967587)) (node (lf 56629748359235) (lf 139653412798566) (lf 56629748359235) (lf 56629748359235)) (node (lf 15504007363) (lf 7674593206973476683784) (lf 15504007363) (lf 15504007363)) (node (lf 3359031) (lf 8781559996377811468324) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1630343) (lf 3391859) (lf 909831584239665214) (lf 1630343)) (node (lf 792728653582860428) (lf 954868679756480552) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465223) (lf 9371972930014716657754) (lf 5436465223) (lf 5436465223)) (node (lf 1958065) (lf 891813890684928012) (lf 1958065) (lf 1958065))) (node (node (lf 5436219409) (lf 11543085067) (lf 5436219409) (lf 5436219409)) (node (lf 135802102669479) (lf 8486403088396713525292) (lf 135802102669479) (lf 135802102669479)) (node (lf 117112149942421) (lf 1103496267982045206) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105565) (lf 909831588266197054) (lf 2105565) (lf 2105565))) (node (node (lf 6107160603) (lf 918844284475113544) (lf 6107160603) (lf 6107160603)) (node (lf 1597507) (lf 8486529194683838267446) (lf 1597507) (lf 1597507)) (node (lf 15101305045) (lf 666609719791681544) (lf 15101305045) (lf 15101305045)) (node (lf 3293463) (lf 101165405241370) (lf 3293463) (lf 3293463))) (node (node (lf 125905692565667) (lf 7527091320773662916632) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453701) (lf 9150566950839874437184) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 882806691161735176) (lf 1892455) (lf 1892455)) (node (lf 3359043) (lf 101166210547750) (lf 3359043) (lf 3359043))))) (node (node (node (node (lf 548883) (lf 3211601) (lf 7453340383171314171946) (lf 548883)) (node (lf 1035923583015338118) (lf 8486421091800106762264) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027399305) (lf 9150593976835685220424) (lf 14027399305) (lf 14027399305)) (node (lf 1892581) (lf 999873890375893000) (lf 1892581) (lf 1892581))) (node (node (lf 352267) (lf 3383707) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 1144030862041055272) (lf 12819226795) (lf 12819226795)) (node (lf 44535523156041) (lf 1103478674856214536) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007267) (lf 909809598033641494) (lf 2007267) (lf 2007267))) (node (node (lf 12013756563) (lf 918834388602028086) (lf 12013756563) (lf 12013756563)) (node (lf 136351858475160) (lf 8412724198492798189612) (lf 136351858475160) (lf 136351858475160)) (node (lf 53332287332425) (lf 1103478676869480486) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153061708313116862) (lf 130851816718424) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1302679) (lf 1117004867103031372) (lf 1302679) (lf 1302679)) (node (lf 55531042054213) (lf 126457259802696) (lf 55531042054213) (lf 55531042054213)) (node (lf 17114587355) (lf 81372987981832) (lf 17114587355) (lf 17114587355)) (node (lf 3162407) (lf 765702102512386084) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597603) (lf 3539291) (lf 999895880608448560) (lf 1597603)) (node (lf 11745468587) (lf 954857684640038952) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 8412724216084984234060) (lf 1679437) (lf 1679437)) (node (lf 15973761194) (lf 999880490532716556) (lf 15973761194) (lf 15973761194))) (node (node (lf 139275) (lf 1008889888475185176) (lf 139275) (lf 139275)) (node (lf 106114751766673) (lf 7084369473998944649260) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027432137) (lf 792710508485935116) (lf 14027432137) (lf 14027432137)) (node (lf 8121147447) (lf 90169886310436) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256632915856673923078) (lf 13690830859) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 140200551833775) (lf 136351656640566) (lf 140200551833775) (lf 140200551833775)) (node (lf 104576584825608357357895706) (lf 1103490772168654896) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293443) (lf 8191120063133374562326) (lf 3293443) (lf 3293443))) (node (node (lf 105563720712336) (lf 1026943867054456843) (lf 105563720712336) (lf 105563720712336)) (node (lf 117111478853765) (lf 123159932829786) (lf 117111478853765) (lf 117111478853765)) (node (lf 17248821471) (lf 7010501413119470108680) (lf 17248821471) (lf 17248821471)) (node (lf 3457325) (lf 7453340379872779288612) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074183301) (lf 3359079) (lf 999910180299456586) (lf 11074183301)) (node (lf 11068532859376786243596) (lf 1144014369366392872) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121509793849485) (lf 8486529211176512684116) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 828753600296828940) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433735) (lf 116553870016519) (lf 1433735) (lf 1433735)) (node (lf 1499191) (lf 136350985551916) (lf 1499191) (lf 1499191)) (node (lf 1794259) (lf 107762072641604) (lf 1794259) (lf 1794259)) (node (lf 206716307161176) (lf 882802293920530480) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10268893333) (lf 16644104312) (lf 10268893333) (lf 10268893333)) (node (lf 12953575609) (lf 8265096208204882935862) (lf 12953575609) (lf 12953575609)) (node (lf 6241869909) (lf 1103496271069052996) (lf 6241869909) (lf 6241869909)) (node (lf 3293453) (lf 909809594007109654) (lf 3293453) (lf 3293453))) (node (node (lf 12013854883) (lf 1026904284635398168) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 8265042170506912530496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 7010528434717234380808) (lf 1876069) (lf 1876069)) (node (lf 3162431) (lf 828755801064947750) (lf 3162431) (lf 3162431)))) (node (node (node (lf 40134926016521) (lf 3408249) (lf 7674737355146901635140) (lf 40134926016521)) (node (lf 1433647) (lf 954873077803057192) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 8486529217773582450784) (lf 6375989323) (lf 6375989323)) (node (lf 2105553) (lf 7453340366678639755276) (lf 2105553) (lf 2105553))) (node (node (lf 14026940557) (lf 900814492534374444) (lf 14026940557) (lf 14026940557)) (node (lf 105015642742935) (lf 8265060173910305767468) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098995421161226388) (lf 134702523695130) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1810621) (lf 909834886801080388) (lf 1810621) (lf 1810621))) (node (node (lf 119857371897994) (lf 981894678989979720) (lf 119857371897994) (lf 119857371897994)) (node (lf 5033746499) (lf 9371981917422762115126) (lf 5033746499) (lf 5033746499)) (node (lf 1826911) (lf 7231754255613330292744) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 909811793030365210) (lf 3490073) (lf 3490073))) (node (node (lf 1026915284114751620) (lf 116558433779736) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453641) (lf 9371972915721065496640) (lf 44535120453641) (lf 44535120453641)) (node (lf 13208400242012121219110) (lf 101164197281800) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3162439) (lf 7305793449980110340134) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 999892582073565226) (lf 1138821)) (node (lf 26940786663461) (lf 9371900836136794882072) (lf 26940786663461) (lf 26940786663461)) (node (lf 12175202411205714526218) (lf 9371981927318366765128) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1892553) (lf 693635715870965772) (lf 1892553) (lf 1892553))) (node (node (lf 1400971) (lf 9060024331) (lf 1400971) (lf 1400971)) (node (lf 16040583343) (lf 1117012562409111592) (lf 16040583343) (lf 16040583343)) (node (lf 101553310987325458780586000) (lf 1103490769484300296) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023635) (lf 792718206745051162) (lf 2023635) (lf 2023635))) (node (node (lf 117108257235077) (lf 1026920779659116598) (lf 117108257235077) (lf 117108257235077)) (node (lf 12886450348) (lf 9150611975841031946284) (lf 12886450348) (lf 12886450348)) (node (lf 48933972287513) (lf 1103489671985922086) (lf 48933972287513) (lf 48933972287513)) (node (lf 17249067233) (lf 6493992586751244533782) (lf 17249067233) (lf 17249067233))) (node (node (lf 12819095707) (lf 1026937269984591883) (lf 12819095707) (lf 12819095707)) (node (lf 97926681079912863791333380) (lf 119860458373196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9371954918371161129118) (lf 6493929528659879837704) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309863) (lf 7305703376888051138596) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3342687) (lf 936853188446388286) (lf 2483101701)) (node (lf 1417261) (lf 1035922479140667432) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 8486529206778466173004) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315693645) (lf 7231799293808627335180) (lf 7315693645) (lf 7315693645))) (node (node (lf 253963) (lf 1116976279532273688) (lf 253963) (lf 253963)) (node (lf 864788446912544912) (lf 8043600165833586163756) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101206729) (lf 1103492968776024076) (lf 15101206729) (lf 15101206729)) (node (lf 17114800375) (lf 101166211039270) (lf 17114800375) (lf 17114800375))) (node (node (lf 100615985504407) (lf 14228217940) (lf 100615985504407) (lf 100615985504407)) (node (lf 1144019871287656606) (lf 7527172402059630149686) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 121510733439179) (lf 1103503966308384816) (lf 121510733439179) (lf 121510733439179)) (node (lf 3514795) (lf 792716003695263766) (lf 3514795) (lf 3514795))) (node (node (lf 1008911880251703440) (lf 1144037459715145824) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 125908377182341) (lf 139652607492186) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859683) (lf 7674584199774221926408) (lf 1859683) (lf 1859683)) (node (lf 3244337) (lf 882795692824231972) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1105927) (lf 3162479) (lf 122058139484248) (lf 1105927)) (node (lf 103915460059301) (lf 14227767336) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793800333) (lf 9371981933915436531796) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911055) (lf 765688908372852748) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695919) (lf 125353386082344) (lf 1695919) (lf 1695919)) (node (lf 11437512780695877238806) (lf 8043645201829859950636) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14698569875) (lf 16442884184) (lf 14698569875) (lf 14698569875)) (node (lf 1153058410315284664) (lf 96766956077104) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12416393367) (lf 17046757502) (lf 12416393367) (lf 12416393367)) (node (lf 106115557171377) (lf 8265123229802647207990) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510321741) (lf 134703462678598) (lf 6510321741) (lf 6510321741)) (node (lf 3244303) (lf 999881586957287446) (lf 3244303) (lf 3244303))) (node (node (lf 8338730055520019054755) (lf 7379472332187444281368) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113812943986883) (lf 8043699256020504772672) (lf 113812943986883) (lf 113812943986883)) (node (lf 1603340847750594596) (lf 828759097586614280) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3309887) (lf 7453277330577507614758) (lf 3309887) (lf 3309887)))) (node (node (node (lf 79791760605864921497911300) (lf 3506553) (lf 7674755370644922777670) (lf 79791760605864921497911300)) (node (lf 7449485359) (lf 1144024264971190312) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 9371981940512506298464) (lf 7449862223) (lf 7449862223)) (node (lf 1007735) (lf 7674737324360576057356) (lf 1007735) (lf 1007735))) (node (node (lf 1450129) (lf 1008900880973791243) (lf 1450129) (lf 1450129)) (node (lf 9076653869361651925158) (lf 9371864818334892130348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967005335) (lf 1103475378200330276) (lf 14967005335) (lf 14967005335)) (node (lf 14093884496544902529118) (lf 1071964473386713156) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 19059671066) (lf 1026930675263766600) (lf 19059671066) (lf 19059671066)) (node (lf 14161584323) (lf 116561118134336) (lf 14161584323) (lf 14161584323)) (node (lf 12913153249393756454942) (lf 675621317093015560) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244315) (lf 6494001601647080685604) (lf 3244315) (lf 3244315))) (node (node (lf 1368103) (lf 126454038577176) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 8412634141893413404744) (lf 48933166948361) (lf 48933166948361)) (node (lf 15504007335) (lf 7674701293364533772296) (lf 15504007335) (lf 15504007335)) (node (lf 3293511) (lf 891803991590617126) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3244363) (lf 936839987864404006) (lf 155653)) (node (lf 88858040197222780681601030) (lf 7822320290746845429784) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 110514274869385) (lf 8412670170690432434248) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 7674728314962298044424) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379382255801213173892) (lf 3391869) (lf 8191291228506517274698) (lf 7379382255801213173892)) (node (lf 7449468967) (lf 1117004865827602472) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 134703328747588) (lf 13893198023) (lf 13893198023)) (node (lf 1007699) (lf 8781559983183671934988) (lf 1007699) (lf 1007699))) (node (node (lf 10134659219) (lf 12214255623) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719513) (lf 9150539918246993887276) (lf 106115288719513) (lf 106115288719513)) (node (lf 16577519767) (lf 1103490771363348516) (lf 16577519767) (lf 16577519767)) (node (lf 140204310388959) (lf 936859783100235850) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 2080595991) (lf 1144024264971190283) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 136352327729216) (lf 14161633475) (lf 14161633475)) (node (lf 140202833862875) (lf 792714907404861448) (lf 140202833862875) (lf 140202833862875)) (node (lf 3440925) (lf 7674593222366639472676) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335431) (lf 3178841) (lf 7453340386469849055280) (lf 1335431)) (node (lf 1333088032240467976) (lf 9371972893730832941080) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 120410282221763) (lf 9150539935839179931724) (lf 120410282221763) (lf 120410282221763)) (node (lf 2040009) (lf 101165003014156) (lf 2040009) (lf 2040009))) (node (node (lf 112711552868493) (lf 10200743947) (lf 112711552868493) (lf 112711552868493)) (node (lf 91880723694654925561987088) (lf 1035953265466703912) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 114912858317001) (lf 134700107661324) (lf 114912858317001) (lf 114912858317001)) (node (lf 1108019663920054450) (lf 792723704303190052) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 116558232961156) (lf 12886007872) (lf 116558232961156) (lf 116558232961156)) (node (lf 11732417495893667069982) (lf 109963377180726) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 66526426767385) (lf 1103503965637296166) (lf 66526426767385) (lf 66526426767385)) (node (lf 2105569) (lf 828753600967917590) (lf 2105569) (lf 2105569))) (node (node (lf 12953313433) (lf 1144030862041055243) (lf 12953313433) (lf 12953313433)) (node (lf 117111747289283) (lf 139651667968076) (lf 117111747289283) (lf 117111747289283)) (node (lf 1585320401457348688) (lf 6272586614173472079880) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195179) (lf 882806693040783396) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9463472261) (lf 3539297) (lf 936856486981271620) (lf 9463472261)) (node (lf 26941055082509) (lf 918834384642424872) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939107644646129676) (lf 8265123246295321624660) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1648386740299874350) (lf 6272631652368769122316) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1302673) (lf 100064886702120) (lf 1302673) (lf 1302673)) (node (lf 12282388643) (lf 105564659515436) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 134700241944598) (lf 1728595) (lf 1728595)) (node (lf 17114783927) (lf 91269397938214) (lf 17114783927) (lf 17114783927))) (node (node (lf 6715326495144419672198) (lf 15301927012) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 175926223028272) (lf 9150485880549023481910) (lf 175926223028272) (lf 175926223028272)) (node (lf 999920078253867210) (lf 134703731900490) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227913) (lf 7453367393773962166294) (lf 3227913) (lf 3227913))) (node (node (lf 2886000675) (lf 1144039658134208523) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172895966150788) (lf 136354743648356) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789635) (lf 7231871349203642138632) (lf 15369789635) (lf 15369789635)) (node (lf 3473717) (lf 7674755351953225105444) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1122439) (lf 3342703) (lf 7674737351848366751806) (lf 1122439)) (node (lf 103915728511117) (lf 16643981352) (lf 103915728511117) (lf 103915728511117)) (node (lf 990906280989720716) (lf 9371954915616207143002) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 140203773452463) (lf 792710506137124876) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5435957261) (lf 136348502523944) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091735) (lf 8043681230626878980140) (lf 105015777091735) (lf 105015777091735)) (node (lf 1531272257522516036) (lf 134702523662358) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 893021) (lf 114361558532176) (lf 893021) (lf 893021))) (node (node (lf 12416393353) (lf 1008911876090232843) (lf 12416393353) (lf 12416393353)) (node (lf 17248559289) (lf 8486511180285328752694) (lf 17248559289) (lf 17248559289)) (node (lf 15101305051) (lf 1103512764549021776) (lf 15101305051) (lf 15101305051)) (node (lf 3211543) (lf 7453250302382673575962) (lf 3211543) (lf 3211543))) (node (node (lf 6778363941) (lf 8412490000317058220056) (lf 6778363941) (lf 6778363941)) (node (lf 15503843527) (lf 8265123235300205346880) (lf 15503843527) (lf 15503843527)) (node (lf 15369789605) (lf 7674638242969750470664) (lf 15369789605) (lf 15369789605)) (node (lf 3506497) (lf 891813892429758502) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 286731) (lf 3457357) (lf 7674638261661448142890) (lf 286731)) (node (lf 127005875298467) (lf 7822338305145354944536) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027399365) (lf 9150566955237920948296) (lf 14027399365) (lf 14027399365)) (node (lf 131407143297191) (lf 7674755336560062316552) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1138699) (lf 3506557) (lf 1138699) (lf 1138699)) (node (lf 12819243183) (lf 1026937269984591912) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 1103464381204840456) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 792716007721795606) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 864791188308672523) (lf 10403111059) (lf 10403111059)) (node (lf 105565532897432) (lf 8486484153190006341676) (lf 105565532897432) (lf 105565532897432)) (node (lf 135254024700054) (lf 134701180977188) (lf 135254024700054) (lf 135254024700054)) (node (lf 1153061708850118878) (lf 999913476418420816) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 6375596055) (lf 1035940073541779532) (lf 6375596055) (lf 6375596055)) (node (lf 55530236715075) (lf 119860189937736) (lf 55530236715075) (lf 55530236715075)) (node (lf 140202833862863) (lf 891794099207192584) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195173) (lf 7231889378995314442276) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597579) (lf 3359067) (lf 891809489148756016) (lf 1597579)) (node (lf 10994466657705893576714) (lf 864785690750451752) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698537163) (lf 8486484170782192386124) (lf 14698537163) (lf 14698537163)) (node (lf 16040681643) (lf 909808497985142796) (lf 16040681643) (lf 16040681643))) (node (node (lf 7527046280383705464964) (lf 918817895927611416) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215908654132681310224) (lf 1144040757645852712) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14027448521) (lf 1103473177566429196) (lf 14027448521) (lf 14027448521)) (node (lf 2023543) (lf 891802896105521188) (lf 2023543) (lf 2023543))) (node (node (lf 84022336846697872777953286) (lf 13422911560) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200686117047) (lf 123157516910646) (lf 140200686117047) (lf 140200686117047)) (node (lf 52232909840411) (lf 134702523875376) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195139) (lf 7453250300183650320406) (lf 3195139) (lf 3195139))) (node (node (lf 15100747921) (lf 1117012563684425818) (lf 15100747921) (lf 15100747921)) (node (lf 125907840344261) (lf 126458065109076) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321437) (lf 6125057697579801018376) (lf 15101321437) (lf 15101321437)) (node (lf 3326251) (lf 101166076330020) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000375941) (lf 3457381) (lf 999907981276201030) (lf 10000375941)) (node (lf 11068262641749675245580) (lf 1026920777309929512) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912724082829) (lf 8412724220483030745172) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958095) (lf 7453223273088327909388) (lf 1958095) (lf 1958095))) (node (node (lf 1433739) (lf 105557411561483) (lf 1433739) (lf 1433739)) (node (lf 2523186) (lf 119858310889516) (lf 2523186) (lf 2523186)) (node (lf 14698586323) (lf 16443179156) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 909820593149919274) (lf 2039929) (lf 2039929))) (node (node (lf 153937533673494) (lf 15435874315) (lf 153937533673494) (lf 153937533673494)) (node (lf 106115691421873) (lf 9150503894947532996662) (lf 106115691421873) (lf 106115691421873)) (node (lf 999919527894007962) (lf 1103492972131467326) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178765) (lf 7674737329858134196246) (lf 3178765) (lf 3178765))) (node (node (lf 12013838499) (lf 1144050653854679160) (lf 12013838499) (lf 12013838499)) (node (lf 56630151028807) (lf 139654620758136) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504007331) (lf 747672310840082440) (lf 15504007331) (lf 15504007331)) (node (lf 3408183) (lf 936838888352776228) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122313) (lf 3539315) (lf 8191264200311683235902) (lf 1122313)) (node (lf 846773498580123788) (lf 1026926274868150312) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6376005711) (lf 9150621008329054142554) (lf 6376005711) (lf 6376005711)) (node (lf 17248936145) (lf 909828289194442764) (lf 17248936145) (lf 17248936145))) (node (node (lf 9731940489) (lf 11543863340) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669463) (lf 9150485875051465343020) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510330671253) (lf 134700241453078) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105533) (lf 936853186030469182) (lf 2105533) (lf 2105533))) (node (node (lf 10404368998033136959498) (lf 954873081225707592) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4765294659) (lf 9150611981338590085174) (lf 4765294659) (lf 4765294659)) (node (lf 15101305037) (lf 6051162634893771505672) (lf 15101305037) (lf 15101305037)) (node (lf 3326231) (lf 7453340374375221149722) (lf 3326231) (lf 3326231))) (node (node (lf 125905692565637) (lf 105563317338136) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964805) (lf 9150593972437638709312) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029808365607) (lf 891813890416492552) (lf 61029808365607) (lf 61029808365607)) (node (lf 3178821) (lf 999900283486847014) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548899) (lf 3244369) (lf 855777393594843178) (lf 548899)) (node (lf 1035927981061849222) (lf 9150503878454858579992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 936859236700815496) (lf 9371954905720602493000) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16711999717) (lf 1071931485487562760) (lf 16711999717) (lf 16711999717))) (node (node (lf 614411) (lf 3408255) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 1008926169741606952) (lf 16040452267) (lf 16040452267)) (node (lf 53331750412361) (lf 134702523547656) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007251) (lf 82473304915990) (lf 2007251) (lf 2007251))) (node (node (lf 14161240211) (lf 954863185621057590) (lf 14161240211) (lf 14161240211)) (node (lf 1116998273120780440) (lf 8486511174787770613804) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 66526963769429) (lf 134702523793446) (lf 66526963769429) (lf 66526963769429)) (node (lf 1148553160883421374) (lf 6272586621870053474326) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1564831) (lf 981901276059746388) (lf 1564831) (lf 1564831)) (node (lf 55530236715013) (lf 136352864600136) (lf 55530236715013) (lf 55530236715013)) (node (lf 14967070879) (lf 999880490264281096) (lf 14967070879) (lf 14967070879)) (node (lf 3211559) (lf 828759099465662500) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 3244383) (lf 882809992917844030) (lf 7158066364012550996100)) (node (lf 11611234467) (lf 981879282806915112) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921925) (lf 8486511192379956658252) (lf 44535388921925) (lf 44535388921925)) (node (lf 15973564586) (lf 1071938084570775564) (lf 15973564586) (lf 15973564586))) (node (node (lf 253969) (lf 1026904286984699928) (lf 253969) (lf 253969)) (node (lf 12953460909) (lf 7379517379178834346028) (lf 12953460909) (lf 12953460909)) (node (lf 114912724066449) (lf 134702523580428) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523800679) (lf 999889287162609700) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256632915856606773254) (lf 13691347020) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 140200551833759) (lf 139650191573046) (lf 140200551833759) (lf 140200551833759)) (node (lf 104576584816600607743361050) (lf 1103492971191943216) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3318163) (lf 7010555464011580047382) (lf 3318163) (lf 3318163))) (node (node (lf 123155906756752) (lf 1035951068658057312) (lf 123155906756752) (lf 123155906756752)) (node (lf 125908377247941) (lf 125358956118106) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101305041) (lf 7231862342004387381256) (lf 15101305041) (lf 15101305041)) (node (lf 3522861) (lf 7305793448880598712356) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221666949) (lf 3408231) (lf 1071967774337515594) (lf 13221666949)) (node (lf 97318390292645) (lf 12885426216) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301381) (lf 9150611997831264501844) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718415) (lf 7453232280287582666764) (lf 17114718415) (lf 17114718415))) (node (node (lf 1695879) (lf 116557292929064) (lf 1695879) (lf 1695879)) (node (lf 34638307581975) (lf 139649520484396) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728707) (lf 134703463170118) (lf 1728707) (lf 1728707)) (node (lf 25233924184) (lf 891809493175287856) (lf 25233924184) (lf 25233924184))) (node (node (lf 84122774184073) (lf 16643981323) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575601) (lf 8486457137089800208438) (lf 12953575601) (lf 12953575601)) (node (lf 6241869901) (lf 134703328460868) (lf 6241869901) (lf 6241869901)) (node (lf 3326221) (lf 8191264178321450680342) (lf 3326221) (lf 3326221))) (node (node (lf 15235080355) (lf 1116976278524985368) (lf 15235080355) (lf 15235080355)) (node (lf 12027736542807803314182) (lf 9150485886046581620800) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 59930162520101) (lf 7453250292487068925960) (lf 59930162520101) (lf 59930162520101)) (node (lf 3211583) (lf 7453250308979743342630) (lf 3211583) (lf 3211583)))) (node (node (node (lf 40134926082057) (lf 3424633) (lf 891820484265033796) (lf 40134926082057)) (node (lf 3288719403) (lf 1008916274136809512) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 9150612004428334268512) (lf 7449731147) (lf 7449731147)) (node (lf 2105521) (lf 7305793435686459179020) (lf 2105521) (lf 2105521))) (node (node (lf 1187977) (lf 900814488306286603) (lf 1187977) (lf 1187977)) (node (lf 135802505322663) (lf 8412634126500250615852) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002017000365523092) (lf 1103492969715548186) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753864720572) (lf 936856484565352516) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 119857170497674) (lf 1008916276754251848) (lf 119857170497674) (lf 119857170497674)) (node (lf 97322144410151951708749891) (lf 9372062982216054931510) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 69825498701915) (lf 7453115184498247565320) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522841) (lf 8191264180520473935898) (lf 3522841) (lf 3522841))) (node (node (lf 125355399856260) (lf 119856968712216) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933166964745) (lf 7822338331533634011208) (lf 48933166964745) (lf 48933166964745)) (node (lf 13208400238163494748198) (lf 7231979435594699227144) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3211591) (lf 7674728331454972461094) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 855785096081817648) (lf 1204357)) (node (lf 22542605918217) (lf 9150566928849641881624) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175256455500821782538) (lf 9372062992111659581512) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16711999689) (lf 738671712144752652) (lf 16711999689) (lf 16711999689))) (node (node (lf 1663115) (lf 1138695) (lf 1663115) (lf 1663115)) (node (lf 8781505959783715651750) (lf 1144034160575987752) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396576851988690042896) (lf 1103492968507588616) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023603) (lf 101165405732890) (lf 2023603) (lf 2023603))) (node (node (lf 83572884127876) (lf 1026920777309929483) (lf 83572884127876) (lf 83572884127876)) (node (lf 1564735) (lf 9371972904725949218860) (lf 1564735) (lf 1564735)) (node (lf 66526426865689) (lf 1103490771497566246) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249067201) (lf 828752501456273430) (lf 17249067201) (lf 17249067201))) (node (node (lf 14966579355) (lf 1035944471588290644) (lf 14966579355) (lf 14966579355)) (node (lf 97926681115943860034904068) (lf 123158993305676) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1843297) (lf 7453160220494521352200) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 7453277329477995986980) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 104465953390654) (lf 4630585349)) (node (lf 26941055131685) (lf 1116987273641295912) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 9150611993433217990732) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693613) (lf 7453160222693544607756) (lf 7315693613) (lf 7315693613))) (node (node (lf 647199) (lf 1143997877296545816) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 8264961094718503436332) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 1103496267310956556) (lf 123709085524113) (lf 123709085524113)) (node (lf 2040055) (lf 882796796362391590) (lf 2040055) (lf 2040055))) (node (node (lf 10671562903) (lf 14630469643) (lf 10671562903) (lf 10671562903)) (node (lf 1144019871287591070) (lf 7822320307239519846454) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 122610245066955) (lf 1103512762401538096) (lf 122610245066955) (lf 122610245066955)) (node (lf 3547567) (lf 909828289865531414) (lf 3547567) (lf 3547567))) (node (node (lf 123158188458128) (lf 1144037459983581280) (lf 123158188458128) (lf 123158188458128)) (node (lf 8412670172896167502018) (lf 125359358771296) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6913040483) (lf 738665111585325064) (lf 6913040483) (lf 6913040483)) (node (lf 3309873) (lf 7453376408669798318116) (lf 3309873) (lf 3309873)))) (node (node (node (lf 73735) (lf 3244399) (lf 130854232637528) (lf 73735)) (node (lf 95119232770189) (lf 14630469672) (lf 95119232770189) (lf 95119232770189)) (node (lf 990906280989769924) (lf 9372062998708729348180) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040911023) (lf 828759097855049740) (lf 16040911023) (lf 16040911023))) (node (node (lf 7600842271574581133446) (lf 125351036780555) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015777091763) (lf 8412580083304722071596) (lf 105015777091763) (lf 105015777091763)) (node (lf 1744981) (lf 134705073782878) (lf 1744981) (lf 1744981)) (node (lf 1040507) (lf 104465953882174) (lf 1040507) (lf 1040507))) (node (node (lf 101715094462601) (lf 17046683659) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559225) (lf 8412697182392592056374) (lf 12953559225) (lf 12953559225)) (node (lf 794717) (lf 1103503967784779846) (lf 794717) (lf 794717)) (node (lf 3260687) (lf 828752501724708890) (lf 3260687) (lf 3260687))) (node (node (lf 1351717) (lf 7527046284777389129752) (lf 1351717) (lf 1351717)) (node (lf 13490512067) (lf 9150503900445091135552) (lf 13490512067) (lf 13490512067)) (node (lf 1603336999258325028) (lf 7010555456314998652936) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3350935) (lf 7674638259462424887334) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605869319544422404) (lf 3539321) (lf 8191264204709729747014) (lf 79791760605869319544422404)) (node (lf 3154468903) (lf 954875276826345512) (lf 3154468903) (lf 3154468903)) (node (lf 14027448523) (lf 9372063005305799114848) (lf 14027448523) (lf 14027448523)) (node (lf 974947) (lf 891789697939456012) (lf 974947) (lf 974947))) (node (node (lf 1712273) (lf 1026915282100977708) (lf 1712273) (lf 1712273)) (node (lf 9076653869361651925142) (lf 8043735273822407524396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14161600663) (lf 1103478676735262756) (lf 14161600663) (lf 14161600663)) (node (lf 14093884496544902529086) (lf 909835986312708166) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 156136825372684) (lf 1035937874518523976) (lf 156136825372684) (lf 156136825372684)) (node (lf 15235326147) (lf 119859653066816) (lf 15235326147) (lf 15235326147)) (node (lf 12913288357932668928030) (lf 693635715602530312) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3277083) (lf 828753601907441700) (lf 3277083) (lf 3277083))) (node (node (lf 30239724216359) (lf 136349643374616) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933703852041) (lf 8486421118188385828936) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911047) (lf 855758701897170952) (lf 16040911047) (lf 16040911047)) (node (lf 3342663) (lf 7674755353052736733222) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3293515) (lf 999890383050309670) (lf 286725)) (node (lf 88859811084653856798556166) (lf 8265042148516679974936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399367) (lf 8486457146985404858440) (lf 14027399367) (lf 14027399367)) (node (lf 131407143526599) (lf 882780299661443080) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 900799099506311300) (lf 3416479) (lf 1071971067906162768) (lf 900799099506311300)) (node (lf 7449600047) (lf 1144026463994478632) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 1103458883646619656) (lf 14966972619) (lf 14966972619)) (node (lf 1007667) (lf 936825694213242892) (lf 1007667) (lf 1007667))) (node (node (lf 10403094675) (lf 12214919222) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184567) (lf 9371900847131911159852) (lf 136902151184567) (lf 136902151184567)) (node (lf 135254830104774) (lf 1103492970386636836) (lf 135254830104774) (lf 135254830104774)) (node (lf 140204310388927) (lf 111060607238218) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 4228112411) (lf 1144024265844047944) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 139650862661696) (lf 15235375299) (lf 15235375299)) (node (lf 15101321423) (lf 101165002981384) (lf 15101321423) (lf 15101321423)) (node (lf 3473693) (lf 747687704002871332) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597575) (lf 3227993) (lf 7305793455477668479024) (lf 1597575)) (node (lf 1333091880732491784) (lf 9371981900930087698456) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 13758980291) (lf 9371900864724097204300) (lf 13758980291) (lf 13758980291)) (node (lf 136354878750920) (lf 855765302456598540) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 112711552835717) (lf 10201686040) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215908654132681343016) (lf 1117018059967332392) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 123709085573325) (lf 81373256704012) (lf 123709085573325) (lf 123709085573325)) (node (lf 2040053) (lf 101166076821540) (lf 2040053) (lf 2040053))) (node (node (lf 116558434312324) (lf 12885426187) (lf 116558434312324) (lf 116558434312324)) (node (lf 11732696719070564040734) (lf 112162400469046) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 12691792317210304249880) (lf 134702523826218) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2105537) (lf 7453232285785140805654) (lf 2105537) (lf 2105537))) (node (node (lf 15100797081) (lf 1008926169741606923) (lf 15100797081) (lf 15100797081)) (node (lf 125907840311491) (lf 119860995244116) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585320401457315920) (lf 7453178234893030866952) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244331) (lf 891813892295540772) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000343173) (lf 3375461) (lf 107764488273988) (lf 10000343173)) (node (lf 59926672416805) (lf 954863182198259752) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114897932) (lf 8412697198885266473044) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13503584176538181550126) (lf 828752500785184780) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433745) (lf 1105960) (lf 1433745) (lf 1433745)) (node (lf 12282388627) (lf 109962706092076) (lf 12282388627) (lf 12282388627)) (node (lf 6107603027) (lf 134701181468708) (lf 6107603027) (lf 6107603027)) (node (lf 2023655) (lf 999890386674237478) (lf 2023655) (lf 2023655))) (node (node (lf 1253401) (lf 15301640203) (lf 1253401) (lf 1253401)) (node (lf 21475369022) (lf 7822338321638029361206) (lf 21475369022) (lf 21475369022)) (node (lf 999920078253867162) (lf 134704134553680) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260681) (lf 7674728322658879438870) (lf 3260681) (lf 3260681))) (node (node (lf 3422904355) (lf 1117019160485757030) (lf 3422904355) (lf 3422904355)) (node (lf 8412670172896167501956) (lf 139653278580836) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15369789603) (lf 7305658325498614562824) (lf 15369789603) (lf 15369789603)) (node (lf 3506485) (lf 909817290588504100) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1237127) (lf 3482023) (lf 891817185730150462) (lf 1237127)) (node (lf 103915460010125) (lf 17046683688) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 8486529214475047567450) (lf 1695823) (lf 1695823)) (node (lf 2105583) (lf 855785093665898508) (lf 2105583) (lf 2105583))) (node (node (lf 3288473609) (lf 139646432772107) (lf 3288473609) (lf 3288473609)) (node (lf 135802505339063) (lf 8265042159511796252716) (lf 135802505339063) (lf 135802505339063)) (node (lf 1531274456545771588) (lf 1103489670912180246) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 208915397443676) (lf 12349243480) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 828746454143238280) (lf 1026926274868150283) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17248559281) (lf 9150593966940080570422) (lf 17248559281) (lf 17248559281)) (node (lf 14832853205) (lf 134705073340504) (lf 14832853205) (lf 14832853205)) (node (lf 3227927) (lf 7453277323980437848090) (lf 3227927) (lf 3227927))) (node (node (lf 6778298373) (lf 9150359763266782461976) (lf 6778298373) (lf 6778298373)) (node (lf 8486430125394151096454) (lf 8412697187890150195264) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 792708307113869320) (lf 15369543845) (lf 15369543845)) (node (lf 3522881) (lf 909828290939273254) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548875) (lf 3539277) (lf 792726998811541546) (lf 548875)) (node (lf 127005875364007) (lf 8265060162915189489688) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455598217) (lf 9371927884122838220872) (lf 114912455598217) (lf 114912455598217)) (node (lf 135805189808295) (lf 909801897425715208) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 106507) (lf 3539325) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 1035944469373550632) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 1103472077786349576) (lf 16040845519) (lf 16040845519)) (node (lf 13651140118577370775602) (lf 101165137297430) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 12013723795) (lf 900819985864507399) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 9150566939844758159404) (lf 136352328261814) (lf 136352328261814)) (node (lf 135254830006422) (lf 1103503965503078436) (lf 135254830006422) (lf 135254830006422)) (node (lf 1153061708850118846) (lf 1071971070456479824) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 6375858207) (lf 1117004865827602439) (lf 6375858207) (lf 6375858207)) (node (lf 46734412161093) (lf 123158724870216) (lf 46734412161093) (lf 46734412161093)) (node (lf 140202833862815) (lf 909808497716707336) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227941) (lf 7453250307880231714852) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335443) (lf 3391835) (lf 909823887658270768) (lf 1335443)) (node (lf 1342097980676988938) (lf 900814488306286632) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 14698504387) (lf 9150566957436944203852) (lf 14698504387) (lf 14698504387)) (node (lf 15235375275) (lf 936830095749414924) (lf 15235375275) (lf 15235375275))) (node (node (lf 918828891648401546) (lf 954846692946640920) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879702701) (lf 1144050653250650152) (lf 11879702701) (lf 11879702701)) (node (lf 15101206735) (lf 747674512212148236) (lf 15101206735) (lf 15101206735)) (node (lf 8523817079) (lf 909817294615035940) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256524826167014998022) (lf 13690830855) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 140200686117039) (lf 125356540198966) (lf 140200686117039) (lf 140200686117039)) (node (lf 104576584825608357357961290) (lf 1103486374122078256) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227907) (lf 7674611229068567592982) (lf 3227907) (lf 3227907))) (node (node (lf 15101075609) (lf 1144034160575987723) (lf 15101075609) (lf 15101075609)) (node (lf 112713432342661) (lf 136353669906516) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345490641) (lf 6493992579054663139336) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391789) (lf 999900283352629284) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074117765) (lf 3506533) (lf 936859785516154954) (lf 11074117765)) (node (lf 11068532859376786292748) (lf 1035927976698888232) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 121509793849541) (lf 9150593983432754987092) (lf 121509793849541) (lf 121509793849541)) (node (lf 1958063) (lf 738667310608580620) (lf 1958063) (lf 1958063))) (node (node (lf 1695883) (lf 109960223064104) (lf 1695883) (lf 1695883)) (node (lf 20669939748) (lf 123156845821996) (lf 20669939748) (lf 20669939748)) (node (lf 14295916739) (lf 134702926299198) (lf 14295916739) (lf 14295916739)) (node (lf 206716307161176) (lf 93468421193770) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1261056275853262856) (lf 15436177510) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12953575613) (lf 9371864823832450269238) (lf 12953575613) (lf 12953575613)) (node (lf 1810525) (lf 134702925807678) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 891795195497594902) (lf 3195149) (lf 3195149))) (node (node (lf 15235063971) (lf 774702701744554008) (lf 15235063971) (lf 15235063971)) (node (lf 56630151012419) (lf 7527172407557188288576) (lf 56630151012419) (lf 56630151012419)) (node (lf 1859779) (lf 8191102041038283653128) (lf 1859779) (lf 1859779)) (node (lf 3424567) (lf 8191291207615796346916) (lf 3424567) (lf 3424567)))) (node (node (node (lf 22541666230281) (lf 3252619) (lf 936853182003937342) (lf 22541666230281)) (node (lf 846771849111306380) (lf 1116998268757737512) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449747535) (lf 9371981937213971415130) (lf 7449747535) (lf 7449747535)) (node (lf 17248936113) (lf 936849886958714892) (lf 17248936113) (lf 17248936113))) (node (node (lf 1187981) (lf 864785690750451723) (lf 1187981) (lf 1187981)) (node (lf 105015642841255) (lf 9371846803936382615596) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098999269653364932) (lf 1103503964563554326) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007261) (lf 104463537471550) (lf 2007261) (lf 2007261))) (node (node (lf 86871821664394) (lf 954873077803057163) (lf 86871821664394) (lf 86871821664394)) (node (lf 5033730115) (lf 9371972910223507357750) (lf 5033730115) (lf 5033730115)) (node (lf 14832804045) (lf 6493884492663606050824) (lf 14832804045) (lf 14832804045)) (node (lf 3408153) (lf 7453367395972985421850) (lf 3408153) (lf 3408153))) (node (node (lf 94569074278532) (lf 109961363914776) (lf 94569074278532) (lf 94569074278532)) (node (lf 40136939708425) (lf 8486529200181396406336) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029808136231) (lf 909828288926007304) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195205) (lf 1071957877524906022) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 7674755355251759988778) (lf 77978150488493595035746308)) (node (lf 1035927981531652230) (lf 8265096191712208519192) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1663051) (lf 9150611991234194735176) (lf 1663051) (lf 1663051)) (node (lf 15504023753) (lf 8781650052977196253192) (lf 15504023753) (lf 15504023753))) (node (node (lf 1155211) (lf 3441023) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 1026940568519524392) (lf 12819226791) (lf 12819226791)) (node (lf 53331750395977) (lf 1103486371437723656) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007219) (lf 738675011216506906) (lf 2007219) (lf 2007219))) (node (node (lf 7748434236364146507923) (lf 981884780365135883) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261784) (lf 9150593961442522431532) (lf 136352328261784) (lf 136352328261784)) (node (lf 53332287332377) (lf 101166210834470) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249067257) (lf 7453178242589612261398) (lf 17249067257) (lf 17249067257))) (node (node (lf 1826975) (lf 1008922873824018516) (lf 1826975) (lf 1826975)) (node (lf 55531042086981) (lf 139651399532616) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114587343) (lf 1071938084302340104) (lf 17114587343) (lf 17114587343)) (node (lf 3227943) (lf 7010555471708161441828) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3277151) (lf 891817192172601406) (lf 1089541)) (node (lf 11745452195) (lf 1008900880973791272) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921869) (lf 9150593979034708475980) (lf 44535388921869) (lf 44535388921869)) (node (lf 15168258218) (lf 6051207673089068548108) (lf 15168258218) (lf 15168258218))) (node (node (lf 385041) (lf 1026904284635267083) (lf 385041) (lf 385041)) (node (lf 11879686289) (lf 7527091331768779194412) (lf 11879686289) (lf 11879686289)) (node (lf 15101206733) (lf 101164466003980) (lf 15101206733) (lf 15101206733)) (node (lf 8523800631) (lf 1071946881200668708) (lf 8523800631) (lf 8523800631))) (node (node (lf 100615582834835) (lf 14228185172) (lf 100615582834835) (lf 100615582834835)) (node (lf 864796144030826654) (lf 8412580088802280210486) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610379350219) (lf 1103496269726875696) (lf 122610379350219) (lf 122610379350219)) (node (lf 3350935) (lf 7453277321781414592534) (lf 3350935) (lf 3350935))) (node (node (lf 123158188507288) (lf 1035951068926492768) (lf 123158188507288) (lf 123158188507288)) (node (lf 117111747289221) (lf 126458467762266) (lf 117111747289221) (lf 117111747289221)) (node (lf 17248821457) (lf 7305649318299359805448) (lf 17248821457) (lf 17248821457)) (node (lf 3178801) (lf 7453367401470543560740) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221798021) (lf 3457383) (lf 114361558040656) (lf 13221798021)) (node (lf 103915728511147) (lf 13422362664) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724033677) (lf 9371972926716181774420) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718383) (lf 747674509863337996) (lf 17114718383) (lf 17114718383))) (node (node (lf 1433759) (lf 116553870016523) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578662) (lf 7379562415175108132908) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728659) (lf 134703731605578) (lf 1728659) (lf 1728659)) (node (lf 16712130745) (lf 909823891684802608) (lf 16712130745) (lf 16712130745))) (node (node (lf 101715094462613) (lf 16644137080) (lf 101715094462613) (lf 101715094462613)) (node (lf 141300197744817) (lf 9150539923744552026166) (lf 141300197744817) (lf 141300197744817)) (node (lf 761947) (lf 1103503967650562116) (lf 761947) (lf 761947)) (node (lf 3162383) (lf 8781559988681230073878) (lf 3162383) (lf 3162383))) (node (node (lf 12013887651) (lf 6715389545532692463640) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106405347334) (lf 9371846814931498893376) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 59930162274341) (lf 7674611221371986198536) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244351) (lf 828759099599880230) (lf 3244351) (lf 3244351)))) (node (node (node (lf 79790579942186610048679940) (lf 3449251) (lf 936856480538820676) (lf 79790579942186610048679940)) (node (lf 3288719399) (lf 1026930672914726952) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 9371972933313251541088) (lf 6375989319) (lf 6375989319)) (node (lf 1712305) (lf 7453367388276404027404) (lf 1712305) (lf 1712305))) (node (node (lf 11879456905) (lf 918828891312324652) (lf 11879456905) (lf 11879456905)) (node (lf 135802505322647) (lf 8486421102795223040044) (lf 135802505322647) (lf 135802505322647)) (node (lf 1098999269653250196) (lf 134700509888538) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2089087) (lf 107762072354884) (lf 2089087) (lf 2089087))) (node (node (lf 981871590588432522) (lf 1008916274136809483) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13356277955) (lf 109964048269376) (lf 13356277955) (lf 13356277955)) (node (lf 69825364451407) (lf 7674476113383164837896) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162395) (lf 8781559990880253329434) (lf 3162395) (lf 3162395))) (node (node (lf 1026915284114751620) (lf 123155503644696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852101) (lf 8043699260418551283784) (lf 48933703852101) (lf 48933703852101)) (node (lf 13208400242012120989734) (lf 7305766411889671651336) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3227975) (lf 882796792335859750) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 909828291610361904) (lf 1335429)) (node (lf 26940786663433) (lf 9150593950447406153752) (lf 26940786663433) (lf 26940786663433)) (node (lf 12175256455500754599946) (lf 8265096220299510841420) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2040037) (lf 747678911399510028) (lf 2040037) (lf 2040037))) (node (node (lf 1155085) (lf 83571943735320) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1026943867054456872) (lf 1450033) (lf 1450033)) (node (lf 12396644407632502292496) (lf 1103496267042521096) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1859795) (lf 909811797056897050) (lf 1859795) (lf 1859795))) (node (node (lf 954846693886673028) (lf 1035927978913873974) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823350956087) (lf 9371981911925203976236) (lf 69823350956087) (lf 69823350956087)) (node (lf 66526963769417) (lf 1103492970520854566) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105593) (lf 7231862349700968775702) (lf 2105593) (lf 2105593))) (node (node (lf 12819095703) (lf 1035944471856726100) (lf 12819095703) (lf 12819095703)) (node (lf 112713432342723) (lf 125358016593996) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332690018385) (lf 7674521149379438624776) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408169) (lf 7674638258362913259556) (lf 3408169) (lf 3408169)))) (node (node (node (lf 2483134469) (lf 3440993) (lf 1071961177267748926) (lf 2483134469)) (node (lf 26941055131661) (lf 1144008871808172072) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132727140365) (lf 9371972922318135263308) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315497005) (lf 7674521151578461880332) (lf 7315497005) (lf 7315497005))) (node (node (lf 81605370723245044590002182) (lf 94560953106443) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 450611) (lf 8412535047308448284716) (lf 450611) (lf 450611)) (node (lf 14027399313) (lf 134699570364428) (lf 14027399313) (lf 14027399313)) (node (lf 16712130743) (lf 891803995617148966) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282175639) (lf 14630871130) (lf 12282175639) (lf 12282175639)) (node (lf 9371810785588483047582) (lf 8043681236124437119030) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 122610245066907) (lf 134702926594110) (lf 122610245066907) (lf 122610245066907)) (node (lf 3383707) (lf 101165136805910) (lf 3383707) (lf 3383707))) (node (node (lf 1335331) (lf 1035953267681312868) (lf 1335331) (lf 1335331)) (node (lf 7822338331541218279556) (lf 126458870415456) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778806339) (lf 8191093033839028895752) (lf 6778806339) (lf 6778806339)) (node (lf 3375413) (lf 7674737337554715590692) (lf 3375413) (lf 3375413)))) (node (node (node (lf 188423) (lf 3260783) (lf 7305793463174249873470) (lf 188423)) (node (lf 103915460059277) (lf 15033172008) (lf 103915460059277) (lf 103915460059277)) (node (lf 936861435992506508) (lf 8412724223781565628506) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718415) (lf 7010555458514021908492) (lf 17114718415) (lf 17114718415))) (node (node (lf 1187857) (lf 125353654517800) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 9150449846254446313516) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995625029) (lf 134706147524718) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007707) (lf 107764488765508) (lf 1007707) (lf 1007707))) (node (node (lf 10268876937) (lf 17046790270) (lf 10268876937) (lf 10268876937)) (node (lf 12953559217) (lf 8486484158687564480566) (lf 12953559217) (lf 12953559217)) (node (lf 6241820749) (lf 1103496271471706186) (lf 6241820749) (lf 6241820749)) (node (lf 3293455) (lf 7453223280784909303834) (lf 3293455) (lf 3293455))) (node (node (lf 3020234789) (lf 7822194189957278826520) (lf 3020234789) (lf 3020234789)) (node (lf 13893181639) (lf 8265096213702441074752) (lf 13893181639) (lf 13893181639)) (node (lf 13134568224772871192612) (lf 7231916385199915925512) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3375425) (lf 792724799788285990) (lf 3375425) (lf 3375425)))) (node (node (node (lf 79791760605869320014209030) (lf 3187075) (lf 936857580050448454) (lf 79791760605869320014209030)) (node (lf 4228243499) (lf 981896874993221672) (lf 4228243499) (lf 4228243499)) (node (lf 14027448519) (lf 9150621013826612281444) (lf 14027448519) (lf 14027448519)) (node (lf 974931) (lf 7674755338759085572108) (lf 974931) (lf 974931))) (node (node (lf 14027202705) (lf 1026915279751708683) (lf 14027202705) (lf 14027202705)) (node (lf 9076626847213796245654) (lf 8265096202707324796972) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577716423) (lf 134702523777060) (lf 16577716423) (lf 16577716423)) (node (lf 14093884496544902398014) (lf 936857584076980294) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 156136825372684) (lf 1117002667811340360) (lf 156136825372684) (lf 156136825372684)) (node (lf 13624729795) (lf 123158187999296) (lf 13624729795) (lf 13624729795)) (node (lf 12913288357382577569822) (lf 738671711876317192) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3293467) (lf 7231871364596804927524) (lf 3293467) (lf 3293467))) (node (node (lf 56628540153895) (lf 139648178307096) (lf 56628540153895) (lf 56628540153895)) (node (lf 12101460473106039078920) (lf 9150503904843137646664) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16040911015) (lf 8191210127429340741640) (lf 16040911015) (lf 16040911015)) (node (lf 3457353) (lf 909818390100131878) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p40767 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45fc396522390721eaa910d0f30605487e02990c6a43b072c136521b820a47623fec7dd0ff946668cc80bea433013c12e9217839607ba90ac759017d484e8fd8348a4230ad4136519583924652907c161062d48368e48750825b040c096515580d24552905c28d067908ae049822a8f83221c3e0520985460d22903c8610f51481640b87dd0ea9480e41c8752a403065c0dc51ff81e2098c15d51fd812e03c41319172a3f721d43f151f990e60cea8fbc8390e6547d636891f38dce21cc44388848f43219c3d051e38132478a8f7d1ef059947c68d782cca3df1f243f491ed90fa0cea369c4c70a3a154c3695155851645528f5c22d22eb45d43d3482f910e20ba8f4c5730a1521d643b8874a1d71d7c05f481b910e206a3d1c7a321d60a928e0c1c5238245828f3c4b70cf147960cd8340a3c7041c0ba51e181de456a448c893112244fa8efc0f502b2020a8eec48301b9476e247859a8e6f03b439b51d980ce067c1728144a39705948e5515182ca45428ebc0bf22fe1e928eac87f0f45474e0768082a3a3019407c84130115473e0e285ef041547364378796a3970d4c07a81b2a39321bc3a251c780be04ba8d1c05f2345471606c8340a35f44f4368515f8f4a46bc15450dd808e43723e0c7c105951d3e440874e8e7f457c15446ff8e7e1bfa8e1c09300c207148da91c1845a1e548dfc8810f49469e8d38796a33b01848da51998eae21fc3a64793848a0aa239bc09723311cd63fe80bf0e6e1d82395c7930f361cac39a87410ff646728dec75b017d1cc605f87570eb61cac39887410fee46768ce807aa37721bc3fb51b98f3620e43fd51b78f7a0aa28dac1c5040d46ce1b983d8a36301dc002812ca16b012485a51af91021ee28d6c09d235711f406e51a5a34a02fa8d4c86f0ecd469e437875aa34b1d7486c812ca34702fc3ad91a18e621d9c09a519f817e1d7c15587bd8e6a1ef28cec00907a5456e04b915aa33721fc3b15199808a02a28bcc05f22f1465e0a38082a2bb01dc05f915d0e81465614b806905c608428c9c8610ef9464620083c0a31f05742865167a2ce1e4a8c6c1850259462e14b82fea31321fc3c9518780ca020a3bcc8810ef1461643f87f2a30702fc3ad87310fee0f428c0c0bf0ef245fe4408758a2fb0d5419e5165a2ca1d7a8bdc0c5057545e60819177817e1d6c8bac7310ece04ba8b9c04f015145c60828144a2df058c041516d8ed221843cc516b825a01dc8b4c76322cf21fc3a05165840a458e39a879a83f31e6c05f87350ebd07c60f8801f03f105ce04c817282ef02640bb5161838a08120bbc10d02ed457e05f87b722bb21fc3ab515b809a02a28acc0c5018e0d028abc069052e45560e482108113019404451538d5e44e437e4883804200cc0f7440f8096103a39fc8910e7e220c373515181ea020a8a7c09902ed45361e4850c86771abc36843398676035c19c514b8aa644628a4c7190ca21c3a8a3c6cb060a04fc16282fc8fa31aac1d5856f09dd1cf639e87d0a28b1aac36d473b83a6075435246d389c62084369873b10f544e689c8890a28715742d15141827e0bfa89fc6af224544f6439913b910e1f0239cc8750e721f8c1a251398e7e21c43695137853e0d1289ac0fd0371449637385a5224a2212899c6bf0d4e1c8c18386daa263210439d87e5068d44be35786d2a25b432401a512b8396013c0f951298d6e1bfa3efc7df068d449e3ef87cb91261f2a892c8871079448e36e86fea2431acc36847c38f860d1c39c87e2a23f224444987bea23b0b34865c6e721961f0a88dc2bf0599446626384e2a22f12e433c481d90ee207288ac6bb0e1d1dce39d8772a227014c0f9482d912620b2888c0fb0575443e3c2910d90ee1f0a885c2b905620372884c2930471441e2b4842908b944162d0910390ea21dc41f51018d6e0c7c16b50ff803a00c41df50fd8396096c11c50fb8a0213e408b50f980ca03dc04150f78212047287ac319159142a61bf90a8a1e7054c082811ca1e3047401781f4a1df0aa4876c79321d721fc3db50e9818a03242cd86c30a191f4e43f87d2a1cf1c74872c3190de9438e06480d903694386869850ca1bf01ac36383e6a1bb019407a815f010900060048005000211ac1f883d1025e436e3fc90d990c21da286bc06b090a43561f386018bf2180435250d3832e1b0c2cd50d1819e035401a50cf8bc24336373884b219721dc44450c9839a073c35245098d8e1424035848507cd431e0b0811ca18b03d40c981590365430e24780dca18315b423050bf8d321a7c28550bd8aea169285dc0f500ca059404150b982a6041408f50b78ada11920dec0c301a206e20dbc1bd018a06da85ac0650826021a859c6a70d761b6a858c0d7037142be03280f7010d42b60328411010d42ae24d87f310fe2042854c09d090a10c2287c50f0d3614222d7c5b70b6a1bd22d5c5af0b561bd2853c197036606d439485ad0de9429628585090d8e428a84ec09d06f24272851c47f00d610041bb83e6881f019407c840f010d42860cb85b1213f12042cd509d889211f4218509b8a5e1b9c4168893110542660e88238a12f1b442ed88731093221c42450958dce1ecc433888aa1271a5425ec56d0de912ae25584bd01b94246449889082e304540b8508f8a3e1b52846c6b30da5422e26784d1006942260e882910431) (q (ReplayFast.packedGroup 6 0x2fc0a2815b1dc502fe13c8093038a08c43d288810eb21e9c43787970e8a1cbc0308187006204046c780e7043e02fc8da85eb08ce38b401c801700f60f3c1f483e71df945c60c9806702a645c295ac0670326056c95a52bd8b9e00d295dc15b20214ae63a2886f0f760ab23d9c8670f654ade09792b702b6054c77152b78326019c95ac145003a4aba959c0ef012e02a40d9925f25630c6413452af81de025c05580a9036a06cc394856d06321bd493dc6930c6d499e0ad8fe6a4bf03bc04b80ab015206d40d982670e5212f2914c067032605640a251eb820a3b5a8e9c12f2383019c0c9815924cd469e11687a511021ee415283430365468611f823d1c9945867f38767808a019c8e9412f825e1d9c7f890251eda404c7abcf571ce645847d98049232f42ec81c516184ee02440e2823f045a1e9444087b901c6454610d82a89eaf0194022915120711d9e3b38f671fb6402c79b8091030e040c0308283038a0b5495a476784f21d9c04191611eca3cb40c3810305aa45d47c780491ead45d603081c1043648a28b0c279012607147a08e3d04621e9444087b91e7a08fc071927302ca3c8410d82a506860c327a0c2d5038a024c030827922e6390411f822d0f4e21bc3cb916104363d040248f5ea2e70b540c581c50126018413c92b68107019476080f5008e057c04147678f561d9c0228f57a17640423b3c7671ead45be02280ed00ca465a7abc04501da3da4032916f1d3d3d0603291511ed11d9e0e2809304f208c43d3886f0ece01140768065232e01140768065025a3cf48b78e92825b061c03082d502591eae3d58f628faf017c8ba47ab808a03b403291971e4e040c02f81871faa03b413c91750ed104be8d0812f1fe240947b690131bf23d043d5814920d51eae0818185038a024413b80611dd603bc8ad823b23d51df6048877c825f46847ab8fdb1faa37247b18f27030e040c02e827901de1da43d3886f0ece04ba3b4c093012e08c411781c3047645cc7c14763a54a061c073805d012609e409687630ed21d9c43f886110de1d043d587a90fae08bc15183248f57017404991a710721eac92f82308fb7468c09a85770ed61f6c1934f57a342018414191c1253a0b5478b8f371b3a3cb40488187038a08c43d288810eb21ee47ab8f5501de065c93d834303660584749527b81ce087c14182a5047647847494f5781ce02fc93d847b1ea219a47ab52a3809a04728e0c28300c247046d38f671eca087c04981c522c21e5c4378e9f0f4e478411d822ca3830a0c0308091030e47040e282310f4e1e9443788810ece1e5c3ea9161064a4a7c1a192a31e6e04b40a3830ca547061c03092b2a383061c14192af2015468695191a123823f6c7ea8dc91ec63c9c72a82790126061c081823f045e1e9c437876700ba04be09792a582923ffa8e0c2d5254a3c5a8d0d2a323824a8c048818725623f6c7ea8dc91e4e395413c805d020608fc8d0822ea563061c048806105064ac48058f37038a4ade08192b5846246868d087a6a5630a0c030818701224ac40e282310f4e21bc3b3879722c24ace10f8d9d020604d2958c283030e4abe7968dd5043e4aba951cff1204a3db48098df91ce609dc04892a2a3833d8c6d38f671c823d940308283043e023c11f91c08efb05b43be8230a55f039c956d16b2557052480c52a98b364a9e269854aa40f192c389c7190e251df6903877ca54b024414182d51e6e36747968e3d2547087c07381c5047e457c11847db90721f6a950c6eb0de60da294fd01f043e37ba94ecfe705aa3cf2404c7dd101143e602490f8a4cb011c93251f7896611723bbc87f0eed1e6e00b91f70f354a6e01883c4a53302640ce926aa52f1894187529580d2064c1748144a5270724948c299251f01a42ff8212a51b064c06e528b82aa1432944c1c903e94a1e1f0850c8ebb02fc3ae8861106e15ea8ebd1d704614a0e0329282a50b166c0d0850ca5070124043528181de06ca93fc4810cf149f630d8086a4f703ac23680bea4f3011485d52778a020c0a93ac75d017d474e0ae91d2a4e7012485d52718326142a937c40b010d49b607f847f01b949ae07f9269890203728ccd1990145499e0a2801d23bd49960aa80828fef024c8d1475b817e1d6c43787f7247148ee8c287408eaf02fc91d8756a4c7017404a8735247948ae02e922aa4c30dcc20f525f800e01da104c209017d497613e9160a4b71fd4401c8811005496604d828901b9495e02e80bf0eae21fc3a0807b000e07e292ac2b701b9494e07d81b48fe71fcc43f881109414946034828b01b9493e1fc849aa497061c048924aa49b0b548b5524b8206492616a91a2a48f00e4051524582b606ca3afc0bf0ebe20e44318646a4870a2c33c5241a3921e9a915c21f245548f6234805d06e648f291fc05d247b0fcc1e9522ba4564582919d233017d48ee43f8811093948e602e83f307ad45968b280bea46f12e406e523581e609c2919c75b239201ea3b0c761017d48c637c857e8e630174398522f8eae02fa916c23b055107e60fc8206a45743b4156486b910e21ac3475229840a1e6c41c876b0269480e901879aa44f017410e803b00ed48968e487baa3631be4323516b80ba469c41c879b040a0044003916aa34f01743a4876b236108268d382088fb321843ec517f84760aea396c017017e) (ReplayFast.packedGroup 6 0x1f5e3eb822aa44309d405f92211caa08fc07180831b923f9c93681611d8149b61a98e55007201740ca80931d821e94793830d030a0b4c7ff8149231a1d9486c874f0e8e49d40518079092606cc07e8ffca4cf1edc154526584ea070c8afd15f0455498e37387e7068d0dee1be837b0d49492e0c48842a2d301dc8b4918ca44348847f3524788de1272859c7172165488605f81951a3e3b0490fc161249540961a980ef201706540d947638e361b0c2c4870c864b01dc3a0919b238d0c063e587be817f02fc3b183011ece402c81281c51dae09fc169818704621ea43ec832506861e9c8e682051e824a7c6f18161043a3e7490791098d7e014c85792209e8303d43c9c15f008e461a180c7631e820c0410d821f1f1e40449398dd4860302fc3b18f411eca0c0472c91090f2640428eec0fd09851e4e90f91dd01c646243db82770f25487e13b82d3040a07048eecf8f1eae3b32884d013030e0b4c17c8f2d020644246ea821f05a6038c13b8187020644249568dd4a2eb1e6486c8134a21309dc93991751f1d3d063b18277060202fc16981c51e824424720823f04561e9c8e682050436087c7af8f6924e6369a884c1c504ee08c43d387a9239a1f64102821b043e47746fc8fb3009244228eec21f0436472c1a190c51b724a7c6c78f57820a487a7a0c763038a09dc18080bf05a60be47ab8f6d1c823c5c11f8f410456369c3d3821f22e747348da4f57838a09dc11887a723524734102821f22e63d5c6fc5173843e086c0c391730ed236728b9d27322e63c82180c763017e0c048ee9246a4c30414927c1570239491e6f182d320160714812827f1ece08c43d391cd040a08747ce804f203e491c0c9815b255d491e0c3900b04fe071411887a723521da479b51dd86021d8c05f91dd1eca3754073821f04ee491c95d8277043e039c9279246a4bb013c92f524f9a52064c766924b809a4aca923d013030e0b4c796916b028e3b3495182c7247f1b2c18151dd8ec60c048ee80bea46308c48df87d4a3bb071413b82d323ba37e410f91b50f2a46fc115823b2457478477551dd85a648ac0c991dd0436087c6dc929f193a013c0ad92b2a45f013c054522b838a09dc8ee821f1b4e36740c38103243708c48f5c7a723bf46a409a51dd838a09dc8da91d38f2a46e68df82308603011405f90bb22120be617c869d06011eae8dc83d28ec702fc1698f631fe23f547ed827f030e1d8c72a8ec1047e038c11787a7237e46a43dc8fe7010637243b48f27020a487c7c1822105511da608181348ec73fc47ea8fdb017e0b4c3d58dc91ec61d8c79392671ec61d8c7938193030e03bc13f81b30ed20d0c8e7c7a922c31f6419247ab9fe23f6c8b087aa8fb7063c3ed51b188f646c2116c27504594666047919883f301840fc420980c2082237fc6dd0dfd435603590d4a38711c493151b384ee48aa395c0630e551426284850aa1af0dfc86b515381d2493a894c09524c143c623d923091270a0c925488f80c6473a446c4732365222e02990f09113019493e488780d649ba440c06b24d921fe235923e90ef023c923486f84fa470a436c05303dd219e36e915290cb1b74894407b80ba01ea03bc05d00ed01f602e807c80f3017403c407f80ba01fa299c6df0a6514be36f852e840b018410240a3811e028a0b6c09102d90f5603183d487a7018c1e9441b812a106a1e8c06307a10f6603183d887af018c1eb420b80c2082a103c061040d04d602f81348263017c098413380be04ca20cc0950831107604a841c8463024c118441f812a107a37dc6dd0df514d636f85348a631b7c29846fd8dba1bf2380c6dd0e0108be049822e90c7019c932486182b64a523e7c8770f9d1dc643b8770909721dc425485b910e21b2405c88710151ebe44387ae8f07221c3c1472f90de1cba413c86f104d1e3e437878e908721fc917480190fe216a3f4c87f10011f9e3f487e68f931fa43e447b58fd21ed23c5c7e90f151dd63f487749083210c4204821908620823c4c8430f11215e4338856901b219c40647ff90ce1ffa426c86710991cce449873286eb224c1ba48539126214a3eec7dd10c920ee3ee883a90571f7441548178fba205a3f8c7dd0fe120e641c88628f2320e43c8483790c220da414c86110511fbe44087ee8f1b22043c646e7911e1b9a442c88d0dcd21b644286e690d3222c37347eb91121b9a347c86d0d1d1cce434868e86eb1fac1ba40178e66005a397c72f002d472e0c3827f064946d6030925ca31b040c02f918ca28b03b40229186a21301948ef50fd832a472a87bc6bd228942d604d9108a15f014c87b5099813643f2218c09d086102c604b80b0815b025c056421180d2084210cc069043108560348214842701a4109421780d2085a11cc09b0471422604d909889e31aac27843e780d60f9a0a2c0670289021603280848117019404540ab812e02aa054c097015102be04b80ae8bd31aa42f444f78d5613da279c6ab09e513be35584ee89eb1aac27a408780ca021a36dc6a70db505c604c817082df02640b74175813205d23d2c15724351e8e02490ae8f2f03e485a475980d242223a2c71b0de904be14d91dc817f04bc05f8744845b1e8c1164745a2e23baa05fc12f23a64adc05f91eb203e0f3e033819302b6051205fc0bf22e23b3205fd1711d3e45c40c980671d82))) (q (ReplayFast.packedGroup 6 0xc9e7b18ff1030e3f5413f80831b921f5c72a80e1007201740488d1f015a3b0407d87d300f20fa476b8f83064e1de415d823b04c208bc8df9223242a1d4c23388770866124c7fe87d58b5e130a3bcc0ad06c23f9a193c0fb1fe2061c13f805d01ae0a3c80187791fb606cc0dc816102a63ffc94e83fd064e3ff437c85b120011de67f8818704fe02443ea87d90ef246fc93a82311f3a0044295816c9daf038402e81c3048208c48df9223242a1d4c43b84931dad1f4e07d8ec11fe2061c13f80e100ba02443a0877723aa1f4c4218231045e004411d816d0a563e747ed82baa03f16c40dc4fdb86860d848e582d322e24a727cec46701f6035c147900308de11ec7fe90010b62428486981b90e3a1c3a3ebc0831b9202b48fe8f831fce3f540e180f11ec60d8433b8ffd01d23e747f8828d25b60aec793866b04760614081900305021f5a7ced1fd1f06070c13f82310f4e47248fe8f83007601e433b92951ff93d9e0d183369e6f15bc37a4ed78cee3ff2741c28d034649aa192c1a3064939862e486369cb3132c3e84de386da0f4205fc64d01b902b605680bf203d04be0cf8067025d02fe05680bf20211e961bd83c2864b0a6c86142e78b8618da05fc0ad1d063da2056c0bf015a39647ed8f671cc243f46f180e100723b5c3d28f37030a0b9c1928149205d0b9e0b08d35043a3e7402982e6a5df179435252bf9c7a1e94716521f8ade13c272cd21f015a02fc72c8f651c82071411f80e321fa369c10f92be9cb3487c05680bf1d06396487e8dd525de4aac79687a51d994bbe87e8dd5043e0d4c07192ef1e5a0b940ad830ca5df00e403b92ed8e8248868cd92c8a43f3d8c9108fd4815b02fc056921ea5d700cc0fa52e9859644ec3f08344864b040c192521f9a6a487c76b52e788fe130a972c6730de902b605f80ad1a523b3490fc195243d4b6e1a980ef032a491296bc2670de94b4e0798459015502b607780aca59f00cc1e0529f90861d843a087fd25ad02b694f927925ca02b4969486f87fa01fa056c147253e49e40568da725b605847af886f009e4b3a972c21f1d06369a96bc07b00120f42969d2d3017d4a7e9108f62a34f058c8c351a1a5ae0cda741d221017e02b4741821f038a09d48d38f41253e0d4c8d081610f4a0c341158d9d05a64b8e3d392dd830a040c8ef51a79dc643f46c751a1847e46849398d749d073a0c8d352b3828e06ca8d3d29f204b3d047714e8381de06541a98e831dfb05840d94e83843e40940b28d8e845b00940f740ad815a08b491080bf1dfa031c07e80e7038a3a0c9598e6c9d074b7407381c504ea0d4c3d292b3032a01840498e7f1c7a061419e833705a646d48b190eb08da11bc8d38e82a5bb071471680e7256708fc95f526d80ee00e4736525d838a4624102915f85a60cda77ec0ad045a039c91081c504ea02fc77e915f028e0584736823f007249b28afc195038a457c92e8e6d0f4a38f4740c1491d0149760e2819522be39b41a987a51c7a4acc95b51a78e163a1277ec0ad045a48848d3814710de08fc716486f838a09d4437822b0bd61e9c8e48efca34f02fc0ca80ad045a48840e28e2d22bf039c13a8093047e469a056c22d244202fc05692dd028e06540738d4522be49747d441f7a19207da96fd1c900f54a8e0a48f06a4bf1234917c37707cd02b60ca80e7038a09d492f92df245e02b497191e104764a8c11583430f4e472403f92d181de351482892d107fa413a971d25f015a3b8a923c0e707fa491a056d2df009e03bc07381c504ea0584972879522c646fc3a4822b00fe4b8c11d8f0707fa02b422b8f04a5cb03bc0e28275233a17ac77e874123aa4b3c1154efd81ce01fc9718f0707fa0fd478290a31df94b7e96d8fa925b60584757525f832a409492f92dea5c7039c03b803d1de5497e0278d4524bd4b7e8128fa925b7039c13a823d24dd4b4e0ca92daa58b1a9c1884db98e661efa116d221017e36e496f8147045a038c6ba8e6d038a09d41a99273234208ac3d391cd25a508b60a381c504ea024c9628d75047e08b2962c14701ea4b14970c049230d45ce8b987a6a5bf36e405f916f1bde4b760778195028e4b6e1a981b2a5b30ce419b86c325af0a6c38652d3840a4ace169830c845b08ac11687a70686473410282d3061a37ba6dcc0bf1b72038c95992d31ae94b561b683d2a5a7038c87e8e6ca5674acc6dc52cf847602a2959c0bf25664b3a968c5af03714b3e64e81951b1e487c6f752cd86a60c32959c0bf032a03ac06f8045256643740af80ab21fa06d4258904ea58f1b0c3864db9a44236e496352cb820a0512963c1c504ea4b1c6ba823f04561e9c8d491cd040a0b4c6c791711b3a4b260c28103238d4b1e7a092c524e63b8a962c1c523424afa6dcd221017e36e40e28093032a03bc8f0823b045a0d0c0d9815f02c237ba8afc1c504ea08f48af4db9a4424acc6dc470385361c0c19e52c186ee100c1e1522f809e03bc13380a89b7303bc960823b047a48bc6dc52c38e160a6c19f52c1838a4afe13a915ea57743342ef52b7a36a45b48c652b3a4f23b8a7a5cf451ea2428c7a552af8bce0f0a173c88b215e04742f2810b0d4a0b9c36b8312a55b0d0c19b52a384ea024c152822d0f76001c8e480768d1f0b5c39e868ea52b0ff47ff527d86ee0f0a937c1c3007649b6115924100ed) (q (ReplayFast.packedGroup 6 0xbb41c0c38307021a92041c0831fcd124e3fe83d0810702b403e80831b9203ec7db92a51e4d0e76049827f23ad0c9e2b6845c80fb02b41ce807d064e37540748677202d04b616a812d22da0812193c07d092602b203ec39d015a1f5c0748fb3073a1f5c07080e9015a01f433b8e7e84c720dc2be407d873a1f5c07480b701be0c9c05684a71eca16dc1468355032a478474f925d04ca098c7d4874100764b4403e4f65843a478413186771f8916de253839d0fae03a419380b7015a07148f0823b04ca08ac3d391a9239a46d416991710b6e3b3494e90389d9b0d840b081b7258a16ba2dbd069025a3d42253c39d0fae03a419380ad1eca129c10e86771f79129e0748fd5209e01b40ca8355051a025c06f81b3037216d42db81671ee6129c05782651d993f567ea86710c693f5696d819506aa0a347a8915f256d3d961ce87d7064e3d94056436786ce0d7c37a4fcb838a4ad47c7c2311edf0b4c8b94f6581be02dc07486771ec93da623f83e69ecb071483482310f4e46a40968f511f6e413a79ec1651dfb104c0454ed7899613ba766cd450de91d4e7a08dee873b02b41ce87531d9a40423bcc28d01f61de2766cecd06a203ec74fc1951df91d4e1ce9011073a0c9c3a980ad1dae08747c78ecd1d3e0d840b0920f215e0c3435f83029daf3d948098187050649347968e9f9d9a055c07d8361032606ca73bc1c1244e459c10247a99e823b323a9c39d015a3754249d0111fe23b321cec327015a071413e87d7073a0a3424987531ed20d44720803901f60aec33b823b1d3e08ac92080788ea7124c1468753043a3d7c7b4835123fd1d4e2498f69051a09f41a891ff1ebe489c3a98741030649723a9c28d04fa024c03092270e82210c92e8f7703463dd2249c28d0926060c0c487a9043a1d4c6a28fa920a603ec1aa82bb04c219d437a85ad03711d4e1a88493030a1ea410e8753051a03ec15d823b1f6e071413e822b0f4e47348e48f3d1d251d4e3a98ed68f5339dc3d4849303060a3413e83551edd39de3d484931cee3b5a7ded1fd1f8939de0c1828d04fa489c3a0835524b91ea6249818503060a3413e835124ba1d04913807700724afc3a9c351051a47fc96d8f20892709f40e280610f5239dc10e849301f61d4a742c40307cd1d4e14680930ea643ac911822b04761de61aa82ba8ea719dc335904f08de4152249c0fb06a20a3404982bb047608ac3d391bf2446472490a875308ce3a1401c887700f210cc24983e906a206540d981611d5e335c78282610ef13a1633b866b1cfe11bc7424e778f5239dc146827d06aa06547b7d25d0e8249b273bc1c504fa39dc115823b051a0d4480082bb018a497419b874105a601dc95b80391c791ea613e87a90e8207148ea822b04763dbc77180f122b53dce033819f01b93dbe3d4874104fa07148ea822b047603c4146835105751ea614692270f520d4476bd1fd1f511ea6078827d038a024c03091ff057608ec33b866b04563f148618fca873b1f5c193827d038a02b43d48f6d1dae0e740c1818f03163dd478b90fd01f6390401c80791ed20d840ad8e9f1eaf16c40dd439d8fae1ea405683271dae0e747b64e9f9ee20ff47b9439d9f7a08747af8e41007209f40e28f5700f21d043a191d50fde08ac11d80a11d3e014c43681f1005e174c2f381251ede13741ce4f579f7a3da410e8f5f1d3e09f40e28f571e2e0b547ea822b047607c42f38f6f07f63dca7dece4104fa071473b924d04563c5c1208f5f1ed23d5c74f4ed79f7a1d049138ed69f7b09f40e28fbc9f6719dc7b84f4b86b61bd276bd1fd1ebd39e6361871b0b121c423d4c0ad01f61ea2739c3fd00f21f663a5881709411ea63eb83271ce6087405687a91f6640e41b08eeb02c2483c884830c8f530c9c13e81c504621e9c8d4812d0f521f648e691c9015a1f5c739821d1cf2400c7ed8ed71e7b3cf471e816100720c3403c82d31ea6082c1fe83f507f617ac7a550039d263b8c7dbc1931f6d39e6869827d038a08c43d391a9025a400c73c519783420512801d1fd1f52341c7578105009a055c05480ab023e09942b786750de93ede1b092449cf347f47904e738fae0c9c13e81c5015a39e40c390031ce600e47db5003830e09f4801922a9f6f43f403b4e79864e1f5c13e81c51f6e08c473bc27d012601843d391bf2392473490a807700fe4674233803d00720fa41e685eb1cee48bc73c4fb7815a0c9c7db87d6a1fb1d047ded1d504613ede13e81c50126018411887a7237e47f48e491cd242a489c03b807f233a119c01e83e9079a17ac7db922f1f79434e8fe8fb2a00708ec131926f1f651f5e05690030fad409632f870c9eef11ec2368f770ce23dc27f8c0f71fe1400e07d90032049430e8df846f242940966f78351032a3bf46c74f839f064852801d0fd204940060cf828d06a20b9419b4ffd8c9618d27f8c047234d3e0e15d91bf047608aa3ebc0ad01f61f5c7c18da69fab1e9c8d481329f3b0d847b44f839e823a7a3ebc3270fae02b27b1c28f05751f5e13e81c50fae37e46c782310f4e1ea48d487d9025a3f6c6ce8ed7832639560a981b28faf1f5c7758047232d1f5e13e81c504621e9c3d491a90fb204b43eb90c506c23f6c77147d79e823a4a3eac06725190c9e05683271d8203ec1aa8195036605847f347d381b6130a3bcc0fb0fa9) (ReplayFast.packedGroup 6 0x208a9b3c4cd0a954d9600d802b03dd4d8e04b809b04dd4d8601c8076a6bf1c74388535d8e3e4d1a9adcf0904dd4d661859346a6af21a442685d8a6ab056c9505353803600ac0fa5211812e026c908498b85ce262a9a8c09d01363ff29a7c551098e1454271534d8052006c092534b813a02649535349807201e49068876a68f1af436d5039a0721faa915d22b09c14cfe3258678a67b1b3c439884910b61a0c2ed533ba67a4cec0658029028a4d144ab890b0d6606bc8b889431dce157499f53458d7a1c8c36d53438d664d0615f91f0a67f147c28a892d1276486c8b983ab127e0ec449a86df129218ec8fa533d8052032c0ad8144a67724a448580cb019a0cdc0609171037239e44af831f1db94ce614881d104254cde145932a94e72a3453e839114e54cd609f84cb09de142c286848b1d094cce24590d4a66344ec42d824b05a14cbe0eb81d90d494cb6049827521d54cae0e48212a65311c41b983d924b6107a742c3771d094c9e07d836105754c9623a83730bde0f62991c5ef07ad4c862b48ff0a63f02542398842a63b039c0748f9ea6370524099457d8b3e15f298cc19b02dd4c5e07d9315832a0372989c0fb2623065c06e530fa08e0fe482b530d85120954985c1cb04714c2607a92e0a60f01240424891912221c2982c4d509fe0e0c35252fb80ce4bea981c0570f494bfe21b84351c510c5697f8314a3e747cc84652ff8d7a065497f53019c62052470c52ff83761c8497ec30d0db54bee035850ea5f3123438652f781fa03bc7174f4987fa0fe47a452f580a6048a979c28d066d4bc64208884a5b7026c14980dca5a3040c70d52c58fc20d1a95fc0c7066d45de02f9176a57b015c2f381f4a56f015c01a52b58b120ce2955c2b30632029413652a584ea4a8e0e1823d04554a7606d80c90426007c043525d890a497294ac19b05260cda808c55920221682946d10d0fc549e60ff8fe0a4df16f42ed526d8e461bd2934c56b0de9049e2b584ee8243049c00e8120a4cb1334277525d86fe0f9a92ac78b02fd0f1e167868b0bbd0ef61de8021078d491638f86f4a48301442288379077d48c615f87c9059548ae4108884a45315d42a885a2a437159c26684f0a3ff1a2c2ec51fd903621242ec868909c147ae26684f4a3cb190437d51d7876a13d28e5c13f236f1b2c28851a78d960bf28b9c4cb09e545be1d884f6a2bf15cc37d42d9857e0c7c16c5109899613c287ec3b50bd1434e083816ea18710a46ce50af8d9604fc17e50ad8d1a0b32842c5c30c61420e2b484290a8941f63c48884a0f720f42d0506d8d9604fc2855069a2061b3a82ac2bd0599414e2ba8532906320c481cc81d09c5407e149833ca02f21cc36750138e4e1bd2808c83d107e206c43a84e30cfe1b3a805c5c70b8a00d2801c4cd0a893fc626985469fb70abc92a4fd59f1e19e229ac5530a693f2e32b80dc9f8b47ec1a34fbd8dce19ec3674fb78c961c3a7d9d1f30d9d3e762ae817d8122023c0be4f8f8902130406e4535898e14d27c1c29323c93dde03087fb2376458c8de800d040d3dd604b80ef01b93dc600e81ee9edf15a42a54f6d80a202aa7aac05303e93cf607e901e9cc703a407080e71cc53cb61e9923b00f53c9e0cb80fd24d1223602f888d21b604d278bd19b0e993c2635481f49dd717243184ecd807a0fbc1e9923b00f13a7e02280aa9d2704349144e818046453a73fc59109a6151229fc199021a05ba0b8c53f02e13906361870e9bf303dc6f7c04b215937560ab81449b4f179c1e2856709e1367626985650b0215123d4c1070ea706440b744a781ca010421e80a2815b46dc3b54083847a499203ec0ad00fa020c80880fb094e3edc79644a78f524aac6ea426581f63eda041c07d015a020c253875300de03a40708da71b3a051c6f78e6d1dd647840268265036e049c35585ae9bdf3b8c6cec27d038a36746f78e811c7a3e3c8b84def84fa07148f0823b04ca08ac7b78ecc9b3b3a4c6ce8e2c9b4f39fc8278d9d1ea205248414d9d84fa3f2a3a9cda71b3a1d4a6d3cee31b3b129c6ce80df1b4e49e472080e51e7a3dc26cec0ad094e037c7db8def094e02d406f808300fa051c05683611d3e3d046ce900b020637e274fc1471e4e363a6f7cdef094e020c74f80ac9bdf129c03e8f091bde45bc78b4f099e0a03947844df984fa07146fc82d524353a7e74f87529e2f413c0728e6c9d3f02d406f827d038a3fc41b08d9d1c1a040c0728d7523c23a7c11d8df904560b548f54f099b1e49e47164dc9807601ea3bec5d12579182e305846d08ee41ea305d08508d641f22dbc6070c161a92253c08300fa051c05684a71f3a3dcc07d80d7032a064c0cb8f6d1e2e3dd47bb827d038a0184049818b1f05129e0568677015a01f4041877d01f6051c2db81471b9203ec13e81c500c2024c7b980d70306064c0cb8f0920d2129c8364f0984fa0714030839d04621e9c8d48f5502060b5409a4dc984fa07141b08dc920713bae07d804d0156049c2b786ab06cd1df677180fb028e0d84805877c9d274a8c749477d86c203ec0a381b30306064c0cb827d038a01840498eeb1d261df47844f7381f606ca7aacf5108da3d523edc0d703651df608182d50fb61df27b2c6c50e193c9e07d8361036e12ec0454dc9a4623f6a3ebc5890b7116de1aa900a894f11b47c142ed85c2)))) (q (q (ReplayFast.packedGroup 6 0x1a3e35e93ef0e2e18642628669222a0c749fc8593122a26744cc89950d7216f415f86df0d1d3f7635e8f7f80d6019c2864db984423f724d8c6bd00d6019c28686bd27de4f7c9ec861f0c3236e448c89b1136936e635e93ef27be189430c93d90c3e144c488897d1363164c2628019004a07d431284dd00d2009c00c83c31b72144c4d881e307263dfa6dcc6b912f625cc15f81e30b7a1b7c6dc82caa7bf1af446c93df27f7189446753df8a264fe446a53d9a74a4f6430c93fb0a264fe44ce53d98bd607fc9fd851327f224529d2c6190c4a4f62843c1e3123607fc4df48e1a7e65014184814725f64f7c31288e0a0f3086c10e8de6a013237c16548e180d2019400c80250c3e07d44708dcd200a3e1c33b866900764e947ef90090442039c13d940d00ed238600c80250d7a187c0fa861900ca238483c821d281141e60328dbd1f9a087ca0348e180d623044708203210e19a4a08867720f2503c816541180d6019470a85ef1c15503e00c802503ea01ac07390791f824e94913940da44a0aa283cc8cf004e00641f785ef20f2502e9fc83c2a10f034403580671eb241fc16a85ef20de4b0c84353ef81aa0344035806727de166aa04ce1100d201946e68019004a19dc30f8de703ea086c6de54078032009433b861f03ea3e82a02d3df2807034406181baa8031af49fc53ff913e01a400c802503ea22d40f18f869167008c00c93f902464ff445988af0a26189445553fd80d2019c745806900ca05246c053f980d6019c4cbc4cb0a1925d69fc861d12ea22cc4578513115525d64cb851b0a2e25d24cbc9970a4225b29fcc8a327f24fec28b899d03fe24529fdc91903fe26d29fcc8d90a2e23529fbc1231b254f7e9ef93f2a7eb186445153df86164fa2451c89f27be228a9f9d2fb27e30354068806b00ce4d1c38b859b0d7a4fbe269850ca7db051c06880c3268a06ea8bad17504154fae011801902454fa606880c3036937fe03380651b460b546ff53e7908215742d053e5863e21941a288998fce22629f1d13b05994f86886883ea7bf07fc45c53dd84aa0aea47ec1df03c623f27cac21f043a3e529edc8cf27b324440ff897ca7af00541ec53d5803200940fa535b8de24d6a9e9c7470ff20fcc1e8800900f11cae3958206a7a3449c1a353cf86da0fb41e853cd83824f2e1428206a793126c96fd2df10294f1e02280ed0109434686883e6a78b12341f353c38c0a4caa9e0c71920494efe22893bd86f210c29ddc6c50e1d4ee639d8210900f106c3218839100d4ede296816c8ed306143b453b580be063487553b381de02a29d8c54121514ebe13e820a9cff062c09a44218ad2108473f53ad81da021a9d4d3a90f394eae11587ad27531f743215375a6ea190a9d3c3bb00a617a29c2cfc50da912ae2dc92fb0955181e2c487631cf21c6c9bc93850b7245c417884cb0d56141c27790a30c0e1a929d2c1e503be236a9d1c069042600ac06e53a190e621242ec539f8ca21b04386539d89964e6e36586a4a71b18ec9c653998e5243929cbc04701114e561c983c709ca1a2434685df11be0b321e3c81f104621343e483c6a7271a2c16753918d96142a9b6c67f0d024db29afc6c5065a4d7a9c7c4d30a8a4974288538d872217629c5c19525b54e262148462a70f170c1198632a6ef18fc050880d90d22034223529b8d96141a7d8d10d109647fc1664f5d806a422c278811903653c762a885750a5d398600e929a929f0c7c1a348ed80a202c2465c09d0136398244ec35b029522262b985a483fb147c2ae8fb28297052c476890b267603340608097003600ac10888cb270e07f40ff894f1112184c4a481f303c236c472380e11e3a02647ae809d1f52253c44e890b019a032c04682d51f460d040c286f70ca24ddc7d8538791da027404b801b013600ac7e98e531fce08fc1208fd71efa19dc0f985e708be3fa47f184351269452618e8f478d82452271fc6690c6938ee7a38e3f086a38ea7a3c43708723d1a978d2f10b453de62b68f78a70b132c2c486c30a154dfe04e809b05ce025c016801b26fd4e0e41084e0931718fc4c5538190b621cc36a537f88c6118425883c2a6fb1acc8fa533d813a026c99e537b859a4d363e4887d0d9d4cf631d82e712014a1e04b801b013600ac0fa826ea423025c04d826c9277176c46fc84d0f89052e0a588ed06b70c64908414b8296255c99d80cd0056242c10888df11961acc04e809b06b6250c2ae912110e6216c36f893f26ce0b9c49d89490a2a078499e4f198d8e4a1a46fc09d013618f4173894886b70d6c9a6835d11be1ca4465823b003600ac37a856d126a02840f781df012e387246fc01b00561aa478488df198d0d6e39488cb0476025c00d802b0d5615ac37a834b06b607bc0ef8f191c923de449a80a11c6e0b5472153798ad644229bbc4750ebd4dd641c90ea9e33026c1a98f189cbf090411e8e5ea6e31aa437a4e499c9208fc7cb48df83be079446f4f79813a025c25b84609317027404d863d13153c667c58f1905aa3de288cc51722314d9e04e80990ace4d9a0a5c90b00520c2c00d811d019a00ac10880c1230e4cec45388cb057e0b343e3877306c20d4c0a593711d16087c7465371a6e2052416a8ec48297052c6c482d51b014dce20383e6a6e336240a48eeea6df15940da536d89c64dae16693698f92) (q (ReplayFast.packedGroup 6 0x41360358ed520993c0e0c5924c9d9711547068ed51d952246448833a9dab05844ba4ecb80d601946f68df307e237c2706c05b0b624bea6d5c2450e7d26ee8e682069373132c09349b59c1a10e46bb4495843a3eaa02dc45500b6125248cc56f1dad238634082cc80b7016c34789b925d24fe44dd86cb0676246446cc87311a344ec88d483f80d601a47fd88e11ff1115622a806b00ca363441f8eff07fa3c0241fc06b08aa3c0c2d8805b08aa01940358d8d00d23afc33b88d91da9115641f83ef00b60fa446889b51d96115246cc21f11b126d61f783f31dea26d46d58eb0936b01a4761821d11b1234641f83f507e63c442d88f0a907f016c0328d9511a220fc03280691b0201ac03386691b2e17bc4da86c70c221a7c28648d180ca16c441fcd9307e2364202dc0650b3a234441f805b1b2545e63fc91bb21b246f400591c680b7167402d483f8b3a1a3c06a80d100d6019c28f85131342143c974859b00b6486a2d3c7c50f42089202dc8d100b61a3c2d3851f0a2626849fc86cb0aba24842d293e12235169e03285a7107e21d43b8815122f205846f95179a11e22ea8b2c69f0d321432863c541229d404618c90129da716f42ec4e8185064932468c8d11da63a0277dc5e71ea93b7e76f821d0442401433b8fde9dbf3e1c7e6821f0cee3e82769c16127d1385e36393f89b9f44ec16848d180b60fa434780d5018601ac4688eff0986373c28f8513134237fe2b791089b9f01a40358ebf1dfe19dc76a821f1bfd234602d83e907de0fd476584551dea373c4688e1727aa3ac270bc0691d8608743478dff9c2e2392468c0691d861a3c1da85e71d62087447288d10daa156c8824dcf87ea0fa41f78ecb08aa3bd40348ec30d1e37fc758821d1b9d3b2e01380190d561aa41e18cd088ab035406184c30cd211540348ebd1df617bc142847908663b2c8088ef29d9701a475e86771da6087c0738efb050a10cc0698025089611349728e29218e08e4765823f233a480c43b44558892115476f92e4a18f034406190c69dbf03440618edf218f0c640dc4edf81a6009411c86349d03016c1f480d5018601ac0348e811dca3b8475d84c307de10cc76f84490cd23b8c774847106e60a142f788069d03016c1f480d5018601ac0348e811fd6412c82b83ef098619a4823843320ba112423c82850bde4144808c373100d3a06035805b07d21a3c06a80d10186147c1fa851307f6412482689a12082130c224845525d21ea49544e178daa4f9c43d4e1587de41126ffc02700324aba6e7c8e52022235224ac0230032049202dc06b00ca016c24a8ded07fa412a6d5c5e727a9125624a8709828e4fa224ac49500b61c241fe806b1e0136a6265856f23ad271e35786fa933b087444f4735885218c2384c49507fa1a3c0b088bb09331b5443d88412285125624b868f092a147c28985211322268445d856f02c2442224ac05b00ca01ac705434b8e6a0f6202dc499092e12541f883f306961c9c333871900b61c244ce806900ca37324cec4d30a5601944e385411c2a267470749c781a60344035806700ca385c28885ef0d961b1c19f8dff123d26761b9932524b61062384c499092a0fc41f9834b0dd61c9c38c866700b63fc406880d300d2019c0328da11b9a4fbc6d486cb11260cfc6fe405b81aa0344034806700ca016c2cd8dcf1b46385c14285ef0e1236ac048818526e90d2e1f583f307e201941a58e0692eb008c00c811c91830dcc20c48a3830a45e2384c0d11d010d2e013801907d2228c1e185e70c261aa41df83f307e2125424c868f01aa0344034806700ca25d46d08dcd1be636f438493ef0b361b2c2b486f5069637f416a891f1182504410d866b1bcd0d2e06980d106951c2603280691b9a1c24863870b282226744e386d510f621047ec50c780d201946e681c100ce368402d8dfd0e1e062c16a82830cd6379c10d889b22c9228e1f983f100ca25d46f992e9218d1c2603480651b9a019c6d086c50e0a1b043849411114637f2974c6c327f1431e06a80d1004600642cd90c724350d2e1a5833ea10f1f04439508183ca18f42f04fdd91b637b27ecc5590b453cb600a80071e593bc61f983f91de13d3e6c683eb1b15236e1f983f9208122ce3a0918507a1228e16a891e8d1f1a3c46d88a31156187c7a748a39fb244cc46d88b30c4618747a788a327fd3d3e7ee8fd91e9e22cc0348019004a4fb40fa90811f0e0d841108fdea103087410f83611f413f7634793fa9fb3236ca014f4f91b622cc35e8065004600649fc93f68d1f236c03288b30d1e01ac1f4897527e21af4a018fd9226601ac034806707e63d3c7fd835327ea419c03a82d511813f6601380191c160fac703861f281525d603580651c260fcc84048db91661a3c97d86bd27f24fc4184897511aa187c46d93fb00d60194013801907d20e4c1e18e0707e641d27c0d2270e82080c421497580d601a400c802512ea3e041f98ffb0c3e08740fa8fc09f0301a40328019004a373430f81f51b7a186484349758c3e01a400c802503ea4e947c3862503c625ea459c1bd0e464d6435e9133116650044ba4ecd857e4ba24d8c61912f926561b68ecc922b3e041108fd891c301ac034806507e20ff46e3468f80d601a403293f325f61af4a02830911c24f7c9ec861f13623f743478dcb1ff20fd431293f912d9) (ReplayFast.packedGroup 6 0x12dc2dc554b8d761c32aa4c4910c8219e2aa3c2bf220155160f29543857e0b2aaa0c1e50dba54fe95786e6aa7b54a458c553baa5231da1c3c03300420e1aa0ec3972839212e3f5884b283948c691886e6a82b42541284387870e0de4a0a55398bd218841df553780b62442a9ac5610aba158c60f5533809e02aaa98c563184954be25d85b8aa5b0c7c931552b909e21443e488212a460b3aa94c51529b5549e34086d0aa4b0c7ca6b55238d1a139aa90c6b10da1547e3589340a6db4db4a82551d83ba0b2aa8dc47d091219e2a8cc09f04e1545e3e387c910421b9c34284e6aa2b18ec9d054dba6da536aa89c7830fc1544686685daa10f0afc843550f853619e2a86c6c70d4951b6a36850eaa170b3415f8b2eaa1319d4138550784ae19e2a82d4c90d9d540e06c833ea0d341a42d155018d861a92936c31924d953fe02d8982a9fb016c4bf54fb863e52b2a7cc0f9010d53de0188021024512d625a80dca9eb1a9c39086f4a9e7135401a54f1853e0d22a77c13f0a1d484e90986cea9db0c5c67f54eb8d6e0c7c37e54e99fb619e2a73c71d0e1953963638506a9c71b1c30854e18d7a141aa6fc6c10c2152a6a548896a9bb1a7c34c850682ef06640bb54db8d9e21cca47d13b1036523aa6cc68d09c5535e3e1911aa93b1b74a4e54d590b61fac439910d11c32384368507da0fa0602a69c82109cd534688682d0a99f1efc16554cd8676532e0f194c99b9e21caa63d213067553162638f1ca987135c3525495a92a139aa60d0ad09cd52fe02b81f4a97b446c9468348a97703ac3ab54b98aea2242a5bc34923f61b42987d30f1be549163539244a96b00840fa526d8d4e49b2a59c05304e1440e88186d4a96312c42dc54af857e3d3484654ad9f8a42321dcc3b9295707b42f454a990ea0ceaa53c19101b9529615a943ca9471faca50d10d2235527e02b8270a93b216c8fc549b880e143aa4cc5130a2a305a887d10f05a1525e2749495a6d20b42a49c0d702dd52460838124a91f42b4271548d8dba1abc7d953d3861e35229e4c0e92791201e23a8806a6ef158c9bb4da780ae369a1cec1870739397e07493d29c93397c724548b89a641b22bec46d0af922360c6888c825b0a0c09651c381d2470a8d9c0e723654dbe0c8936ea74b00fc9d251198aa644629dbc189276d4e262b49388a73b1aac9ce532388f24c8a98bc28d262d414e2a89052a91309fc115548788ea107aa42c471225143c60c790f0911f0a0444750bd8aa242f2a30c1d328c1512e02b944a883311a420c543b833a50ea863c19d218d50b6078942ca5d34de4974537f8ada4dfa303c6c30c0d520e18f8864a587068c961548181e602aa79ec1971e7951fe07b888690ef038443b546b8e3a51aaa17c5fb285d51f63909346a67b18fc99e539f8e324e7a9d6c045275951ee185934482e306740b852d3809a4b4a88ac717222942261489088930b186c4c2472b8bde1caaa3cc48f28ef0a5406e480f8f6a203a4d7c6dd0dbe26baa3ac1e504a151ce0e48210a8e3078c45f546f8b0216e2a36d29b22e151ae19693baa8d3078431e926ea8cf0a2c10b5465805e00740fa5463820a007401883c31bfe0f02a30c2df0429517e0e48214a8bb1a8c17f431586a60c52796c0f3015d1cae796872aa8b7123c0d1870b0b354ebe0e293aea8b31b0c26985930a0d515e2c98ff0a8ab014c09254538ad613c2a28c397072629c2a27c1c10506081274fc0ed1d3d047e023810502aa047aa26c6f3046a09baa25c2552893179c0e581f2a88f13342a35445833a434aa21c0e508de4662a20c6a506f650fe2e68034a2731abc89c543d8e4e19e220cc36f086a10629f6c5fd2789150e08a8543229d245648a821f27d939560c980ef1ca93d9619e8f65066d50ee24385410b3550e608691d8a86f173c2138630a6df4dbc8a75435804204726eac10505c23752a19c19f067d50c60e48218a85f1a64349869f0e760a2c109542d84b250ae02880a8a8530fdc21e804101ca11ac1b693cf0fea46ec3f788150732145c24d54278122040c0c2872ca84b0db423584a70ea2508e8dd83d0a843012c2088084a83f06d49cc81b2a83b18ec2ec53a18d6216f49d086d0a79717bc9e5541b8ea21e3c0f454198ade13d2a0bc553098e138289cd1390df550560f785e8a8271c64386541185a64a528ced19d0d1d4ba6033806b0a1e0354068921b25d2166aa07c7190de9502e34d86a3060550261ae86f4a80f034406181b2a80b200c20d54038f2207a29ffc18d238d4fde90d83be9e07087c13b8f02a7eb062c74053f38ad211829f8c45925c94fb610e8f9aa7cf01ac00c80251e123412116c01904594f86068802302dd4f7e34f84f4a7b30b4c09953d58d8e14429d2c24501453d2e2bd883b0ed90d8e1b18f4aa6b321f436a533583820812957c7c905a1480e6c38ee107e63b92820d2031bda0fec820520387ea0fb46f5405b80b646762b992fa9e9b44f41664ed581ce087c13b884322ee1d0400280769d970fcc82b4e0d87fa412222ac5ef2799016e765805b07ea0fcc22a8e0d1daa415a77dc1c503f1267631e81e5107f0b4446f85e080b71154765806b00ce009402d883f233a0fec1fe907320923d3477d81491f7e05844ce519d80d63b54825504d84fa467202dc05b08aa16c48264e77843a39da8ebc6cb2669))) (q (ReplayFast.packedGroup 6 0x5a560a09164ad270504b48c50d2d1f5914285568d82820bfab14d6212c515a2e09f906d2d131a8c8d356878d361a7408b52dda5ba1deab42c6cb0a195a0e350869905f95a0626384e697bf11f42614a1994322f7a268c4cd09a2453ab3fcfe1043a37a2b29c5c72ca559f62e185e8acf7095433c536b8d964daab3cc15b0a1d59de0f781c917d9307e2918c1eaceb193cb328678acb316047f854c38d6246ba6d8c5e71b61403e36f8bba9f2719243194e658d8e530a72dc09d2cb1393e727900f1cca09047d04e4f9c9e08f41228e5a9c9f393c11f8f92ace70c7c55856719dbe0ffab37c163062d59b606080cd057559ae17d923f062d59a6b10939b89a64e6ab33d2a90a91597e06d965eaccb0a241478632acc70a2411c55cf818a573ab30d01d1cce09147d1517b81ae45eab2fc0c9057506660cc810d0289597606380db098619e27b8c02f1ee1596e7ff8e0f043e40bab2cc3790069595e1bc951b0861595621884870a1d58ceb198b8f0a322ea2b19c5152c65594e00f80332a71594615a82708c1711cc305564f870a10c2b20c48d0a1d286650c851f2c81593631f8a808f871f0c165564ba7de4beab24c13f17da469cb23c2970425591624583e685b31adc16c56438b86421431b81cb2c4d590659e8b410a2a2d12b1fc63f150d2aae2f78aaaac7b29e45518497150958ee36496210d49583eb078b84ac7318fc129563786ee4342b0ed61d14813e56b1390849bb7376c6d88f951ef958d60ef8222ac67147c5c556318346143ab17ca93282e2a72b16c0c7018a0cf2b15c2e10a1958a636594c2ac4f18dc3278238ac4b2b9c28a8ae2ac472dcc7d95621858a5882abbc06901a655da576caed162e144c582561b81b20f9a6edd61b1bb558861638034ac3f1204261561d863e2952601c29904252816b0e8a050a46300ab0ec51d0a2a281aae8c6fb0d6a2f2276ac0611da9304e2ad84970b5128266098a092ba2313ab0dc22104363702b0cc6cb09ae0b1c3525141a2821beab0acbc1175e144c5ca4c518ae6560a60ecc1d2c2a3142b0bc13f20da143c26a83e6a28353ac596857516552fb6365914097c304fc17c4bdf97be2d5a5e9c5151651287e50f8bd517c2144c5f64a1f943e146428a8bd2983b307462e851318f9585628c85151829376e7eb8f951bb5584e164837aac230154091560f863e2ccab06c143236d225e5f5857517d91f3e3e78896ac17042408586a4ac13065419e438989aa0e22b03c2bf165958160ff9100ac0707141ce4c79954607fc63c557780ce034419e82f88a23162c0a185108aab1554abb9583a952271aabbd5772b05580600c802700ca01ac1e28414ab1f0794ac749dbac02146428e89daac032b8c29289deabff14348cb8506ab570794ad555fd80b623caafdc0c7018a0cfaafccb730d9d57de18f8344abdf0e5caf755f58b124e7aab1c1e52ac51f5e38d87d6abe71ed412955f19006204a2aad5f10aa6155461255f19892157c61755ef87262ffa804d0090bb550fe36386a50b97172ca1f51f7875647daaf6c3a509e957ae31e81e52a7d57a602b81f6abcf105c29755e581d61272af1c7190e1d57862cb870ca7771c649dd55df81d609ec39f559ba6d2139aab6c1e52ad953660f1959a903b145c3f5911d103a536288fd483223e550aaeec1e50f620942aedc3090db51bfe35a86fe8f6b1ed442855d985a244ec3b744b583fe17ca1edc3db0711129625284b4abaf03d404555d58a161434245859aaba7013409155d18a423022ae7c0d90985573626a9500ab9713541ee8388a6d713543525119a6d64462ae4c51d29b5571e18290aeab8b15cc3885105a20a1b3a91fc13f247d570e00f8033077d3ef67de87c905961a1c3408fb29827304c50455c18a2a146428e8a06ab7f1acc3588b549827145c28d8c1298a3314428f8c0a97bf2d9c2898b4497a345c48524a1f97be147c5e84a1996a614645a04a09943e28242898a189157016c4554b738d5e1acc3588b72ab7b171c0ed4e77850639da7dec87d1f7956ee354940eab730af4357937a8a6342b429854d183be0b2a3d8d4d10f6156de0ef9542ab6b216cad9c7e1069156c6ad38180a8831b04a2055af848a0b42aa5c7172a9556b69c0867b0d0e4deaad5d565067540263409008ab53532436a55a78f0a1e2c88686e70d0e0b32ad2c55d02f548c631e9230ab4707940f18a36a463079491855a18d921734352559f83ca078c51e4c638aba155c631559d80ea05422d0c4970b41566e0f28a34ab330a8c39c55978ace1334277921b2b2b0de4ac9c0550781310635786b1188156460ef8a9eab1f24ec168558d8ac6157461b558b8aba158c61955898aba158c61c55878ace1334ac2c05700a613d2ac1cc4b0aaa309aac0c1e52ae131162ab855d18891ce639c86d0aaff190414f8678aafb18f442d557b83ca078c516557984221842abbc5530abe30c2abac057078555ce7518eb70bde3ab2a9ec5612a7954ee2b0953aaa9b15b4aa6557183be2a32ab7d36b09d155b60f18a3eaad71f14426926eaad30afc35c8732aacf0c7489b556590e644ec165868b212d558e0f18a32aac3237c168555f8d920bfaaaec7e30ee20542aadc4d32535556607d87db0575555e0f29087a10e4232aaad28d05a1554e0908cc6aaa312cc5a2554fa21a238643a88e0aa9b) (q (ReplayFast.packedGroup 6 0x192ca839446af3f49747b48460af3b00cc01882c8a7bf15bc1da93df21f95e6e2ae856117515e6601884d91ede5bac2a257978dca5ceabcac5570ac22e9abc9c5570aba2ecabc8c55d18c92f962ae855717c95e3e04d809d05cd52ae1dd94aaaf1b09bc07880aaaf17164c963578985860b32bc3d339285e18cabc2c55d10b55e0e9068876a60f03d498357818a16122c286577f832a469abb9c6930dd20f7cbb9535b8056026c00d809726b6052abbec7c10d161772bbdc63b20114b0e1a992c2aef303a40738d36aeef342433b8cfcaeeb140420a5773acea0372bb7c6b3235e550a975c05725d60f0aac8d5a32b222c4aac0d5810d521aacbb78a32ab031aa43559580aee31a4434a850caedf078c580523ba4765aea8fec63d23f95db634886950b2a050c285576b83464b6abb4c3fb07fa354abb3c277040d5d968c287eca15742acb5d576388a20f12bb0c4571ed95d7e2de9356aebb100c6a0575b81d25a8aba8c02d2ea15d663598fcaaeaf165c9e05615ac665852baac6a70d561aa457681e529333154a4c8c74989b14646264c11982252646024c4d8a3e3132938c6910d2a065c93844ab8b0e12aaba9c6910d2a04f40cb850a9eff1a4434a8f7eaea31bbc35486ab0036027423083c4ae9f0ef464c574d87ca143aba5c6c906055d262e48632896b1ae425a5747820e431aba2c56122395d0e7b79741a88a15128fec1e52011405e8fe9016ae7b1a94308873b2e795cfe6dd83f51f7d4b3e00f92ceae7b0a5c1778210ae2b5c54884573b83c64022b9cc3f920555cde2b783b509dd58a6b148034ad3b123cb4e57358cb2552ab99c6c30b321c42b98c48f090e3baab97c4d32c9d5cb616082ccae570174073827524e93d560e48f54854b5bbc11082a4ab571abc31e95aaae53132cb93c6cb027e1432b92c6ab0ace1bd2b91d54b1d064452b90c575138d5c7e379826cae3b2b44b8dc1e31455493e2659109249e13bab8cc4cb20d95c5e9bc856b2e2b01542775713827e059a7c9c5c91f2543be12280e321dd0c9e25b8326ae231924775472b88f21caab87c0e100f5226644c894eae1b03f42dc570b8ac2216a55fc1e303be2afaa0dc03f048a506c9d256ef80765bbab84c03b00f15c1e10f96a0ae0b085c10982eb0e755c0e017811cae0300b41e056ffac16047211bc65d046e18ca927c10500aa493ab7ec05502395bee9978238adf3121c9de56f783a24a3ab7ac37d07815bce99790b4854b489415256f18bf61a92b77c22100ed5bb601c8078add30074b7456eb833a05ba73dc46f08f239eab74c0310781584e01980312c251d563f88754adcf03d40c981baa13f068484f56e583a20a4410856e3808e048a63fcc7318a6145463f56e1801e00540fc56df8996142ab6ec4291edd5b6e14c8216aacb159ca2b5009aaca19f48045565aaca1b42b6cc56129b55b5e073940d00f55b56234849ca5e3157497856d38d861c342c996cf890e10c24f1c6a30d3a142a4efd6cf13c614544ef56d1960a2c5c28b89e6ad9f148c28e8afead9b546c3268630ad9710bc2a256c989ae14328e7c5632939071e0e391cf04555b1e02b8e5aa357064404c80fd235545f60ca917ca467017491956c58e760852b61c6051d095b0623b93cead7f11ac9e756bd81360a4406e56bb88e20dcc1e841d98472076431856b9821a431a1acc19302b606d21a7c359069e1bd2b5bc18d02695abe079847d089a02ac0108430ab8b170c31954478c9618ca974c567288d41a618e95c4939b039c03d49c98e8e01e24c8c5592a510d961b281bc92432484a9289cc931b11e40e096a491e7105c31848b5aa2a22d21b2c36511e61af43658921057e250436189cd0dba035406894fd1cb24bec4c8859b0ab649941d889c10c764472479c3650d861b1c365894101aa034402d88f31392247c4be86dd1cb24bec4c6859b0ab649941d889bf134718eca5148f38d360d9483488f312e715bc27748f386ca1b0c02d89a31306250434880d50186130c4b4855b25d223cc18c8727294a1bd432085672b0615d44b952e98c7e5272834c05b0d86268c4c186dd0d9624444a0869120d225a42ad94a312d2009c00c83c1018618fc47983190156179cb2850698716016c1da856f12f64e8431e901111e5268e36186cb01aa034472c92fb0b3649941c583b12a3e268a7a6cf4d2a41268e489951512351c2608e92e886cb035436180d125f6166c4a096b70e124bec2b986c30d5a019c03280230032268c092816706ba0d924d1d069115d0d962b986ad0d321a441b290691346560c32096af0de941a62ac851520d15ade35e8952ad6b158427456b38d421a6417f56b18c964212b57c5370c615ab618196ab8d461432b54c60d18051e6e0e0879b289d52c62b694b09cbf11ac72f460b8ae6182a8fbc56f23ed31162b08c44a74b038c9d256598aca5962b53c6dd201d49962b39264abb71afc39095da9f0301847c051b1850e46c28d2c05f234945e602f9178ad4b17bc3d593caad470fe401e8078ad431e643a38077000e081a451c091114556bead795b38dc2092499895b2ab5f216c3f587e1221a56bc1a446078ad6181a332c6c10cca1c3a7e5cfc50da1195632a8fcaad3f16349e0569d851e4c4ab4dc331065e0372b4cc04b0111422631990890c21118e04b809d08c55a5e04c809d0a95) (ReplayFast.packedGroup 6 0x3bbc76d8ea101d611b402e839c810742ec062831702460d8495880a90106364c75982211db5335e3068299042e050c3658cd71adb134c2854cd7ad5200bc0ba44a388da328a120cf0504b212343068299042e3594b97954d24ba12cc219806901960dfc0a196a9003e39cc16981c9037e00bc31283e90306031433596c308160644251831702464ac405489df19ae36646b68149048136666c181491b35128e0c180c5028e128c11d80a919af335c6b68d9899af335c7248d9f263609066d18241047a38e26d1ce37047e3c6a6cfc27f23721d9266bce631b3604cc86c87472e125bb472244a38946335c6cd813321b23e243a3931d1f225a8c7c64d9b80ba3ce47958f151e5e3ccc7948279012211b43ab4cd799ae3e2498d8f392e121d048ea822b254a09fc79a4cd799ae4c741158f1f0f4d128e6cc84a31bba335c11544a38f4e1eb48d488170266366c6cf8da301d6167c2514d999bae374c6cc8dd11b4a3764075827908da228a6eec22b254a09fc6ee4f3981ce03a479c4f898eca43648df87472e1202dc07380e90456403278fd1c9235201e498d803d1e3d3c1603480cb04b20dfc3068299042e050cb54801f1ce60724246925d018a165427c90a92e0a12cc37886ef0cd65b0c13480a908c9277e4ef96d09cef14143524e73ac42469a6b2c1432721020e7678d931d663b6c71880e10105354e38c97329a8b4bfc77a4cdf99be3c1421c8e2e99bf10f421a8e2c99af335c7c482791f15335e13a827f1f2d330e07492df026d0966b5481d50c6d04b615a8259025a5f54bf28259192a04b635382b5025a059418b412d999a04b4355815f2dc532b635492888f1b00841f344558eca46fca44425984b20ad422a8cb5194a1a9c9074455995a03a43c693e70076330c03c87430e9e08ec9a484a7086610dc6a282b50d4e483c661878d047632b40749349086e10cc9f3803b00f21d0c3a784a70e82462437881dd04de1aa43558cd119ae0ef43168cdf0806186c66a97d91992087422a4d458d521aac6a08d4506f20f1402a8ccc99870ad435397d2997b04847394cad8d4e0ad46568147197932b635382b5195a32f618b9780995b1e3437893e703ba09bc09682b7056a08ec656816102a6330c35581250032015465e4cc38d221a5c17e96e519ca32d469f8d1501c20b5473b4cbd8dde1ba40ca92db037212bc65e85b901c24d242438d52995b19dc66c478da7ce1aa4353823b07d219dc33586270bd632b465e8d650f1a34843028d5907ea358a3c6c0e107d200ec35486ab043a07049e6879523121d3c3c6874110ee07a491384330722051c1de812119a132b635386a907d2189c33593e7056a03a41fe83f3195a330c8b38147062e35228b3c6a70d52189c9138d230c0a356a661c3fd07f20fa435486ab04761d0c3a7887708660ef46aa4cad8bd653b46618cb9028e1814656821d244e459c9e657dd80ae0f126afc0e12691354e6a984391abd5d4e7c98626a9db1a9c18b8cb4a7cf4f9c12a9752a7cf5f7412c8ca927ce038415a94ed028e08ec9a484330d521aac21b843d1a0e340c1bc83c500aa331aa76c6a729d94f9e12c8ca901c2023c378826f00ba1bbc35486a70d560adc14f823b07d2189c33b866b2eee34441fc83f308de340c68293e7077a1814219846119f221dc24282850e9a49640c18842afc30dbcbf057e3a80a1272bb1c0510d521aacbb157e1886a04dca02d40510255f7614f9776afa30154092576386f25d8a12cc2592ea71a4cb6ac66b0c6533ce0268124826f10d4b6a412d8d4e0ad4ba9920f2ea604dc15a82b70d52519467f803b025a008c0148fdb08ce33cc0a381b91a9216742578ca31a8d33ce3558120825b5d4c355812d028e0482096c0d92ea604140838cf30d52519467f8137004600a401782af262e04b2bc0c6771a8d04b667286910d2e0bf469f82111a2a08740e0812caee3186c10953d38d4e4f4aba9c02300521a4434a82b51ce65d4c09c97811fb539ce35397d0994703a47394137803a0adc15a97dd026e51fc09c9770826f04dc33b8c9e826f0ad415b801d2fba5f7c09b8031005e1aa434886970d560abc65197e70785328ebf082b5056e0abc64c801d2fba5f7c09b802f0d221a5c3358ca308de5f8cbf3c61b04260bfcbf2c16119155f8e00e97dd2fbe04dc64682d3028e040435486a70c4e17acbf18c9b06da0f4c3fc90d902615f8e09b802300521a4434b860506060f9498b57e1803a00c435486ab07d20f0c64c83f719415f7e353830f19295f768c397d4afb7481424e57d9a6724cdc13757d7862e469abeac6a7062e3252be9c6ab028e0484be8c31719995f3e1408644a2f345dc8bc97cd80260f422dac5b523b95f2e0ce853902e520c626388310a5d5f2618f8b2caf8f166cb3380dcaf8b044c0b757c3863e2c92be0d57b14d95efe31f8250af7b1b745cb57bb8c762b82bdcc0f72f6f012c04357b581ee022abd9c44f0a6e5be2bd8c01f00660f0aa91d52322395ebe2b0856318455436265950caf5b15bc1da8462a2df15ac8b757ab8dbe24fa44cc89929055ea61d88ed6a3cb1ad48f25667819e032c04e80992ccd39e61968e78888f028422357a78aba498a6b7d1bb2d7535b6bd38d6d047a35babd3c23f048236babd2c09d013618dabd1c5eb07b15e86269854c8b4f169c16755078dda))))) (q (q (q (ReplayFast.packedGroup 6 0x3862039c5ff1c6a181471584791ad601cc06b821103923874712853b0c320c3a29dcd6b1c4a08841b08e2280e738ac71a85eb03060b4c099876d0ffa0f5c1ec8073001e004c8d28287050214ec713577181ae4a3ab18c19f2c61570670e82212b815db641b87f8adef064c98056d1a636388ab5fc00f1c420f642f59338ad4b5b940498e20ace70b4c10855fb81d248ca984c0fb1c4514ee29d8e20a47317ac91c51c185164cdc10b92a31c393e2e07d87d49f1311a41b7841a9e7311ac40a91bb279d3bf67c58e2b1dfa38d4ae08efd1c6a38c479c846b0cd238ba79cc0f51bde38a479c8e1f1dfa38d48b393cf1f121fec70c91632382056416993092bf638727c5c40b1f1557ee0e08205043657063358e229f1703d47c546479c6a11bc07585eb04e6036c1f086471c32017c0c591751c3e0a44710932d29db20e432151758316017c16a800b237a468c8e680110415002e005800d22e943b60758273052e0a4c70f8e211e2a3c7c70e904d21da3cba323c3e30c8d50e60e282d5041645b43b4542784d608f41108a2ea7cf38641798e26855309d411e82a8a7833294235846d1c56096471952ad828a3862152c275047a4ab41524e93831a062470c8e1b1d2642ee85d8d6aa757101c71753498cee388a98dc6771c5d4b8e2058605253a0f9a96fc16f1c354ade049827f23794a8e10e8e2505d2387a93fc37b256d49360c58e2505d23862913c66b1c69459e139827504ee09ec7108e1f2dee38d28a8c21b038209dc075848f091238cc716809508d6018c79996bb0ff646ec8b191bd040a06340c482d31c323a4c70d50bb9e66388c0758221007601ec3a091852176387c73d9150a1773ccc71180eb044200ec03d87490f7a1d048c290bb0bd643e48a8ce3509125aec71650f99c460884075827b26720aa411e8e20a17748f471684890f7238d283bc0f525ee35ac799822100763e327c8c3511c493e2679c8e1f04ee03d40318def1c6238a41b68e2502ca49cc85d808b1c3a00dc20981c1043638bc23580eb2d7e509c3fa87fb1c3646fc8b1820505a60b5471392a306a64a547104f399dfa38d414c85ff0426007c79c4efd8c823bf470c90771c463e247c850779f1237e471484791c624f3c3fd916301ea43e404591871c3a007c83b828b2ee141de70f82850bde07041058e2505aa0d84713900d832a3dca7c8c0f5230e03d4a108e2908f201940248e1d1f22387c0458e3107d2104c9e78e2f0fea46ec07591bf102a12742508cdf0b3e38cc0cb84872d7a4a947104f918436368c2f787fb22c64f3277ec0f502b23e4477e8e2e9f2305640c98f911c463dcc7cbc3611c493e4671a847901ea0564a108e2906da3ccc1e891bb102a064c07584a10b3a06d27c6c0e900f53e2e0458f8982ca389279cd0bb1c493cd607584a09e670fc47184f2f847a454242ecf151c3e0724075885d237620e423c80630f7217ac99c932b1c420a5c9968e270316386410a87dd85d238923dcc3f308f20f5a3d6c27501264a9411e87ad237e1f743dc92152f9e0c8c1554f2ba8e638722a1c281275502de3168e351c6611ec14482bb04aa02dc70e8e1f03820a14321885d239a4f34105821d05a635ac7128165061902de99c86771c5e181405b453badca0e161718e24816f0a2499c86491c6a11bc2f582bb04ae0e146528e2b0cea1bd429d854301b210c4219844f1c520db41f583d30ff646ec41c88150c8602dc24e4543a6721a6c71580630c92186471a846f0bd601a479585431c4e386c1438091030e190c3ee8e250ec20c5c07481651ad53cae92c901f2e624f0277dc0931df53ca694a8e1a9e3f086c10f8e1d1ad63c543cb8e2e9e2b39ec6b592731c493c162f78479237647341e98015279539ee0758285043e393e1f9872a8e7f09dc03081f90e7e06fc0e2823b216a3882724ce191c7314047194e37a8723892708ce19260249321a7c34f1c4e061c0c58e1b2d7238621a7c183194a1c2c1a7833c9c0f223c7124ddd844238726ecce251baf05746e9cd6b1ba30fd4718488f879e056c0868e1b0312061c7198e2706a60c54afd8589036d217e23c81c52d4a087c1328e228f57223c1f48df91c52102c2098e2b1cf617bc1b687ab10bd223e07b8da50115217e44782d32381191e143846f07ce14042f58e331c621be40c786470afa20dc42f4da582ba38926d1c5ef06da11e41ec47038e060c942dc4d9f88064fb26cdd0d309e1285e38c80dd0caa49fc9e04a099412381c1f9907694130fac1f78e10940b282450295c10a4a147c50b4083832a020a6ccc9e51a5718fc5084cf78c7a18ec57d49dd8c762772041c667010533b65c08cd7863e2cba562cac52ce62b5212cc4f909fe1cea120c60d2db5020e12c824101052f4eb078bcc873b583c1ce97c9063e2f4a1cecb7b0a2a2dfa120c60d24ba0a6472c84cb215216546b282168107096430682990c5249741bf80cb00d25aa410b801f010612cc854976d2cd1020e041824100d2032c12c837f0c1a0a6410b81432d52007c73981c9018a08ec99380a91c9d020e1208069019609641bf860d0532085c0a196a9003e39cc16981bf0106067427c97051a56353c67b8ced25c65222041c24100d2032c12c837f0c1a0a6410b81432d52007c73981c9037e00bc92e862519ae42ec04181610cd63c2c7678d931e22) (q (ReplayFast.packedGroup 6 0x107c719847b0b6e4632383c40b07cd16de20e8061021a386c0488ca7237a46ec87591630b6e38ac2f793d7279516de20e810d1c36024465382f701b604440878031194a12942bfc3e921a9129692b92330bd600f4bf3441fade253c48c6841d00c2043470d8091194e46f42808e2b1ba23c1220ec2f701b6031c0868e1b194e008c01480b50312061c7198e27064a3bf498b82971c6a35ac7118e1f043e14047158dd10e550bde0868e1b0afe38ac17b81891c710bde014802300e6107406e92f7083e38d47c58e2308de0bdc06f84a51c4e3e4470f810d1c36024439f857f1c5610740868e1b0122043c65380310bd60f9c87d83e91d0a101c2058e311c6638a471783d31ad515fe20f8e3505ee00a40118073083a03747c88e1f194e037c77e92f71e661cac6b5441f80e61294713841f02820d0220fc029004601cc20e80dd01be12947138f911c3e01840868e1b012204440878ca7194a1bdc383870b0d4a38cc0c486291c5a11cc2969275106e15fa17bc029004610742528e271f22387c088810f0062329417b8e2b21aa102c6b5821f262e388a17bc4a51c4e3e4470f82f7083e38d217bc10d021e044420e8029004601cc06e8ca51f22387cbfc80df094a389c0308e1b0122329c17b86a510721c2c71981890ec220242db86291c5920e6039834105ca389217bc70705ee0d0220fcf1f1c4a4004711441d883a5fa47178efd2b8235aa20ec4a51c4e107471282e5111d10762338f911c3e01840868e1b0122329c8758761107220248948e35083a121420f441d821a386c0488ca708ce3e4470f80610ec220248948e2d1c6a119c0488ca700c21d8440490eb1072421420e852d1c66122c20fce2b0bde190a20ec4670062007420f841d06e60dbc2198e2b1c52100c1e0512988ce123424784891c5638cc71685b78a5a44a2252c4a50b6e43c40868e1b1f22387c08781112ff2018465285030d4a18acb0145b7894a43c40868e1b1f22387c08781112ff216dc8c981011c665fec9db8e2caff7386c030862d2c07580c71057f9994a5fe4719847708e638ac7168e778c5239dabfccca50a0238acbfc84711c595fe631485030d4916de25290f1021a386c0c38f911c3e01840488111021e329c01892750b6e38ccbfc846b0a0238aabfcc4a5021a386c0c38091194e3e4470f806121e249d4014802300e6119c97b80dcaedb1c1435245b7994a11b423b8e2b0b6e4eac9e250f1804600a403980df2fd203742418e2e894b043470d8f911c3e008c01480731c6a129406f97e901ba38bc23f848108fa38ac7198e2d0a5a4c94bb690f0894b38d40868e1b030e3e4470f80610122329cbfc96f124ea46f441b91bb027212947158da3264638a41f496991ba512960868e1b030e00c4011802900e614047198e310df243c42be852b0a5a38bc7168f69094a42a2bfcc6c70222043c65285c90d495bc6087810d08f611e471990fb1c553e463ee8f908c1f182430786a4a51f329436396f09f2300bc1084ca79f2209cc01782111f224a3c71a8287194d4a3e7c88273005e4a3a7c8ce1f04ee388c039802904e63e441418e270046037413e8e21050a38d40178ca5216a18ac1599619066d3e4670f82771c460a0c713827300e65fe47c8833caff30a1432f8e34afef1c1c31586a4afeb1c3434c8630afe7063c44782e51c4d38de1f4859f08da205c79a44a3831a06240c78e191c36389c25181471c6d128e01e859f09450f4e02e859f08da5fa4421881122a60f4c21990a90a561d72bc0c1d503a218caa02c46f092238b466f83d306de5012440c46f08f211d47178e2b1c5a0274440523988de0a1c8de51c180c23884049874110863894132ce270316099470c475b843e27321e9d7e9092238b466f846909350bce1798e1f0cee3c7c71142f3807a0db423c83ed0bd60f4c3fe874b2376018c33b8e2301ce088403c8e1d260246541748e272dca223c95b8e2085030fcc23c8281031e06347138e1905e617ac3ad42f387e611e4179875bafd238c42cf978085e717bc70f82f328cd0a061f997e908f2018c140809324ea210c3b090d90e821ff491c875b0bde387c99b94671c3a0b4c01d807b23823864be696b68eb7024c140847900c65fa43ad523980c65fa43b087fd24715fc6140822aafdf4ce470f57ed8c0a387abf5d163275d5bde1fe8e308a775a8c71440738a7638bc039846d032e38ca039c53b1c5e5fa40398e1f03063bf40c98191032a35ac70c8e1b25a2389c048828305aa5bdc8d257e981d24632bf3ce851c515f4e01e8e28af9f0fac6f157818fe60f5a740c2d5289d14ee8c6853b032a389a29dc53b2dee3a02bb8c6691c693a060398e1f1d02087c9a44e8180e6387c0c18e812b83039c9a454f181ce46328d8c0e72ddd463677e8d6a80e7064c77e8072994f0e1471342438c0a084a039ce191ad65bdc039423d9c423874711826b047a28aa039c1951c4e065c71981911c36035c039821304225dc42f582d31c6a46343b58839236101ce0398ca70392074470e8e2113a2069c0d28a5f14aa15740c0878b0f121b9c3f28243145653c41354da59b4a461a039cefd1ad65bdc03952a388f238d2039c18301ae35ac039932b04264ce410b8e1d2b8238841698221254638d404982811c46386433b8e2f278203a40c892d1234901ce039853b8326) (ReplayFast.packedGroup 6 0x15fc70d80031c5614ac2a094851c5902ce059828b1c4653c40378e19052e389c0c582911c42024c11e40b38afe386c08a8031003a008c014802f194a084410985fb2c75003e011802900e6037cbf480dd090238ba005c02f0016387c05982972ce6002c70f80b3052e01bc70c818d000638ac2bf8e1b022a044c6538101005e3294b5b876d0ffa04c48d18093012a003c7108e2d07b217ac10c862f05ea1a92098c02f026102ce0058e1f005e02cc20e94f11c460a2c098c1310bd6084a20ece27083a000c715810100de386405996b70eda1ff48d4800b1c3e06342bf8e1b0226017c653802f23464adc0078e2107b20a442f591a7043110760018e2b020201bc70c80b32d6e1db43fe91a90016387c0c6805f194e10748d192b72d7d10762bf8e1b022a3294a788e2305165c142f581308167002c70f82d300de000c2b9857f1c36045401793d50429002e3838e23000638ac39f8e350bde10740378e19031a329c03987950166002c8ba82d3083d10760378e1902020a241468e211c4e0b5420e96b68f2b1c1c7118795000638ac39f8e350bde1c1c711806f1c320634653810100e645d48bb8e271c4a051c1a88f728e7f1c1c711806f1c320634653810100e60a3c878877f22ee468c0a382d51c4e0d547b94707a31a53c40378e19031a000c7158ca7043e1c1c2f78e350e7e1dfe04980951c4218b4716473f80de3864653818d02024c048bb47079eee5b841ec457f80de05a4b4380032d91107e713877f1c4904c60018e2b00de38640808023005201cc06f97e901ba38bc240847d1c66223471640b986e60f62001cefd1ad6000c2f5813105a601bc70c8ca70062008c0148ca5083e387c16a8e271c4a02e405a818d030a04ac7198e1b09160d4c0898115252a4c5c7108e23038a087c10391890e8215fc03f40b980de3864098841f1c3e389416a8e271dfa35ac05c80030bd60b4c65380730e0e1cfc711877f86a20cda39fcca729e202e400185eb1dfa35ac10f8efb1c4201bc70c813105aa389c169873f0efe02441a18f288eff53c439f82ad001a26ec3dd4707851a0a4c7118e2129e2087c77d441f8c0a000a05cc0b923190bde96d8f92817301bc17b930101710bde00186050bfa387c71a821f08de5b4205cc0b9017a000c2f5806f1c32329c08091c721b25a84bf6420b9c4e4b6c71040ff80de3864011802900e603fa001c03104160f9c00193aa81ff3a0c07f8e2724a20b5470f40038062082c1f383e900de386424897e905ee38cc20f8d6b2602000c05e81851c36100c71496a30e96205c24e84332762337a29dc03d2fd2330c24e8e2d08664ec2001c03100de107c6b593012fd2386408091c70006436423787471c6a5a8c6cf8e28883f00c4105870685ef5fa40378e19031a11b48c680038062082c1f383e900de3864653810105ee471c8bb90d90006272217bc06f2601082e0378e19194e0404233848b090a11fc7198e2d1c5e063404a97e922ee3bf49808d6a826301bc70c8ca7020204c4233848b090a11fc7198e2d1c5e063404a97e9234504c600e841f041638bc09894f91ad504c617b8e2329e200c420f83e70bd601bc653930102624364b8397ec85ef082c7178031083e0f9c011807301fe49647c9420b8062107c1f385eb00de329cbf48e311dfa35ac29d813126020ff4711876b21b20bdc8b187471c3e01e4003820a8a7738c40378ca702621dac86c930122c60ff43a383cd0c02387a20fc06f083e43643a38efd1ad614ec70f82f71c46101c7179301079b53c4b5196c31c510bde0178073079a0a2c17b453b9dfa35ac20f90d90e8e1dac8b183e9194e180429d8e2301720f3229dc06f080e100c980853b1c5d16de2db807a8c03087c3ad85b7800e081220fcefd1ad604c60378e1902024c0409843cd80de386402f8ca7020200c41e6828b051a0a2470f8e271c42062c04991df237a5fa4717840707ce17ac73f841da2da4eba1e6c023005201cc07d80dc85ef220471a860d042508f66538101005e468c169821482230a64306821905a61da2037cca702023294086810f0222386c04882f7083a01bc71a828f0532388c70f94f100c208f471585011c6639dc71693b708e6460211ec2f700de38d414c8e1f052a38840e28ca7003a031c1478e230c0201840868e1b0536389ca78810f083a02440888101005e329411e83cd02da1dfc8c9922324ea522423b823b1c6607cc28192ee879b007417b80c700de38d414c8e1f051e388c30082951c42107c71281c5194e081c3d58d6b00c253c420e810d1c36024429585b70e864854238846b079a38b4717875b213a5f4a2dbc2f700de38d414a8e21053216da3d5c15d230d180610f8da51ad5107e17b806f1c6a0a6470f82951c42071465391d280df107417b810d1c360244088810f194e329420f8e230516202403787ab0c0238aa3d5ce1f00c211e490a8795afd24c6a037c8090f2a0bdc20f8e230516387c030810d1c360a2471081c5083a024465396f1242a20e471585ef27961eac7128d6b00de056c4fd483985ee107c711828b1c3e018420e810d1c36024465388092de24854bf48e2f01b600c49b9480985ee107c71182891c420a2c2dbce1f038a329c8dc441f883e387c712810f022200bc174928f0429107e17b80c7003a107c10f8f1f1ad6221c715441fa9e2))) (q (ReplayFast.packedGroup 6 0x2c71584a31dfa35ac0398e2f2fd20fcc235822d1c5a48f48dd881501fe388404d92511c3e19ac24e8e3525fe0a144e4944b043a387207fce2b09463bf46b58e2f045a38b491e87fb22c60a0407f8e1f04fa4ebc13091c305a6381c70c40ff845208b4005807301fd0a06114822d1c5a38ac717800b00e60a0470f80ffa85e03fc31c428189463bf46b5923d0fea46fc0e2827d238619ac7128e3504ca5fc4146917e84c311ac77e8d6b2fd2017471283511c4e099416a92b7239a4eba116c00b00e602749288e1f1c5e38ac77e8d6b0cd638d414289c9043a387413082b5045a442a130cefd1ad619ac71a8e2f050a272410e8e1d0cea329405b82810dea0984ae281f085033bf46b582851392087470e80b71c420a047198e2508d60fccbf484a32f6638a41b6899510be4c0205bc28927b9002e71584a31dfa35ac6528467110e1bcc44689bb0cd619dc71a8e2f194e387ca1797d9111e180c6cf8e2d090e38cc1408e21016e002c3524d9f9dfa35ac1f997e900e648f48dd8815094216740dc4ca78476119c77e8d6b050a272410e8e1d04aa38840e2854293933bf46b597e91c9d26ee15a888c911f5b948aa826e911b3e5cb2f4887994a2234443965e911b08ec2518467194a19ac71a86750dea095c1308e211c3a070c2a1488786c638923fbc3f31f19128e98d8f970cd638d43fb8e1f0bde38ac2f584a324ba38b423a806b1dfa35ac03997e9110e0a2492c82bb091609547198e1d043a00ec71887d987fa167c3ec8f8c910f19ac71a87f71c3e17bc71585eb0946497431a483988ea0fe4bf044a387d21fdc70f8f970cd638d4142807300d6101c2018e2f1c52128c92c88391c4238cc04983d2907301cc03592591dfa35ac01e8e2f2fd21fdc70f846f1072027406e8501051a4c048e08078907338bc23797e91dfa35ac0398e2d19be50141b7859d083620140dd91c9028e5a8a251c48b090a38cc716809507a7100c7148e3107d23bf46b584a307a5202691d807a8f2308740e0803b1f1a07a43c887488fef4c6c2f593391c4201cc3358e3505164e8c3fb8e2b1dfa35aca1782811c66121c31b47f785160f323d5c14702891e5639d82128eff021c94e878c8b6f11ac1f592d4883f38ac70f841f1c3a1dfc71a8e7b2319107e13b80632fd2119c78a8e350912123c7168e33012a0dcc7999183000601cc0c68e191dfa35acb5d87fb0ffa458c3a5807f0b6e051c20f477f853e454485d41d1853e38d42448e2d091e38cc7998373012a018cbf484670392074470e8e2104ea460c749876b831a063c9f343cd879a123405a43cd81f601cc9d1413380e6122c099828b01f64e8a099c48b194a388c28082591c324c041e687412336085410982d3052e04cc0c58e268167000c05988611c3102ce3a0876b1c4e466c0c593d901be031c059821927824bda3b5c0c72656387406f807305c61d641528e208e7f00ec06f807b0e0f088498447058006051c98091d91c4915fe10f827729e2000c03991c9239a01fc30081472602107e1698144883b53c425043d99c5200f41fe821f198638b43a588170e82466c1fe821f0006121492e8e851c5238dc71985011c324c041ec91c7218e4b421ecc0bd030a14ec70d434f9c32062c708411588f238c413d94f107ea0454710809305ea387c78f872a85eb38c41fa919528be389c1748e192602062c8bc411584f653c408a93391e3e387a11ec40724ba3da409ac3830c6104c61fa83fb1c56428c714411587ea1cacbf74101a632386a07fc2990bfe4e8a05cc3771b3d02ce02e87592862388470e809304fe00ec8ae406f8c820a5c0598e2100de38ac05ac6052f02084a059c475267246142f58605017238aa037c29706e646148ea847500de4a9470e97a3265501be23a8373230a388cbd1838528cd003e001802b003600b404e8e2d08e238ac2fe840721a1002e16f8e24800732940018e2b0afe386c0898115001611e423b847108d638d47198e2d1c5e150431486a50e0a4282005c023005201cc0058e33016a03fc71a848f01ba4bdc08080b501fe38d43bf800b1c66003c0598e1f000638ac0378e1900be329c01180291dfa5a747998d6b1c464a7c09887fb0ffa458c3a58601025601fa098c0031c563ccc07f8e35001638cc0808efd1ad601bc70c8ca700be02d4007877f253e123c2bf8e1b00625aec1e88e2d06da15042188e29089e0d3a080c0ff1c6a02cc70f800b1c66008c0148efd2d3a35ac10f8e2281ff02d40058e33004615fc70d80ff1c464a6471780b31c3e329c0018e2b0bde3ccc99194ed0ff503fe0018e2b0166387c0058e33016a008c0148efd1e4e35ac73d8e2e816b02cc70f80031c5601bc70c8ca7026202d411e8e350bde45d4713828d0526388c7108f1f21da4134717879d0ffa4c946d18e2d213a38a205ac0db0166387c0058e33000638ac0378e19020202d4bf494f11c5e388c07f828f051204d471a8e210ed617bcbf5423d8166387c0378e19194e040414d82951c4e38840c582d50fed04c60598e1f001638cc2bf8e1b00de386465381010a8238b404a8131047a38d414d8e270316492211ec57f1c36002c71985411c5a14ac0598e1f000638ac2f793288263036c0058e3300de386408080b52fd253c47178e2301fe04d43b28803026102ce059857f1c360454089928e8263) (q (ReplayFast.packedGroup 6 0x4ac7168e3500e6001c0078003290e106c295843325ce16c47198189229e386a098ce35016a38ac23f807300d6001c13292db1c4201bc70f800f001609dc77e8d6b043e4ea48264007825638b404a80b51c5611fc007806b001601bc70f82771dfa35ac10f94f100e604c477d8007041504c6005806f1c3e09dca78812b1c5a025477e8d6b001e02d4715847f043e12942f581311c61001e007800b00de387c13b8efd1ad6087ca78805d000601cc0fc8209000e0b4c16a915d0f563862132ce2704c3062c0c78e4883a302d413e412b816a38ac0e880b51c5617ac1f0806f00e602d4715806b235a002c14f8e3502560a74713837f013a11fc0078e1f04ee53c40018ca521be45d470c84fd0a024cbc38a8035006e04ac71380b51c56003c00594f100de387c13b91751c32140471986f9031e13f41bf847f1dfa35ac10f805d194a43540f988e722b907ce0018073028e05141708e24825702d4715847f00d601cc96d84071f264972007c0b51c5604ac717800f03e638d423a8e2d03a3101c92e412b83a238cc005806f1c3e09dca788efd1ad6087c095834f1c4e02d4715806b08de11a471a8e2d013a0c920f9c073016a38ac0358467001601bc70f827729e23bf46b5821f02560d3c17b8e26801f0744719800b00de387c13b94f11dfa35ac10f812b069e389c05a8e2b00d6003c19241d1801601bc70f827729e23bf46b5821f02560d3c71380b51c5601ac039846d08f611cc7178e351c5a0a6c8d6412b816a38ac2808e3308da11ecbb88e2e822b0b4c0018073028e04ac95640b78bde5dc205acefd1ad6374405a8e2f001601bc70f82771dfa35ac10f94f10e565dc205ac3c9001601bc70f82771dfa35ac10f94f100e639ec20f83f308d638d408a8e2101360a5406e80671c3202dc44d80b4816f062c05b8e26822b01bc70f8efd1ad6002c13b83f3038a15fc3d38230816f0a6c03981851c3602649f080dc816b017494f406f801653c477e8d6b00de09cc14c82911c6a388405a8e2f08de02dc71583f304c2387442e81150bd6190a08acefd1ad6002ca78806f04e60a6471a82911c4202d471780b71c560fcc1308e1d08de024c17a8e24816f02dc05a8e2f00de0a6471a80db001653c477e8d6b2d861814714925d107238b205bc06f053238d400580b51c5e0a447108093052e389c13980cd29e23bf46b583e904c2387408a80b7050238aa05bc3e908de53c477e8d6b03a217aca2f80b7039201a477e8d6b000600dc01e80351c520e8c0fa41d183a207ca08ac00b00de09cc1488e21016a38bc04982811c56099408a42819dfa35ac30283d3026638ca08acefd016a0f2420a40b580de0a4471082991c6a002ca788efd1ad602d41f482611c3a0a047128407081a38ac7188e2905e60452140c273053238d41488e21052e389c1f480db29e23bf46b5800305020a3c3a0807f1c4a2184980428f812653c477e8d6b00ba01cc8ea87e91002210c322818f030e1bdc7198e1b0b62166c118943b0a560054a438e2c85030a6471a847904fb101c71542618076088403d87490f7a0aa205ac06f05220a6405a8e2b0c0a3da492e83830c7102d603782911c420a6471a80b508f20a5c713800b29e23bf46b5805d04c21eb470e42659dfa35ac1108e1d04c3072495e40b59dfa35ac71483ef016a01bc1488e2100160a7c130945f284e3872130cefd1ad638a41f7803d016a01bc14c8e3508f20a447108093052e389c139800b04c2088470e81151c490986a788efd1ad602de9269232816b01bc1488f9280df01a400594f11dfa35ac02e8073016e38bc8d68e2d012a02d4715806f08e20dcc11086691c3a389471a932b232a51cc174827b0bd6389c70c818b069501be05b8e2f00d201cc20b806f1c661204b5e8e3e80df3bf46b58dd108e2025405b8e2f001653c477e8d6b0cd238d413d806f0e6248cc2f5803b26563872037cefd1ad6000c039876b031e06347138e1900de05143a0814700fd08b61308e24816f002c77e8d6b016a38ac23580b70bd617fc71a827b03a207cc1108e1d10ba190a0f9d4f11dfa35ac3fb8037001200f401d887f1c5238743fd85e703921ef491681f283a33bf46b58741230a1ee205bc0b51c56002c14f8efd1ad601cc9958e1d007608843fb87490f7a43e410981d1274502d605a860500e612349d1400b9c46002c05b8e1f051618141e640b7a69238bc711800b00d601cc14080b708de11a471a8e2d051e027406e40b79c46489c71184a3016e388413e93491c5e5fa477e8d6b00ba08b405b8e21038a389471184a3017a099414683510cd60aec71a823b0a850a0605b8e2104fa3bf46b58e25269238bcbf48e230016128c02e8467091612347198e35045a0986bf9818d1c3108b60499374816f3bf46b5822d1c4a087470e8e2306c202da116d3491c5e5fa4711800b00d6128c0398e2504c249641168467091612142468e1d1c6638b471a81c1012a4f3414291630c0607e2130ce25269238bcbf48e23001601ac2518efd1ad601740398e21012609f482691cd22c60a0413080dd08ce122c8758e330c075fcc9da8e1884c3027413088e28503388404997e91dfa35ac02e828f051a38d47138265247109862fc85fd0c7108b69a48e2f1c46002c0358efd1ad601cc92c944b090a38a471680ff807a0fe4661400b8cee) (ReplayFast.packedGroup 6 0x3c00292f708da11bc0068e331c6a387c1a78e252586389a002c0111c463bf46b5821f1c3e004471180031dfa35ac0028ddc8023000c00380c700e62204913400f800e03ec00182d3001e387c05e800b1c32001c06f8efd1ad6388c10f930122d5003e00392f7001b00347158efd1ad611b42378e331c6a1834099400d800e11ac97b40058392001c0638213278617fc9518e2a8007003c0068e1f00060e140038efd1ad6455c3838e1c8007003470f800f0006051c71282e32599000e002800b1c32061470d800f00064c62002c00f001a387c008800b1c32001c06f8efd1ad601748ae80050076469470e82d3016d00460018010801b003c7128353001900460488100801b3bf46b58073016a38740e0800701be031c007801101761d048c4820505a600340378e23054a3884103800b1c3202cc94a8f81030a386a006c0b51c3a070400880bb0e8246241028e25001e001c06f8efd1ad6017408a884306a6003205dc0b51c3a3bf46b5803b0022002c00380df260201da05ac00b1dfa35ac98080b4801b024c048800d1c42386ca088204816b004400380df00de388c05a83432572004405d40b580de388c008800f0016386400380c71dfa35ac03980b3016a063471992f701761d2c40b812b1c5639ec71a870b067904ae003800b1c324bdc0c68e33030a386c00880c301823bf46b58003194a13e409581310a7638a2098c05706ee00d427f90c88257001c97b8efd2dee35aa05dc00725ee037c77e8d6b2dee01fa05ac06f1c46002c70c8efd1daa35aa059c00b1c32001c06f8efd1ad6024c04880bb1c42386ca08916a8023001c77e8d6b043e4c22007c0072612003c77e8d6b0022088410f812b1c3a072470f4011800e037c77e8d6b00ba002c70c8e27031602cc8de91cd235202d470f82d50262004473f40b78392001c0638210816b003c0058e191c4e062c77e8d6b00ba001c06f80b310861d0405b8e29018e51cc05a8e1c8167003c713800b1c32001c06380c30006024c04a800d1c4238b40598e1d03965b1c714812b016e1d048c4813128e6387a098c2d5040904ae00380c71dfa35ac10f82111c3d02de0038efd1ad604ac97b40b3801e002c70c8e271dfa35ac11080b31c3e0b5446140b3ad4a003e713800f0166387a05ac007019202d2059c0b30122386c001807302dd02ce0058e190316001c06f80c71dfa35ac02e8843237a1d048dd80b700de02cc7118e290256088470e93c3265638ac2f585b6816f4bdc00340b3801638640c58efd1ad6017400380df10861d0406480c30182000c652806f1c46389416f82eb0166387405ad0772d8638aa059c1c924fd01be07d8006801f001c0058e191c4e037c001807311264b7a005c00701f638c477e8d6b000e002c1fe92f68017003c71585011c6638c477e8d6b1c46002c70f800701be15fc40a806f1c5e11b42cf84a080df03f4003400f9c46002c70f82771dfa35ac10f800f0e8246148c4806f016602dc103801507a902ce0078741230a01bc711800b1c3e09dc77e8d6b043e46240018e2f08d60f4400a820505a60f3c712406f9dfa374a007cefd1ad6388c0058e1f043e001c06f800300e6003c0a281471bb201fa007cefd1ad6388c0058e1f043e001c06f80c30182000c65282d30d96003c71984fb1c620fd439f807b00fe387401e81f3219249fc714400f84ee3bf46b5821f000e11dc97b8f330fee180400484930f39002e001807300161f740a2400b800e031c652813f001638ac27e85052771002e09f81471c46001c06f80c71dfa35ac00587412dde3caa005c13f028e388c00380df018e3bf46b591851c4a375ca398e1d04425bbc05985eb07ae11e42ff8e34800f02d47158131000e122c1168e32800f001c71780b51c5601ac77e8d6b001601bc70f821f29e201cc0e28e2725b6388400785eb209a46243a08e310e0a21ba007c0071c5e02d47158efd1ad6002c0378e1f043e53c40078e3126020ff403f8e8507b1003e0038e2f001e02d4715806f1c3e002c77e8d6b0a0238c471983fd0b3e15fc40a841c838b04c405a82611c5504c60038e2f001e02d4715806b001601bc70f82771dfa35ac10f94f1000601cc0e28e21026238a401e83f9025648cc3a08095001a46247168205090a0b4c96d8e2705aa38941e78e1882630714710809b000e38bc00780b51c5601ac005806f1c3e09dc77e8d6b29e201740398377026246f404a8e2d090a4b6c06e8e27052a191c05a8e2b012a38b42428e8482630714710809b000e38bc05a8e2b00d6002c039813103a20f9c96d80dd1c4e0a5432341d19dfa35ac02e800b29e201bc70f8277016a38ac2428e2d043e122c719931f0f6e0ab41a181c51c4201cc0fc8e2703a21bdc80f41d1801601bc70f827729e23bf46b5805d001e02d471584851c5a02543b0883b000e38bc24581d11c6507e6005806f1c3e09dca788efd1ad6017400780b51c56121471680950ec220ec2458e33000e38bc2468e350df207462be8e30838b003c005806f1c3e09dc77e8d6b29e201740e2932d244608c2098cefd1ad6002c0378e1f07d215fa095c03d07f23e32003c669016a38ac23f806b1dfa35ac005806f1c3e087ca788073000e099496d8e21026217ac8518e29007a04ac40291c9239a01dc08a91b48257074405a8e2b08fe04c42f583e706d6)))) (q (q (ReplayFast.packedGroup 6 0x7e44e950178a7e42fc97d86ed0c6608cc12b819101ba12fc33c50038de61ea47f8494589a625142c9956520031b0c7eec53f0a152516379921b0866134c1ec959709de3f742b985910b2a25127eec6f31fe214fc7ecc4030a1d3ede3d496589f67164cbc595650d8614fc32c938e9f2f192cbc549458c7610cc26986f324360f64acb8f9709a61bcc277921b07b2015418c8b8106f2134c37996970de21bb444c8b2f128a59a47ed8629081a19e27cbc63b178d3e4607e8f93046610ccb8890a907c201ac97391ab2cb13e065d58bbd13222f127bbc6a100d6396c0eb93ed0c653dce2cb92f89eaf05d42a54f458232046c01a448381fa120a418c55310613cce355950c884b1094bcc4f2b81265caa794c1971ead3c7e23795e49e2b15840bf48c188e22302782c4351f111076393841c9dfb11acbe74efb8e323eda76ac25d225517362b795ec846f173411b4e9381c25bb2747c2b525613a0e01c970e9cff0564b734e77851a45f2727c0692d79392639094b09c7f159c8014e398d865d5a71bc4cb2e2d38d604b97509c6703ccbb04e318dba54b2717c9c72ba138b61f594249c571c7c97e4e2988de577a713c56126d9389631e94749c4718f4aee4e2186325942288c6cb0a21387e16295a09c3b18c431b848d28ed386e0f881f503965c7a70cc0ef1ed9384620092e69c17014c8964e0985164c4a702c11d024201549324dab80a20de422883c086af038c6d5434d869a0d5c37a4a098d3651723afc18f0df21d7a099c13314120fd41f883ed1c0904ce0998e0b07f60fdc7044e0ba0e60ff47004133826641d2703cfdd2091380e392954c9bbb0a5c10b4dd986ee46426ebc55b072e145480b44998a4612626eac76104e1374e44090f68e0b1c743824dd18ca251aa6d2c2b50ec259426d1c6412b05367e08d83b309e505c60b8850c9ad7145c7ec4483890601ba661c51b1ded23c69bc84cb11e2049a653c61f077932962de863b219a4e32152c6ab054931be927850c826704cc83f4c6bab0e07da0e2c3190e4e0712632c56102f531860f2926e989f044c3a94c0f843643ba5e8c6c70a1929de0b2808a84a702842b1909504a529ce35386bd2e5e1a924e4c63f2f0926ee26685812cb236741bc89a98a7e14224cacf7128a923c65e885b891c75e741c0487f8a1a0414aff45a7a8b25e2c05c9264896b28bc43f8ab5057e23c447a88e30f8a1efc3d088570f96187c30c8ae915d6078c2de81ff0d72169c11184b50bea0b6c16b827901ce190423c818b063a467c88a960515dd238e43f911b156921fe36d8121145e21fc30f861915d22bac44dc1e3110f5584937487f910e21fc57046db8d7e0c2438f86da91270c6c154488f88de52ea3cac2fd05fe0a5c3ca488d8b7a5072443c63b0c3e2ba2382c7050e212206265910909de01541e0803106fa0ddc283850d0342055c0a28dd5273921fe517861915d6187c574886f8b7a15bc76b838b05e9218689382d690bf04fc441827d2c4259da42ec79f044920e60f187b8903b164ca4547fb8b261fd626990828fbb11ac24e47b990d21b9c42687c90f711f6e31e81e5109244ec3dcd3930bb5053e02f805d029d1ede2ac881c8f5b147c89747ab86124d1a3b5d73b14ad1d860f8921d03e91cfe3be86368b43156c2d0466f8cde1bd2398c4cd08525d0c27a40b78b8602ecb3e9389009e097405b4715ad36354c32a47078bfe5b6a331c6630e191c1638e83692d3a1c3a0bac16f02ea06742a2467f9c0a10dc70146039c763d122dbc5b70c062a0a323c05529ee0f0a31cc0c70fb5180e53985b7071e29da2dbd45114e515fe07780ae8afb1584a4b454380a21e9229dc64b28d514168d08710897b11f421844a5880e4b9a251c195257e06e2249c0c1019606e2233c10b29e5107e38f90f6883b0c64b9243d9ae824a9a1ebc0ef07ab013405543d38cfe3eca1e6c7250de90e8e32583858d86578a1a7c63f0c762c2a1a5c63704de12249df42f7806608e414a943685eb078c13082d085e710a47fe42ebabe6176a16fc1a31e8d0aa639284bc854b1c94934429d817e18c431984230466037205fc64f017d0a461db941884cb1a0c84b42318dd61192116c265045a1ac463082311e8d0a3e26591092e5213bc08d811907c65884a20423184ca2a5413286b118c20a4414786b304ca2d6c1168335066626a44a082310d5a18f431d8b0918521c64bab8fdb222e285a148c2650d623184b9d828f8c26317a132c22d04621d8a116c6b10d5e1a0433e8c6518de09946358a9d03c60b2c3e2884d0bba08b430d8c0e84c3237c2ee422d87260984116428189aa0f8c286427d80a601240b342658d5e1ac43098c6e84c3132c62542318c961abc358864918dd08b61c58393024e312a108c26b04e21bcc31684608417158481c4209806250d2103c09d090e4c42102c4b1216d07e67738e8f0292361a0f9ca0d141e145450a41d1980618ca0e2c2b506d104ce50483f91c1504c684296f50c6104ae2659736822b59a418741018c7e02842b19414817b432cadb40bb885218da05bc0a901e6441a05ac5610aba313a059c3652c9501ce236818f108501be14d93148023041c8a7400f93d227fc18f89ec801b014472d400b940a3b9a003c44d015d00162118eea8007000c00380fb22ce388a001c00b000e037c77e8d6b0006) (q (ReplayFast.packedGroup 6 0x15744a8895513fa148442d87eb224a2e5493187e1112a4434bd483e106460d2471782d1178a078c71441d3a436134c37984ef00aa0de4b4b86f12cd217440e94d6b8de6134c08a85a70a8e15cc86540b58de6134c2a385a706322e142d38baf09a61bccb4b81150b4e3ddc2b990cb20722f0436e80b510b62254a41883d0b2a16443768d6b0a2641dc59989fd172a124409f8f191c5e1904a7450cb8dba432a866c73b247d41fe83f855d0de63fc4953907f0ac610a45ce507f822a52727f8c1151fe2511483f90cd293a486cbcd50cd9fe251142d38f771786486c7a6507f8b4e3ddc5e68ff1288a05a42d38115243641fa865d2f1178141fe36e80b5110a1e24ad28bc0a0ef16945e04ff18a7e35b27eec55d17813c5e80f826a98fb5cec53348899e2e028a307c6f10c1d1ede5998bcd129e2e12317d48d23e62cd22d3c62f1eee169a317c6bd09a659642c08fdc8b4f04542d386ed0de631f43db8bb10dda1bcc63e979b022a1b7437387c90f161f9c18c8b7b0d7a134c3788349053e06040bd911d05a2027c0b482bd03ba09ac953862f0d4921a63128b768f6f1bb43798c7d2f36134c4448869110a5d1442688210d16548c7f887ab0f6e2e74a0e838f177a188c5c747b7af365d1434688851042138c3db85130c4a27ba444d5a70dba1a1c5d28bc3059a56943e39517030205a4420843d1112151a7f8c6e7110a5d143e48821057e0b44a918b2703ba0e2c1cb967d2a1531f635e84d31dae442487b907f18de0f64440848507c23a12507c6a10f29169e30c85a69353134c4d445a78de6189421084250d7a134c1f3850d0a7e5b7208aca0f0c4a3fc42c085a7022a31f483b50bb973214545ce507797462e744c88b98983f147460f4c7d941e3fc42ca859118fa1b2c26986f12dba10a485d853f0a1a1bcc742840708b9283e63e86cb09a6432c09f850d0b4e3fc450785810dda1eac08a96dd20ee58cc61b8c250a262ffa507c5950b221b2c26986f12f8a0e0486a4a03941e2fe428b8a02941f144c28d8a0ea1970c647f88581036d42ee26985c92dba5f149cd50978d9a189a83bcba32db22e62613cc391322309a7f8cc7d09a61bcc7f8853f27213dde37990009e9b2ec44c88bcc935326a42a24c7d9eee31f48618b2d0b4e31f47bb8b2908421bcc21284d313222cccb6e86bd0c4a186429f83e70a1931f67a68c7d1eee134c84190038ae622627a6cf7709a65b7463e8f7706322c8c29f84210de6109426983190d6e0afc2148f570226400c8f88b8498fb3ddc21086f3084a169c80084d30fea16042ca84292dba5c440b4853f2f8a400c5d890772c0e31ec7a68c7ca0ef2644ad28b7520e752843c2500189a6164c80094569eef1bb437886f3022a134c8398f77174941ce18c811516f2045459382bf059a0c7c35b84d30de61bc437687bf227642443e587e129061bf416c83450ae61904094829f0a8a19e44f1850f080e435a7bbc5932f16425c839460f8c1e0bfa2d3c5a70de610a426997431bfd169e7bb811506321bcc37685a69f673f6c13545a789a613bc90d85a707b2565c20190771f662de2637c6bd18de43da83bd21b09a61b2cb94850d020a38127d9cba52a4a2c9a7bbc4d30de65a5c378926507760ea47bb910903a600942e3966921e608d4ae280b90a1a2f4434e90ba9eef0c6490d8fb7036d074e269969722123edc7a2817586ca4fe208ad0772436134c37983d90dda05d483b907f2f523eccb4b83190de213bc7db83bb0bce178c1d48115135215cc2c885952072432cb34960b0d4a00d470282bd1eee074c28681550c263f6c6ed90cd16e647c2866ca6f14a2226455749a989a626a47f850cb8de641dc0ba83190d96134c34e8fb706ca1b1c27783a92d2e42ec7a281b6a18f1d6410c82992b8942ee2f185e7046a076cb6d95c4822b134c37984ef0752178c1dd86ed1f6e0f6483f97a91f665a5c18c86f1249e142481c8114a12b1a74286507faf52134c35e8ed7221243dc1dd83a907b2498430a85092c8a143283bc1750c3e05d483b907f0c421604b0a507f89a61bcc7f885450a7e143c285837f090a188486f507782ea425483b907f0dca536a83fc6f10b8659f40ee907ea12f18a42a25077975e41dc0ba8b950b860e3c84b5095a0ee05d421984d306321bcc376838b21fe3d5c30985c31f2e497484a8baf212f1bc4b5a88230f920b3488d82bd27362cca84ac4d32db21b54438887b0f9621045bd8bb114b62eb484a8ff10a7e46dc59482bf2c0942562b9858122862ea283fd0870daa21cc89d82cb16520af49cd50778c4205d2167d369059d41ce269859328ae1b0c388950114e7066cbe249458ea659620baca7302ea140c2c086ed063218ec4a290731f01315ea9d8c56a0e74d1c7c8815b1c5533b66768bc69f231eac0db4175a0e629cc2c884d30de65a5c2ca85810b2640e47ed8175254e1bb421790750a1a0f9c3248f910cf141d636386bd0c4d41ce5398581128a18ec3128f80a09b44ec82a503986ca4fba80bc4130cf105d653985950b22164c2c089450c76134c379943b0a7e05d4be280311f02400e37886bd0c4a43542864a738866134c37996971fe2151429f850f217e278c285939106fe121453986c721be400c31d90170a7e143c97d81910c9e14fc18c8fdb02de00bc00e821903ea0c3c2058ddb02ce) (ReplayFast.packedGroup 6 0x86673b950f0679070e09f81471d423a547858091030a4b248d490d9038639dc19e8edb04e60a6c07588a308de3c4a0e1c13f1d2a017c0a38eef0386364c0b28ee683871d1c0748e5f2eb648e47808ef701723c4a097c0ad0de61bb403e85b90b0e02d40d38173028e0c6409781c328fa05840ad81651d42364c7778e951e1602440c3805d01d24b248d490d924721d1c72f8f132eb63c042fe8e851ded082e02b85e72581070e37686f30b7215cc3eb81c3164652bc5c241c383862cd459986af227255fc90941c3913252bc5e64159824a059a03ec0ad016a069c0b9807d1ed60584750412fa56a4b6203ec0ad00fa056c09f85a680fb01f405686ed0de616c40d392fb2e1a051c2ce80b50a1e42fc12c8677206640bc0e18f3a80fb02b437686f30b62069c97d970d02d2167405a83190de2056409789e30a1e42fc105847f04b24e2c96c936b04320cf414b807c84331d8c20393ec825f04fc99d812f0ec60ce2105d2fb028e143c23f938b041608647ad818908e60c4441b8f2b0c1908660a392fb0a1e11fc9c5820b04ea08ec9648765237e08ba105d01b1e62070e0c4883a82b302b42d881470b3a02d418c823b04165abc12f82670432061c0ac845512b2070c80d883b1e6125667e88f23107714b42398f4b2591070e0a381c329121e9c8e491a923624b24306cda102ca3cfa22ad0191f8e3d4c0e18455259105660ad815920a209e40c38df300ba039c82d80910a5a11cc3ae4219a0e241ac80a81890a5a11cc2bd8835106e46a479592c91bfa43147a1420b815a1bb437985b1034e4becb8681470b3a02d41059071031208647a1850f217e4b2412c876d20d620ec188c52d08e615ea10cc15b2079082e05685b1028e082c07182192d160c4430685a71e7d183613c88a308e6416a188c2190622169e8b88ee686231bb405686f30b62069c97d970d016a143c85f905104b31bb4306421981c609e40c3829f015a1bb437985b1034e4becb8681470b3a02d40ad81650a1e42fc23f8259062208642d3860da35a0dfc85494b1046618cc32e8f688b4f596c7a98e0f27ea3ffa188cf5b1c263c0c8034259853e393c13581c92d5218ca10cc0910a5a11cc3ae88a300ba3682105ce7102c2000a0e9d0ff2fa10446365918b1ce5040e0709360815b02b49bc8e37023a04240828029005e08244ba89b90996082c37b80b506321bcc3768639020616e42b9858b0b0e4c4c7ae833d01ea074c742811118de265c32086cb22720c44b07903c83a7132c79985f917a104462dc858726f238dc08e8105005e26e42658e8518de265c36583110432415c6f9904b20ba3fac73d9022820742842d340ad84161bdc05a81210206162c2c380ad0a023c0403181731d42019c18c86f30de208ec31c85b1283e43147ba833d1e16037c07d8d931dde000c2358edb0072061c13c86092332183478340ad8206162c10586f7063202b4b1681b2815b02d4081858b02e6161c090820b0dee1bcc378823b03a6507c06f80f501de03ec7778ea11d2a3b6c6c9811104f23b1416a821f015a1da2088c6f11d423a5476d8f0b1b26000c0c3805f04f200e43048f070c1a510c8cc88771e2611ac3a88f0123520964088460d886610f49de8ef68c1310dc6b541d3816a4282081c3190416074c05a81211d421bcc37689510326143c0ca81830b7204847778e950c12040c5be816d063e4b72304cf111d2a1be42968f131e0e18b485484272d5e3b3c258979f04fe17ac30694391d89082e05a83190de61bb410581d30b7225440c981952e66143c4f185a702423a847888bbb2f2a2ec4296914b29b63c1c4118bcd2152109cb5787c90d7a3924bcf911b0c0a0c0c59a420b816a1624b53858b0ae60c6437986f1047618e42d8941f067a037c07a80ef01f625645dd853102d618249bc8f0b1b263bbc0018edb176200e413c84c7041620c42208d6b88d24662304c5890dda1bc437983190b1618e419e85870242132c0938e37023a43cc01781091ad61f2443e8609211a38145e646098b122cd4365939d0606265c30482129ad70c642c4858b067a161c88d8d6b166914c62ab817b0f0a1e04886882d0a61381635e8c6f0c5e1a926b5c6cb06065b0c4cb4951ae1a06ca317c5f91d09169e26590a5024d120e388839d89061f5a0e9c6f30de21bb4b868191283d02d637686f3016a596429f85811b3a134c28585b90a1e1b1c25d925c822b3edc9bc40b58632169c08a80b50d960e7431781d30aba52720e9c62f063204542d380b50d96074c1ce86c70de61b742698bbf165a528c2b18b9d09de5cdc1c593a117791edeb0391f08c5f02d436583191eee04542d386ad073a4d0459a439d9eee2f345e0960f170a1b74bd341d3816a1b2c36385a7063204540e98f7712a21b747bb855d10b61f841ce87b72c4614545bd439d8dba1574bd3960f073a18ba0e9c0b50d96169c08a8f7712a21b74b039745175102d62d380b503a63ddc4a8cf4d1785074e05a85a7022a074c4a88f7717861574ad6852313fd254608a86f31fe24a9c2698547016a16542c88f772d2e1bc48848119023640e42778e5b265e43245e1855d2b4e060404f8fb283a73ddc5e640b58de6134c7f885470ae64a9c2d383191eee045411d907f016a2e146b59039178225440e990031665254690d84d31c0a041428686dd0de6))) (q (ReplayFast.packedGroup 6 0x5cb401f80e323321cb4219836b097a47e4482803f064208ec071919903ba0a7c04f826b12120c6442d863b06ae335cb3e82352e22086c1108def218e0c3c6e042c9a952271c2dc91f90c82155c3c1913b105e216c0c082cd013e1a34297841708762c9c7758631096250dcbcf94dc84b3011418c80b5120e01f45998b2b0dda070c59a85730b1652a44e382c910e644ec856825885930cec59a42598c8215cc2ab890b0dda20bc29784170c6a095c1198fd483871b0c0e1407d808a0c6437686bd059201f459a81c38b121c440ca850480fb0b2403e81c30b12187c3128bc7172e299c0f195430f8a1e8442b82590c322f2a12cc6b903fe16f42fa83f50449070ea3e86bd120e02d418c86f30de21bb42dc970d03860e042dd81a7080e142c85f84d504b23da49f68eea859351f435e83190de61bb416485730b720e042dd84070a16135430642c9808a51f435e86f30de21bb431784cb26f226e4478924f0a1a100cb0985871d0a02e486a810905924cbcba4462f8532226402282990e022ca452086252f86186430f8b310c5e2cba380c045053202d45958b292f2a131c3ef9091105a1c04891852f0c821ad420b8eeb1661241e97d85890ae6011414c895b1132241a49fc58b1ac91d963098dd88e07110c6af46538bc61a922e5cd8902923a42193c27701d65d6c10f940c86230cf4b45412f868e47ec19d4045816a1bb437886f3063201f402287ab03861624b538573025e0c4409097950c4a187c30c83270b9627444fd89f913de18be2de860f87260bd2193ca5b17562eb45c585bd194a0bd45cc838b07ee0fb425b832724ba3bfa2e5c51b171a2e4c52b8b91098e16f441c81e305ea18ec168838b17121efc193882d2bcd0e7631d88388387070c2dc43818b76143a188c7ab28fa1b2c2658e3726f226e49fc924f0a1631bc10484030b0e588486a4205824238dc08e41c3a8fa3cf42dd89e30a1e25440ca8380825f1bcc37880c10196507a022c0b5008a5eac4ab893f0aae5354bc789490c763de449a4111846618d2056c03100420492022c39d0b120c4418c8045018602b40d940458632011408881ad062d0446188831903660e742c380dd027e3cf42c486cb0de61bb4088850d0d4604bc0e18e770cf1070e3769243247d04be381812e82230e7418883190366161c06e804502c204fc79e80b502e61bcc08883830466081485486350e06070a088c39d09f20c4418c81b30b0e04fc79e86cb016a1bc435285cb1c3a1b2c088837f24ba58841d780a7216d172e1ce83110632161c06e8f3d0dda3f6c3298678873b02d418880450d960c6437986f10dda16e4b8692fb0b76278c85f850f04b211fc06e936b073a0c0c14d8630873b083c25d8f688623011418c81a7062d0116022858b0286278cbbf4045808a1b2c18c86f30de21bb44a885892aee0c442658e3726f226e4104811d106e588408296950c1e1e52188c6ed0de60c64022807d12a2162405a81730de208ec0908e9d01220c446c3805d0b623b94a0f80e907fa58b407780fb1dba000c768818704f200e43048ee3073a096c764822f0f4e46fc8e4921500f211ac0fc85011dc10e76768805d04763a9c13582210c5a38a477443118de61bc407a941e808b1b2c18c86f30de2069c09f81ad0b9605641ce86a313c614342c4858706220374022816682b30064011806502b10e768578bed052e0cf41ce87628b9704fc36584cb1c6e4de44dc93f9023220dc2e58a0e85330c6414c862f12b21bb437987650c0e0b343e4887d170e0cec5c24959857a0afc9ce8b22906f58649ce811d106e5882317c62f053120eeb2291648c5f4de471b90f30d3226e4265850b22ca161c317483786ee5ca23b2c9b909961af4a3e8c6f249e100c1bb850b0c3259122ddc15b0326254214cc31916f601f414c86f30dda16e418c85bb12a2064c3b2850e87031af4a3e8381080e3da4302974b06191d964f6851b080e2dda2ddc2990de61bb42dc86f10b761af4a3e815b0a1e278c20383810c1b18647b445bb863201f42dd8b850a322dda2ddc2990de61bb4a97429980fa0c6414c8b7b13da147428d88691709169e1078be085331bb42dd87ab063201f42d382988b7702d42c496a70ae60c645c38b2316fa5e545bd84550d6e0afc26387bf212220b4399852f0df6105c2dd86410c61169e5c28b7b0a3212ec5bb429986320a642b980b516fa5e545bd8455098e1efc3e3882d0f122084297818109ce105c04f843921822de2239c33b10e644ec22ad11b16450a76366830e85331bb42c4858b063208642c585890b0e06b41888319015a02d40b9892901ba0a6406e813f0466070c213829d040b1a7c35091650b92174408b83e7006a029c1d78204853304fc36580b5022208cc0e1c6370c6a1a84097c299247d0446854964f0a1902b609f86cb00d201ac069850d067a1a8c91f4045808a00841ee8086808b04fc18c811104fa02040229645041e0be473b8f1680fb02b4097813f0dda1eac36586f300fa06b42dc85870fae069c18c81c302c255dc1888e3713725ca41bb8111067a037417e89572b72257a088c0cd2c420442188c31902c255dc1888e77067a407c14b8bed058e33cca2a826a8623058409f86f12d062f84b0c8e4f024a33cca2a801b1c1209aa0e1c0ad025e02d4379807d0fae069c0b983190385) (q (ReplayFast.packedGroup 6 0x18fc58d472d8c7a18ec57c44558cd65712135c489277908462de938c816b5cdc34f90fc808b08d42e881da807f011401f8861178200fc05a88611772084426386df008a00fc05a886118c61bcc13587c70f921e2441086e70302452c273809f0a260e2c2218b950e5a2e8a135c455007e2184532821109ba011405a8c63106e1bb488d82cd05a22ccc15e81dd03c61b2c7c088851046206c3f3878b107a0d1c1a48181063a0a7c04f886904d6145c99c923f13f92216263838109cd21a68a192290ae61c445e64211808a0c6443481b710c200fc26588370de613bc44282bf1666084419048858de6442426584ef016a218401f895712a611540228c63106e475c1668b330f8e5494a5e8789179a0a7c0c086c3013e2542434c03f175e218622a8837008a02d418c86f30de21bb411d892d188a21a44428889125e27cc5d68a5b0f562ca415f86b903fe218418e831f07462ec2430c861068d24be26388890dbe25243e387c922761e2441086e70fc20604632914b09ce0d2407185130082110c9a380a31abe1d448d492c9036e058449781651af5252688d81b705a21eac52081e30c3e542a444c147036d221637686f10de620dc49680b5174e21a422a80b5008a1bb441b8319036e1eac9a388850c4a2e32442c1610a2605946c98bb7165652f452e81ff04423b14a2f8eb290d3011441b86ed0de21bcc4968ba9177e297c434861f177921a62de82f5072618945c74455808a0c645bf80b506322df444286ed0de21bcc18c883708aa24b45bd4455863211542898869110b00fc18c8b8488ab08ec18c80b5008a00fc5f286ed12921dbc41e845505a622143d58b84910b1b7c8a5882310421e2c3e4888505a222244f6445588aa4da48a549499036452a496c95f0f561af42658ed718de24b4b09894892bf132c8848ed718de24b4104894988065912440c6250c3e2202496c6bd099624b2497c15b036d220635e84cb1dae31bc87b924f11020e94b474837863200fc30c8b85007e186441b8b332a4a446c4a48bcc906f02d430c803f17721b7c0228bc112ae254c4978c63106e27f44e38bcd12be1f1c3e4878910821b9c0c09229217a14842208b951cb22e8a4e3c92f1292257e16682bd12b31724799492f808a00fc05a861918c62f045dc8baf12b21f8441e892f175e2ee47a692290a26186c5ca4959898e1b7c89d881b10b60b448a584e70a26175c5ca86171789252689d87e1125f45241a3492da1ee493c285490b882e5c42483c5212b39097e12f82670bd2490431b48378de61bc42658e1f11c10c86265832086af1b0c1bb8f7307cd0c8627797290e025c62108c4032e5100fe02280b52f2600fc5d986df29aa00fc0228321007e0114108432186422ef431d8b9d06ae132c022803f1282250c37986f1221213bc1c583b7074a241cb0386cb106e15e42e49695020a5a3a483d1f10cfa0bd452f432186ae132c022803f128202d44a186f30de2442427783bb0b860c8441b8bc32c0e47ba1abc045007e02d4bc98ba929b658cc108c61b0c422efc5de8a5f2996548201fc907042202d40229793007e1454b1986cd12162eb41ab9521125321cc89d82d103c6296a485c211016a0114bc98907007e186cb194907842202d40229793063254a45bd470186ee5912108c0b5008a5e4c18c86f30de208445be86df0e02241ca578b22920f02d402297930de21bcc18c821116fa1b7c38095ad1252249411d82d3120e2e0c35895050d9e4dec439887b12b21e0c3b98841111227b42e888e0911305440a6817b030216a4074803b0ed2110444449078de21bcc18c80b504222df449489250996387c47089ed120e15cc24c490789324e7c2ba8b8691c3132c88497291e8a0ddc27747019252249426585230a3e442427789ed16ee0e2c72c97a907422de45c08f450c765454a518b831c3e2c8a108c0b5008a5e4c380803f807e0d2490987e10d024f8a01fd38504f20a7cad686ed04761b54ad4887310f607743c1884102f606048a185a9030e027c01f80e3092211b42209199125e084433c4701816a0114bc986f30a3e1c04bd5892d120e3964bd4829f126a252431d95b48e031c0414f88e106911c0637985230a3e242c02281750e020d1c470c7e10fc644ec470490b899613bc1c5910900aa27bc08e8e592f5204144f889f92a2a3c644fd4907816a0114bc986f30136025cbd5892d04d63964bd481dd126a252431d87b88e030c7426586f309de442405a80452f261bc438089070302027c4a886c31216256ebe18b9692a3046437896131c163d14997826a92171bcc88484cb09de046402a80b51cb20e847a286ed2cae08d439f4907aa9e1e123efc711108215cc8a1472d89661192380c11b09961b2cb94883706ee1a848668f448c5f1964775460d81ea4a0a304c68b0be115e6b1080350ba24e722bbc01b2e0112c641e87e1068e41a42d1443b81ca18221c0c38b2cf90d5e3108f808643192ca83909d0c610b2637986ed0533400c2dc4259891210c203ec7c910fa4482022c6ed053201f418c804503860964164952517990b269a182598532011418c807d16661bb40e18b35025e02d40228319053201f459586ed0de6070c59a96a71666096416485790aee5c342dc94c716662cd48f68b3506422ccc595855712122414b53823b0f161f240c082d12f12) (ReplayFast.packedGroup 6 0x55e240ec6991df51df634d964f0a7a4092371c3bb274e13d2058c0b111da013cb3e467f8e323e5a30ecc092bde305a2edc01909b65b2c01a43078d4a0b3e00c877c838715a437a40d58b9e5b3a035d7bd00d62ddc38e86df1f2e2e32035c68727c621540358b952f7a1c5c36f8b8d0cf61a0ca2c85932f160f24b9a86410be22e4a059c5930a1501ae03580b3018726445c740b38dbe2e34bde871b0dc657244f78343103a070a035c6df171a5ef45c580698ace4002033d1310b51019636f909a80b70e944b9402787ae0474090810b0fa100961aa900c804719fc6b940198166016c9fd80b300b6009c4d880270186006403580b328f6008ca008123004a019c032861d0c4626fc0f18d7f1d120524759402781aa02cc013947d0bd6189403440d58186006403580b328f6008ca0081231171030e059806b28f6176a034c05b00d602cc18393da804f46740594025816646740128019016607d430a805b004e188c4be40278166009400c81f50c46006403580b31156030c39188c70ada02ac2b5830b27d6000c06a80270aca10c402d8307113e077403488cf122225b44b482bf03fe0b3c21c8ec0915b37142f78e00915701ac9a280b2913f02cc8ce806b0166008c00c802511560c2c0fa811d113e02cc30a805b00d644cc9fe862327b522ae45d806700ca008c00c811d03f2227e0598019004a07d431188aa8e130db41cc417586da2632059c0b311ca02cc0ba870911aa0d9444f470980d606bc46a8991128105d638488bb02e91c2601180190e111a3e351909486cb1474b6c40b38d1e22b41b293f90166153c4a089372a52254a059c0b3115a05d20acc21b192102ce45680b3115a01ac38e93e91efe50240ac48c78032009448981ee915b01ac39488bb115a0ad447e891312ea231a47ec06b0c420c6406180190ada02ac6d248ad91fa12ec2b6856b1159231e0348065118e246c6c0821b1b09246e10e82211d7123f648d80191176008c08e802503de01ac31088fd198e0d8c753491b803222ec011811d004a07bc31088fd118d244e03583190032009478486f4918f01a40328ea31afe087c75248bd9d72361410e8ea48e8b1aac2b58744917706bc03548b980d24ff476248b58aca0f32425c56723d51b5e0a48e8c8bb71894455452fa3121d043ad41bd8a5610c2069c24724c5034635485ae80d7501c46380d301a20c24035884b0bb62702035c6d701a6212c035806900ce5484439882f0bb6143cb9486cb037a134c8b285731332131435189ab0606154c297831d082e224445a945b0c61176e2ed86d78dae252a2edc0d30d1e0344184806b00ca16f40f188b912a2176c1c5863b082a12cc49848b9909a21e4a908952916b1a3c0358065097610541c580d310962494a90887310fa21243f38347063a22d44a889c2916b5484439806900ce1b1482683029097188434746d78c361a3e02d892a8b133f14a90429da9925482069c05b124a034c0618019004a212c48888cf053a57f40f782bb03be0a8c347429d80b6212c488829d12fe016c2c488ce8d1f01a40338f1b1d9a0b547bd458981a21b6436b892500b601ac03380270032500401f916525f614342b9868f0b12424c4c1911f03ba078ca9c897a915f18ec6eb48ad8c425802425d29701a10a7614e80d0867f18ec2de884a837b01ac033968481a33b9419f80d1117a06f445d88af122615ac72c89b91c2e5ea4456838b116a22e2489c0d1117a06f40ba88ae837b06f403581592e5224840ac8ee50ad601ac03397a91cb23b5c4cb8e1707161ab48f882bf1236244ca8a891e924322f419f89a1037a0cfc49286071dc624820acc06702b122f619f80d109ba019c45e8159117522f697d857300d6019c8b284dd132225042c4815900d601a40118019024622f47708ebb1b4622e42f7958281a3034406192b29dcb3b94033806b1dd21b2c4cb4ee99dd222ac033806503f24fac774c06702b23b9403597289dcb016c488833f268653f219fc33f216655da19fc92501a6034431290b3067e3b9430c8ee9063e53fa774c05b00d225f493c88ce9dcb1894a9b4ee380ce01a4504806b23961624abb4ed18ad616e2767c2211b99368e03580691b46538a764c6b10d66293a74ec6310c6e0a54b7d4e958c92189a748c6e5292d0c0618082da9cf70cd46a947158e2a5a6c1c24e73886e21da72ec047010d392604c94a69c7b1ba437785b89c7738ec73780eb1cb938ee07180e520411216242972e9c5f00fc13842cf859e5ad229ec53d090e593a714c6cb0a1a45943518e129c3b11a421b849b240a028a709d36b2c51383e7a284f289b7136c26c80349c0b143c269859a8c0738ec3018e3d087a3d426ecc46f094135ae02481f498df042ca2a4c658e3e186444045bb8aca1c84269947d0d7a16042dd850a98c7065c2dc44838e36120a61dd4552fa217a25f2c45b1ed92f2e02781f4976f130433c4bb38dba2f325d6c5d1046a18ca591c5612a7d1dfe20592e30c0a00cc3bf80c70425283e04d9478938f0244925495f97fa308c1c98c3a92af4a840d5806e92a316f40f185dc9293173c2e88f44925f1aac79b483b907642fa496c5190a2a2b9a460c5612a61222686d92c8910b024c13a91bc90d3292c5288515148d2186460925b2d750bae31e82a303c20baa41bc46128561172396c72d187a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d3408e493f899624fa7aeced70ace3d742854f758d52170cb0c4f738346166a5eccbd90c7e2b620e8d33903a13d760d195d49eb7084c60193869ea70c141958f5182760be27a6c6cb2d253d2eae791349e8b54cc1364f4387763cf64d5939c9e77171441d4f3785165c12798c4b909520372795c0c901b206e22c7c6c5066a163c3884f27a4ba4a6a791d339265609a278dc56318413c5e5808f1393222c4a788c1d90c693c2626985952c193c1e58e80a1187d14fe29f97a09dd30314064859a9b4b0c646d24ee58d561a9227ac6ab099a1a92023c04709e93b8e355896d192112b625684bf01b93b361d780a708bd13de2b784f709e213bc1d28e0089ef15bc267896d1c020edc27b4bcb84d22f2c136454388ba150c2304e8d8d5e15442ba910497af13345eb4e178282385a635c5812ab5094e31f825289071c6c2414bd78d5631aa572c32b01b9256e1f09728923753acabf95f6917322e45ca48d989a65b72164c4b7059122e645c8b2512b6236448d8ae517ad38fe3df911a97af1c9c0358b91171e3b9429189ef24622b1c20e82b506322e34a5c831d06d2295c0b0973b1bfe3ba2572c8b912b623645c88ae5022a3b8a572c56b0d5647e4035957d27322b1a48dd12f10f62104439806b1722246c5c78ee52afa2b1c20e92291719246e48d841d1d99246e2b5912f10e61aac393806b1dc655f48728ac691e315ac47848d9917223645c5891b0a3a06bc4f748d9964a256c46c912e942f16046b648b981860e7445c8b2515ca285c0358b9116ee2e3cbd388990aea18ec2b98b8d1712159c4d483a524c9285e59280c3073a2ddc5c88899142e15cc7718e031c7d2b9606194d717ad22e6061839d11722c944ad8ae5025e287a572c0c3073a2b9272dc63b239d2b965c88b8b16ee158450bc06b1132498c2b9863b1c062e224adc0c3172d22e659280c3073a22e4a7d8b76917352b45eb4881885e18c23bec65b0cba03721cec95b16ed0d3677d832f0662192c38c86ab0ade1dac1a68a1685e71c64325877d1df5030e06182f3172218643038719110239b40358b89073a295a440c56f1101035614980d48b1b1aec3258efb2a96068c2c6864b26a23bec06a8293118d1dae15c911685e71dac38c80c31722396c31e863b11723a344a582f315c93a3620e8319125e2fda45ccb911cb618f4563852b0ed6030c38c88b89cb71dac72d8e8d00d62c9477294a29cb70cb472d491f81de54ca45cc319125e22e23b5cb950e32030c5c8876b123e3c0c4a5491f8c761c647808b888ed71dac5c8458d8b1a247a781c31b125d3c0601f892e9dd318ec5c4477d8efa0352241c4830e193b962ae8b8e9dc7155c5c64e6d8ac615745fc4e69818e42c26bac0c901b206ca4dacee3136a10dc21a8e68936b410c21e8e6c8047008c4da8435087a35d2771ce6f209e10e482246638d86165c3314ee183ca28ba766cb252aae2b1a71fd5971c7d3a3630380c29d1306c432a4e5b9e8e189a38ace390e2939260d880dc941f5ae428640af81e202ba00cc019141d38a600c8e489c2f006471444db8032136a241c0190905384e00c8e129c1f006470749578032255a4a4c0191291238600c88e08af300642bc4e0b8032382a704c0191c11380600c8f4490bf006442f470580321c1239fc0190e7d0a3e00c828e840f006410344678032119a6ebc019287d02fe00c80be8e2b006438a4da3803246b2006c019001935ce00c96c680df00640374a178032285a656c0192ee5324600c963a980b00648054bcf80325f1a501c0192e45270e00c969a8cab006432a49c180325a724dfc0191cb526c600c966893570064b1049a180324e2a4ccc0192625265e00c92da931b006498b498380323f6a4bfc0191ee925f600c8f26864b0064192497b803249aa4bac0192215037600c80dc806b006401a496d8032422a4b5c31d070925a62e795cc85e7192c21482f30e6a076434c895385263bea4a5c63d2f7525062b29000818719fc06143d387a648aa45dc59326bd030e00c88bb018614ec44e8e390e2a24de25c82b91263192ca1e492b83ba3882492c1e30b7a0afcab494ce8187030c35d8b9116ee295c0f182d122761f841a38921863a3bea48fc0191ef212dc38c858f1fb64cfa48dd6331729244e04f818091cb2e445ca8ac70c7a1daa40ec01906b60ad43258911287a439c25c84a908965a6c40e86308187030c6028c0911ca47f457148e59176006438c864b26a2244448988e50cf212e42258ffd0c625fd41198699142e068c77d4913807e1bd2488c01926a2192c38c86910d2604b477d870d288e5b3433c81a3052648da47ed7110c4d239600c82b70c4e4e7c7a397111f26121cbb548d58b924222467c64b0ec5030e5ca88bb018612dc2b687d6917722e445d86bb0d4e1c6432593511df6552c198832f01aa1df493688c70ae122ee45c88bb17ea00645e78bf70aa625ac35d86a70e32192c77d954b063a068c06a8293066e1df44638bf91c721eac7ed8a030cf2124403348c780321c64b4f8f8f29d11df614981d90efa5bca45dcb8b17220e5c31d855f11562e345c984c71da6534c42740d59ffa0354a2348b98c4e22ae00c939f1e8e068c32886c10e321724b888f932e6242a43be843125b6537c844973d00420adc65686f1246a19e244fc5c92e225cc485484310066) (q (ReplayFast.packedGroup 6 0x86c6f048af8c961c6433c84ad0c4d035632587190d8603541d1466594b6297c4578a5881ab3d9c06a870c865f1c741978664a30730dc61285171429116606382af05263f1c13684590cf146062b18557185d45fe0f09510867f0e5c19f43318746192c197833122fb12b4a52516d8aae1584544442d8e32192c2e195c5210a45b421680c72cea1884261516da616594c11c51518dbe27d27efc29f2a31254e4a98f668c3b454430e4f678e32192c7b38efa8cc318dc31886612615119e01a8467020a142a7b3cf670e191fde01d87f68faf12ec3eb4f65817e18ca61fccf7187d22067ef809b059e220401a47138e325b3c218871301b23d9227ad36709e940068b6913496ab15842ab8afc8eef1ddc0b647118d621acc5aa40b38b261b0c80080b30dd61c4428242f38e32192c179870ca2f318ec3734c8397865f245bf4c758c7618f45794bf198ea2db46418bf118d215d444c4c3f987e18fc58e4fb78dba1b7c6384c4b8fd60f4c625471b9f6e1c6a8bbc34f185513d616784f4a2eb497492f8630a2db00bc7ab4e7da39e40c26bcce7d1af1304692e9139006630428b3cc63036540c6593831f16f1313606d950285ef173c17b90309823173c89a4bfd91b60e72575cc11189a5262080c06b17fa04045754c4b8dba1b7c625494b92962fec31f8ae8a2c711e41e85155af1a09a28a8d15122aa31528aec5610aae31228abcbd30a32262e5d88b7b063e2ca247bc98b267a23da8aac38f072630f28a8c39107263092695c63d1a5545268378dfd07e6419a614c5570aba30a2893d1271bf944e61f393c524ba036c7885135ac4e18c2098c9bf2c4e04c2898c0310ace10bc7ab512f889e1bd2891c6c30cbe5782212c4250ad2599c01a4e13af4a384a818c4270c6d40a65b986d095172a2c2ba8a889d0f068c1a04dcda246142a509c3ef1f7d27ae4f581ff1425372e6e58dcc9cfb39f47434de5a06237941fd83fd205137966f283f71bbd40c68188de6a25b0674287422390e621e43d787a1044644ac7a780a12c7144ae57581ff156944a62c5858712e9449e83783f920c543b61bb90de9e9f43b459d4ef3a4ba4f148424ef19de23bd41f78efe9a8b3d3c6c84cdf99be351477949e79afe086c6c049db93b62c1428d89e6a24703649655117817219e27acc03107853d260cb91da9b433d647a48da0a217192446a4a7b94e229e48e78a7a9cfb0ff41f98e7c9d9737b476550fbadca1c1cae250798ad64e62820cfeb02923c926f5d0411bd537166e383ed1b893fd6afd923301c239ba6e5d0791b960fec7fa507987fa0fdc6e24ecba0963b2c6f94fdf8c6618d404e82ce9d9f3b3c83c8dbd043e3e82767cfdf1d9e3e1a87ccdbd1f9a0fcc7e04edf9dbe08741fc8fbaa1e301541e150ef9d8a087c76d50eb84ee43aa818d73920612f7e2258bde9b9b37347fb83f920093fe67fc8dcb07e2371a7fcc3f507fa3fe2876c1ff17f93fee7fd8dcca1d7039c10f8077855a489403b4ffb9fee0fbc7fd50db818e035c0da4e15a91a2a4a706cdb71b760fac6da4e078072000a46dce0711b638546f84ded9c1a37c41f88dec9c1b0fd4706504781f2022a6f5d0db208d236e46d83eb1bd5439606d91c4a1b737cc1f7904a8f3f591c17f42278f3e089a50bc6cb027e285a602cc051e79435e6319280a1a3158c5cf50cd8d621abc81750cba3fe47c23ecc46d0fb1431e28c96d8a18b5eb49ef90fd0232046c60240b389a61b0c05950c18a3e304a858c68909cd42960ee976e937739644dd89b8a137260c33c5095871659c2846c0e900f1422e9d68df904e142262b1937ca0ff15cc7015077a27641c60f19542a0d70b441108150a0d3519cb6d867892d7519c10b96db2cb90d1614f866b12d60d1214bc2172db60a5c1c25033843e40ca801c3e30c4d3cee2ae93808c7318e44bf4f2f8186302a794c5c11e752ede3928bb69bb303ac6ec42658cf609926e9c93f2005066e0cd81729b3712dc85b4cad81ee29da212c5690849306607e8f288e37030c60c458f8e36163a2e6c4cf0b99303e2038cac95ff09dc607428f8d560a3a1a5c34b0c652bb607292668f3701843cd488f8d7a374a3ecc0e90fb11cc613d888e84cb1b84132472b8ad21cc2300c2770c01176613a8f2e89a313446cd427f850a1caa0e3c27f038d16fe4968aec871b0e342df85d8925b5894496851f15fd416e1bd80550789286e28c85251435375e9a58dd6a0a3155cbc8504f8ac630fa826c6ed04d141162b1855714fd410e2b18a82a0730afc805503384ee5b5a388c19f0e2116662cc92c69e8b0c647a28e8e9e37158478d4a2798b61474513502f98b6145463d4b5596ca14545aa4b6996d214545ac50258aba158c5a550218ac61574540475f88f61d7a80dc5610ac62d1a7c7c5611f1d40662b0855d151540562c088f0a01b04e479d500b8ac255ba803c0ef04d9400e2c588f09fff38048844b498ac6155c5a446858996159c2a2854b09ea1654be243d38d0a0f4a7f8c12100053f6e05080029fab1efc3e591008d0b1a142704fd1ac3a1bf26ebc4d31bad3f1e7a282689f8b1acc15f851d26f53ede1c78c3e9f675714173865f08613e0699c8f809f2f029423043338666195c9dd4ee387523b8a7c7c56314f93e06109828b04d13dfeb1f8a3e9dc717041dd8ee29eef155c2b18c2c9e9b) (ReplayFast.packedGroup 6 0x43ec0588ecf1cae103c220900487ff1b54439913b145e21e43ff8613075a0ffc51b8af72a3e2ada51bc6d510f21ffc24b967d21f642521ffcabd15e62c54b3e90fb016207fc1c58ecf1cae01b422083fe82df59f487d816f07160ffc10e8db8945f18fcadb8b26939346bcadb4931925a147c0358e6d26fa2ad2496d34315791e460ef95b7204a3ef22c2c3ad0c263b24810858523ea1e3e34391f08b0b184c76486d110e602ac1d690210dc2136c2c2851f0b8659f48ba878f0f221244ae791a3220a486c2b990d325d11e463688871212250f449886411efe1bec4338573063a132c287935528da44223c7c6cd06263eb48118247295e28a20b7d5cf0e4e170cb3e96cd234619a426192e92b8a031c0b7802f04711616b268a3689b729d451789c914e10eb61d680ab0d5215ac1b343d39f5a37cc1109022877306a474443ad815659f42b5978f0e520e9c80a91a2874f1ca4a1e8c63069706c405f41e98e52170cb66978f0c9624c45db91a31386161490341138da221cc89d8b4923e9040ea4e8a6681774df45b2851f168502ae2e986cd2cfa0f4c11d80ab08660ed41d6830f21f600fc84580bb0226040c19c8be31f463f846f491a5038200ec0f4878f0ea221dc7338e3320760ff43c84113807e59f41d683b50d5246c40e141038d9a0f4c055830f017659f41d6803f211643ec1da838b06721b5443981031036469489b40bbacfa00fc1d385c307725e3c35480bb0d860d2c1198f66820759f4439881b01560ed41c596b5131502ee2148735017608d401a84db1ede420c089976c81ab5e0c08140abacfa1b3405980ab01aa1884187833903a62f8c76e40d587a600fc05580b32cfa08ec2e1978f0d9a52ac1d883a922aa08d418790fb054a184c5b986d11506421406a85671ffe06da06ac5c32cfa184c8ba90fb0672174c9de91a301925edc6f6839d181502aeb3e83d30d9a24b405580d4950721c484886410cd609c49d68ddb1fa2299a055c3d3007e02acb3e85c32f1e52ac1d4856722aa08d47ff8a1b854a06da055c6cd07a624b4b3e80ab01ab074c1878ee6815759f41e985c3007e1b3435494ab07520c3c05586f509da3b9a055c6670cea42141388431019202aa059c0b301a924b611d967d0ba60fa42068411061e43ec7d68feb20ae1e446f947138c961c4c1bc9084912701ac73693808e73067406e47138c961c4c84243d38c26170c35483d30e721cd42b4866706361bd239cd67d07a60ed43668621112631144968b7314361ce460e4a1b8d9a224cb3e83d3125a0ed487d830f071657e443988711036424450d8fad1fd646ac10d8df92045286eb1796b514d6291c5459482925b1aa43259085089e0c6ca0748938d52224c1e9491b834e06b405f43d38b8659f431091750d9a0e2c35483d31236286ca2c8b73135246e44968a1914f7077cbb749a98d9a3e3c36888732276206c4d4949d14f614645494a1b92360f4c36686212cfa22045b98a1b183a54d439cc92d143e2864a4e976f063e1ce250dc91b236a59f24d4c6e5298240f248dc91b14362dccb3e83a918621b4443890910c42159c4d4857315aa5624541491b923659f44408b7306365a9c152979323e9246eb3e891b14362dcc36888712122159c37283a90c4226a42b98a8315ab2e1c89f4a83acfa23b487d8a82943759f42e1862122ea516248dd67d21f61b341878621237a22045b986d110fa1f9c48d8e711bb5246eb3e888111da0c3c7bf833915a92206325871923590f4eb3e838b169e32dc5b986cf10e621f440d87e71622220448d91c12a6a0f4ca468a1a92373e3c1e98e1491032c44366967d061e2d3cb298621196e2dcc367887d0fce21c48488873103643fc87d838b23864714440804b1bb619d433b891aa38b59f41c58b4f196e2dcc36788731036470c43e87e710e24244334866712375b6450d8bd912362ae431f8b46a3871b94274903ca3831aa48dcc31b116940f6519863f14f92c46366967d061e2d3c3108cb716e61b3c439881b21fe23b487d838b0b8646e4a9a8b11207a46f46ed804b026146f633a866b235946e6b3e8b4f236b594c2e18725235a19349de9134a07b40f431f96d9146540f653e941714fd32de32587192f1646b2618c72520292c46b11948d0dbe32dc61880a1162139c607a97b6969f1b347388b730d9e21cc89d830f169d39c6b3e83a90c961c64b6990849693446c5a44739848e1ce25a7c3392cfa23b4738903d158a2e1c050911b169d46c63338675210a49041385157a4824212605cde91fc240ec7d18ded0f212f8e8ab839c8263570c0984a1b97c648245834a0b9436302c28e8a0aa35b42148d186792cbe4ef28d5cdf31f5a08741108feb204619acbc351a38cd24274842513794b6295c52e8519282d40c631d863d156d39f631d863d146112662ba849899671abc36e90d123ea32be5cf863f15a1322635786dd067647d44398a392afa18ec5184b87958a40c431f8e7c95ab58748d1913714a92a0e5338b87166a2e9456a82a30c7e02849be8cab195e32cc10e8df919111156b318454947328e431f8a82a34b59fc7d151a3ac3a598451551a1ab8a421411c80db2779442e88590a92e21467e28b8a90a33b19a409951958bf24592457c983115d464e2b19510a32312cc20a518d83fe3fe28c5ca85014228f26e3c9151b8e))) (q (ReplayFast.packedGroup 6 0x5cec8104113944202bc7108e9f067621cc89d863b14b218ec057811320e20c1459346658d5e2e6433281e32176389a510c901015602bc71083d7049245cc4eecbbd13222eaa480c0af035e24044ee87950d5e27c45cc851d2a0a078c52c49dd920202bc3ca89318c765cec7c7949c920302bc0d780ab0f2a224e78d89f92b922eaa3cac6ab20f117ee33c92d309e516a6b9095491d19044e7108e8f056a1c9c0e28ddb01de268499c85fb2d9902be05580af022630fc8fe973b147d09968fe8afa822702bc055811304ca56ac5178ac90c765cea132c56b2b561aac72d90f52025044e05780ab299a2772057c0ab015e413c7838b1d1552077c61f857f19565352057c113015602bc2d4833b10f62104132861b15ea1b245748893022a442a057c113015602bc2d4c33b10e644ec35786dd195e47d4821835f83be0b42057c26512622bd41af8b130ab60cec43d884110e61e0c36e8a210f2a279429180af0b511e5648083050d56132c365813f2e52367c3ca83dd13550d7e480856b0d56404c25d835f074d24c61328af5067621ec4208ae90176224e8608b1284cb2c047898af51602157c8e795c9035e224a089c265015624c451b88f30d5e0cec08988730716212464490cb21a124c64ee8a93147e2aa45438a53072e24c446f908093bb3e3c644426593ba28e405591fd03c6099461f8ac321122bea51cc9dd01562dbc53d8b1c82271abc36e9265022528de51f91fd155128be8108c889443562c42d49dd93ba0cec439913b125a5cea4eec0ab196526a636695ab0b7d24c651f9545155107560ea8632925b41c481848f39cfa28e22a4c099013a1522449cd991a562772440c4bb0aca51ba405c6a926ce13349328e1f1dc502ae30980aa8fff1b2c0a084d72ba91e460a087948e27039470e46818c8223ca2c2d78f2cfa3dd422341318996383a05dc56b064204c2057c441030102ae05585c3015e5e3c05d967c885b19d4b9243258b8618dc13595c4815f1614192803f015e02ac354967d0b8618848ba91b10dea1a0445a842d06661c4a340c1b70ae2134cb93442d8d5200fcb3e862123621bd484586cd116a10b48d18317141637b43578b8b171a1b4c4f745858b0a0c9401f9653064a02bc35486cd2cfa170c31081b70716422c18b81d1079a153c36a8873103613a409095a91d76361c10e8a5a8b0b02acb3e83250b865e3c01f8621236245d49b8842d0ae2134c78491cb0b225ecc4c1863704e21386119897e885b16b4a774325815e16140db85852cfa02bc192842d11010c9631086810b0a59f41c585c3015e02ac8ba831d0b865e3c35486cb027e138435191b72de658b419295c489c31b34365939b0d4a131427090cd1352287cacc85be89c354d436a887310ea206c62584e1270a2f62340d67d0b861884b29917503a202ac365813f2d5648fa2c2c6212cfa570c057831b0b861aa422a8725226a22d4b2b44fd922a371c6db44db8a3e1494510444787760ea460243ffac1630ea1d6c35517c107f627e974a8207132c8849715020504c69bc8e370996040e1048f4c815f02acbc7967d0b8602bc05dc3a91e8502be05781032cfa02ac36680bb1bf2188450281d3060a5c4a05dc0af02061b342e1978f0c421c9cb668a05034a04c2057c6210176184c05741318e4e47740d581fc815f02ac29d85c32cfa570c0e890ff0262012c05741e9a25a453a057d67d0716115476780ae820759f405581e90176040a0fec0bf0cf107a62e183bb2f1e0ea479e41038e52170cb3e86212ca643fc89a8455128a595a057cf8f0daa040c439881b238502ae05783ad07fe2d1c523901b0c2656fcb2980ab2cfa188412488ed167a2ae431f81df014252746558b5903fa07a45a943ff875a02bc30995bf26810ee60ff8c5a875b02bc9a180ab2cfa18841c581d3049223b41d6851916763f6c55a43ad875a21cc367868120150eb640d96b48493386471041e982de07a415a966284471d8c0a583b88203566c88d40af8c4202bc05580bb9c4202c670c967c815f092405780b1053e184c05d851f0cd65714114810103be2b1a080c2232a42040205dc0b10c26519c05582b9049202bc1d683ff0da221cc89d80bb0b8659f48ba97b70cee111c55e863f1695111eadb8ae7231a2c52124c3ad015e184c76486d110e6297c28f806b09b502be1d680af049252bc55e8ab5146e2ada124c0af088e0eb4124863f164d111e359934d2b6d02be3098ec90d9e21cc89d80af0703446c51440af8c263b24367887310160eb481080af14962914521863f092e0e04223416f8c965712057c3ad0162184c76486cf10e602bc4059021112659f41c58a5f14b2125c22340afa276550c30980af0dc2092c26d85c32cfa45d46fc86771af102c61d685850c2602c40b780bb9262168433d86b10d66409405d45a18da221cc89d95b729a2409434391f482df02ac1d6872701621e44496889302de3cec87a86df2e4a2bc20b7c791125a156c36a887b1082125c2d085730daa21e43ff80ab075a1614058816f1f7924b61d68ace8f2302c42c283ad04910ffe35886b316c9092636a913d0f2102c63098585075a0ffc058824926862ad2124c3ad0a3e24b2058c63f03be28bc28f8f4f21f602c47bd82491c8528be5a58c35298656da1ffc6130b0a1b54439913b145e0ffc570912b2cfa) (q (ReplayFast.packedGroup 6 0x2dfa210c00f04460d1426c8111885215a4b3384d308424a9c841819d0b5211840528bcf017e04422d4c66d02223cc226cc00f04460d142b49667007e1ca2007c223001e0d143928f00801f088c1a683450d9a0c3c39283391ef212dc01f82a9025a34fc9e986791316147448d800e870312dc39286491f2619e4096825705510d16111834d07021c6478184d90b52186c1a286d50e221b421a2c34d04460e0432585a923fa1c64259867910fa1f9c1a28ab32af65dba2d4c4d904460e043fd8c450d9a47f42df86d510e644ec43490710ba61b342df87190c961b0c84b870d0c5e15cc20b8a33106228d226cc8cf07032ba41118381069a20742d486d110e620bc89d88710dba56ac26c89dd293a1f448fb90ad082e20dcbb782bf0baa1cca41bcabd1e3a2aea3e8c6d110f621049a18abd156a2aec28f922889b313348418573158a22421c0c81d0fa213641a6881d0b521b44439881b2276088c2e995ab0702446c4554381896615a4214971108c220dc39b80c701e21b3418781f1042e376c1c044d9903a16a4564834d103a16a4368887d0fce21cc40d95ab09b222ac489894f15b1244e4d496d889b3088c2e985690852244c883846100a20f0c2e784d9115d244e1a682230ce60c6c54e481d8d5e1acc55845a98b52088c1a687251e0516a62d487d18da221cc89d91fd22362b0a2d4c33b10fa1f9c439913b069a1b74111891314ea55f425b87251c0615ccac186410cf20a7c1a48a2d20e22aca1a6c5a90d560d34111856f202116a61a68223103a088c52c83190e4e0d6c39485a9188a2bcc35987d095e72da4a6d8b588fa331142d486d110e644ec5d894db22362da2394c5690852070c34a86930a8a3dbc39a819d0c9e02fc7988f96869b1ca411186cd0ba62bcc1a6869b0d821f443134af38b522ba6558956d2edd2b268fe8ac88e531ca40a585a9044647f44eb8ac9aa7a2c1a558d1fd1585275e325876b0e291ca60d78223218629d48fe934313ae572455c412786321ca484981268d035c843408f1c93bb155c2ae8b0891572af455c934f157521a6a6d8ab88b531c9c4ee8223067621cc36e88ab063224bc54e85a9188a216a2d4c2230e4e22ac18c8a9d125e277419d887322761b9488d82b50e4e0cec438909104461b34558886916a616a4b908a190c8212cca5248698d9a536ca66886895632d444c88b5a953b070c34a8693115d22ae4ee833b10e61b74455885b20121574ad149dd8446277452cc79526fe15b415a84b7074d277611186dd067621cc455885b0aae244ca6c9008922712dc2b6842927e603bc41b48af8e6a420c3208c50915718f4558971b2edd19960d4834a8b2f1b7436f8a9c888709940ee977a84cb099403480ab173d02ce38c933e80d3244c03482650156562c3c740698cca02ac22186ab0d9a02cc365859700d20bcc9a888aa8b2f19940558265195e2f1c357833b10e61e0c2cb40b380fa02cc132807d015622bc5b78ced2eb122be132807d01560cec43e87e719da0d1a455c069066638e473d88ab115d244e221807d0b1e0a92480c03f0549110e22180ab04ca3c6c3c74443815609944ee82650156233c5e3826501563c6c19d88730f0644ec40d8bab2982110c0c048c7a6862cba449c63f0f1d199603e80ab04ca2e022c7c03f063516261cb84e684cb09942c4973b20421e3a2c4c66500fa2ba42c782231126231c2b38ba50d8a2de44558efb17420c742c448c78b1e1aac480803f281d224e18d8cf70d8a2bca332cae900fa199456447458a3e1cc2332c33b10e61e0c3578b790b2f52dc14f86e5007e244c138426595d2163c332856b0d5601f42cb831b0e8a0992332cae90cca5274bcb8a588ccb2ba42c7856b0d562b242cbc03f0799163e2c795350f1e19942c7953515d2088c61386c50e32192c19993511df61c3419a8b990e3226440578c7517f212b42cb909a8ccb19942c7cae90b1e15845cc458f844602ac57d878f1622224c39286c50b1e192c9a888c69623233c61f45d785a2175ca604afb867621cca4e8ae915f6206c89d94c117312bee19d88732276175c1684ac98c7a2b22128c1e104a12bd62e48c9095e71c6457948c78666231c3864af38d565c94179422395ea2bcc1118b2695ef14ac8544af58c765cec579cae926862912574c5630c761e3a570c6dd0fd52b5606b82931ec92b469988180956f122c7b94a8b8722301a543ce9f1eda1052541cd9d24ba31aa53dc2bf0dba44723c7d4d50cf61e3a53ad1fd16a929c6266913091031c94440476b8e4e1daa02dc4cf00b5294e2658f5c913f192444f425f8b86097a3afc2870ebd290e37295b2947f0ad47a245db8b8240321a6d3510699009e02680268a9315242ed4a39a21228de265946c945f0fbc6aa4a219e6e0c0a496c71d2245088e0f1976e815f1464a6d407d815e01f43258e2106b65294079871480fb02bc29d822300fa24b2498c67f115501f603e973a925b47f451545a1857e290203ec92d00fa40c2111c0af0a7602ac1118a61015616843598b2e8b4302ac65785a115a112660d58312844702bc73c8223015f02bc24c8901974a18ec63e48938c762e9224cc0af01562f1a089cca11a72088468640af920202bc0558113093228bc31d94cd14b1199649886648933224c20e89f9177a12645da4113920228840898a2fa93a) (ReplayFast.packedGroup 6 0x3aac047918b131e2be418b835301ce2d541508ea900e620423f9c64d0c42048413286f30c4a105407a8e9f230e19ac00e802104e24dbc21886b71d2e337c75a8eaf0a5a30ba23bce030e4a16e42b2826b1c323b4409086d304ca0fa4379859d0cd618841388625170202e435b8ead1d4a3ac475a8d7f1d5e11dc07387f32d751b4e33581dd0e4a16e42b286f31da2380c3109353069a07c4312861b2fba2af43168ed512360a5499c88cf0cca0c5cb0489b5174631045d2833b0da621cc007913b0d960bec15e82ca954f381c6514a8b87da5b043fc88290a5128e62a096ce822f1a7c350811690cb007cb8147cf87fa0fd483246b7ab3e2a9c0ef8b1a8ab31adc16b87cf10c90c0615f81ff060256da258c5590a2e523c2584a03903644ecb8585d78ac2175a13fc27f0389236eaaa8348901f43e41ced73f07fa0fc46db429d9b5e3e6c1fa8fa084b703d46f742398c3e188411c80ab172908e60ee86210c3e184c5c9829d1729034611c86210d5203441ce86692b8a096c2da92e48f2f0b2c3e4887d0a131b4419d8508873b08e4068879704521a7435183a30c42184c92e839d101e19e43929284901f18b401f8abc873b1a8c79340d1845208e4310861324ba032424380d1073914263588c1a873b1a8c8e58d74847302741c384310b86036c06480d91eca4c2c1c38431019208a42e1809d01b23d9406d8239058a4e74b294229813a08a42f2839d1106093e21880db0192093a1cec61f073a0c3c13f80d0873b08ec11485e707461884309925d038a0e7494185090f2f19ac12a95c4873b071411d82290bce0e8c310861324ba0adc3cb839d206a40ec81b84891c5a3a7c733439d873a183446d4797856e071411d85e70c421e5c284c4891bd60e72244d0351fc240dc6f4901d007a09dc1f7821f2dad09fe18981ab061d093e06c8a8a81a318843938a3f056a0c64316951b287a03448ee42298746187c310861324ba02acb3e93bd213a03242448def1eda08a4710830f17a62aac81f8fe1206e37a473391a501ca0fcc13f4229acfa187c31093bd019237bc19282290156184c315824f2ca511161898a792316280a127d6f924ba093c2768a38849f4ef484e83792df20e2c26580c924ba105ca2991090dd61424a8d829f06b246045698be3014218fc222880f049d2f8e7658bfe93ab376c4ea4bd995a618fc5d14bc783da07ac01a4a218d321a845109682936326c40a24aab9f5637c47f4904920b208745554bb186322af25d0c27704364cd25cfc6a50bca519257fc6cb2d5907060e08aff04365d9a56ed57b2f82077c56e4b878a1a143c2698ee897031044b4c4b71aae22c025b6c6670de928460f18ee09247025c04e84608c5718ac8d046d3942230ac61e86d318411cd66368b6103fe2a6a395c92308521cac5ab8b7116da1cd4173862b005e134c54e4b7192462b043fd8b750dba2e04214971116e216f431e8b8725760e2c1c99551220d1cae4918ac10ff62dd436e8b8108525c445b8872b07160ed45b685bd0c7a2e1c95d49238ff6430c4918110970315742ab8b8116cd2e1e0f08a509703430c5b04aa3a33e2a8a27fc4ff09f243225b4cb552be210625b2c87310e220bc848868096b7038c4424b5588d210d48a947dd87d61f725a9d19b230a11dcbe693fe96a3112c37a4b4f846609ba5a4d61d14cd2cd66fb83f11bf5172e2e58eee962700747ac49cf939e29b23e9c0c70fa525b64b684f296233774b6d9114940739ac6b883f31cdd19c63388a02810b3f9423b8fec808f0214a10804695f716c40da4af3a03e482c1364ae98546094a56cd64718064452564c97f04e12b16354869f0b8a1e42561c31906aa2af23c8c6cb13561e4401a45c78b8e07ac2f44abda00e3f1a455d0c911552ace2b4926c92bf1b2c4af44ab89560372558c6a906cd2a762b484291ead2a2e9858f648c5718ac3168f9494eb125c8924a6b91c20c82534c5c327351cd62e1873494b307240e8474583921d12517d52b0bc128b62ae8aa293bb18f4aa04311abb6033c06680cb013a02643d590b30dd64aa418848d58cb223524e7ca6b072629a2470c4cb1c3e2382195c32b02860be24d4c1e503c6273a1cbd0cf2a2216f41cb495f858e5a322e6cef11a8910ae10485cc87b710ac1d083da8abf146c274433f8abe0cfa4a9c1410af1244e90f83c109e51ca631e8912822300fc088872892270794a8849058b9e20ea457cfb51f720fcc70643978ba6257c1cb8a8a91574cbc8aa45638ac630a2448c4231e211df63be86328e135d9438440f981f21192434c4d5006920de7388166903b065caea47d19cb215bc190474598064cdc33c4733a8ca5152388c0bf22f91c36ba486370cb6593a231c01b005a0f0c231413b8276582417c46af8e32192c99f8efb0e1a068c7984335866a3d42191c69b0d3e0c8a336c04b078517563be8004884f109c01a45a9884e0e7c2e795ca89b3134c4574473869a382a210ca2f1ab50d3601994b483e71b3460f81f2868b07c403e432392a6511a111c63d22fd003e111834d001e0d14488812f8e32192c01f83a30b32503c22c8336801f003c210812f26862cd2097c22308661abc19d887310e221ec3c190911082136423991410aba04bc7ce94b7063e0c8c37c85a5120a1d148a14473869a11ca26cc33b10fa1f9c1a68c83068e)))) (q (q (ReplayFast.packedGroup 6 0x26b468a862d0c523f4c13a823f045e1e9c8ea91c915da3a4c6ed81472082369c0cdc0c50182015408289b0821b03f47f480df0fba20548dd8efc81e33f5c7be80f1241a4e92031c5e71bb5005607e8fe91fda00542cf8fea80bf08ec122823f1efa3f4c02b9448802b3fb402f8fe501de394c07a80fb002a1c4c7f3401581ea370407d8fd7033603f47f4846d135a037c00a849b10261d3c3e78876802b03ec7eb80f51b82023c03180fd1fd211b44d680df019203140608d15086610f431686291fc63f4c1bc93bd04ea00543d391bf2446472490a93b51d2603c40c48f25028e015c7b0810d1361005611f827500c608ac95281bf002a3df46b9942316b606240c68f61021a3c920cdcfef0eba023c03180fd1fd211b44d680df04f63764408884300e6271c0c68fe10c3a3d82078cdc11bb61fdc7be405f9fda017c0788fe70eba09ec13a86d31fdd03c607e8fe908da03c4409880303361d7607d8fd6833703f47f4827904f63f847f78993083214ac296819b1ec103c64d680fd1fd2037c24d84371ca603c479a8fd680bf017c305c0ef1ca5017e07e8fe91fda11b44d680df011e182c792805f031a1d72305c08f01fa3fa47f6846d01be032406380c101ea3e2c6e08fd700ba27544e380731ec2182c7f049d5935a03f47f480df1022126c6ec843d1fde264e05c8fe28e27370401c8fd701fa3fa423689ad018e10dc38993c9047608fc6ed930b1fa51d76421875d102214ac24d8433086e264a4d6c0fd1fd23fac1fe80f51b81264e8548fe6931f02e47f249538a023f923f9cd5f0f9f08fc369c62d1fa51876792860b821a4c622efc33301b916e63f3878b06923f7c0c044cd899a2a722c4c5c30ad210a426990008a132084858448d8c7e1faa1dfc4cb12a64e421cbce9127290a8607a8a7684d7141c28784d7079d07e630f80c283672f4c8a487cf166900b60168e03036609940ee81f90c961924a648508805b1c940fc8e030366099476883c71c061c942dc81b303f209943068ed1005a46742b290a9054217f4246891f03ba1b3413589b5261e1494bb78a0d2c2e2d1a150c6cd0a324c3c135c91b0cca0c5a016c01b005a0efc9f6919c836707e40d8826b1c7a1c947018ed10b72183415086f3072e06cc5fa42a185420f1e2f383bc83671c942dc81f9036209ac3798ed11c0606cc1cbc61f0cd60ef4a3281f1157a515476a862d19bd06ce39285b903f206c4306826b0aca153c7688e031c7a06cc65382a10c3e2fea150c2a1233906ce0d98393171106ce2e983bd03664d4c48d41b383ba04849838ef71dea362c1fe81b317ed09ae0d881dd03f21c942dc85650a9e3b44701826b0ba618741cb8c2f036630921cbc7251da2380c0fc826b0ba618740d881dd0b72153c31d83c7072e1624344952b0bbd0e5e60495610422192462c426b8e4a3b440d881dd03f216e42b2854f1c0609ac305838b036207740fc87250b7215942a78ed11c060e5c6048c2505a21f1c3c48181013e18348ce93ed215202b466f43979c0608e470187251da216e42b281f90c161b4c0d8838f13260e5c411914b0a36246c50a46d3989230bc1c78c0c8c1706c40fc87250b7215942a78ed10c16312460689ad072e208c27484e70a36131450e906d035e069c0d68b6117d61954a928c708c171c9476881b10b72153c1cb88232d022eba23bc21f00450e5e0ee92ae84d718746348c550367131ca4a41b184d606cc5e28e030e4a3b440fc826b03660e5c30e83bd036229940f18fa51f723eec313831707e20ff42fe81651b6d06c63928ed1035e06c4090808b1d563be477a8ef71b16078c0f387d8872f305c53c806b17fe302431d81e3164506ce30c81f90e4a16e42a786f31da2380c71e866b054211dca7093470a1e135c0ad83cf032644cc0d980ef04e2252c5c8839714b651445088a2e872f01ac0f1839688ef38f439281f90542380c76883bd026603d404582ed82ca4d1a150d3ed268e1af401884d50a16056c0c982ed028909ae30f8e030e4a3b44b298613180607e42dc86f30cd62e541358e1903a6497c12d82710542462c00142a1901e3b3c6e38ff907e2086c76c426b83f217a42e293ed29b907e630584771c061c942dc8565054209ac70c81f9028e1b4c13286f31da216743f9862104e2398431280b908225f4435b8dbf1f923f0c7e78e0708e2328a3f9c1f9035a06bc3f98f628c171c942dc8e030542386436986f31da219ac132862104e2398431297d10d6e3aca23bce030e4a16e42b282a104d638640fc81470da609943798ed108ee1fcc132859d0c42398431280b908225f4435b860b1b6e2a9c7df47f38e4a16e470182a11c321b4c379857e88ef051c1f4859d0a5220948c28b532d7611dc2bfc66b04e111de31086250d6e3ea40ad8f20854307e40d681a7028e1c942dc8e030da609942b286f31da2167431082a10c4a105454381650cd609c435b8fa71f5e3e945458fac854306b4132848d05424d8c4c180dd052a2af2150d0a90afe189448d801b0052264c0928cde83f3380c3928ed10b721b4c23b864d024209942b286f30fe60a849b1866b04e22af4312861b081603bc14a933912fe1f540d4831703f22752150c7250b7215947018ed10da611dc3f990a90cd615fc310812104ca1674312840b0d6e000c66f8ea71d4a3ac475a8d7f1d5e) (q (ReplayFast.packedGroup 6 0x94082810721fe3c947b092c921b23fac1438747004a0fd472f8e931fd2115c729410d80aa011c68a927d2fa2042408685c11cc904361bb8ef280bf041c61d4047804a137402f8fe91fd607dc0238f25040a0dac6e080e9021a149c412882923361d1c9648e932e12443c0bc410d821a3f940c3837709da017c7f4836b1b8203a47f581f7008e3c941028025002a34542cf8fed032e51147b092c921b21d1c74997091ca63df404b84ff1ffe06d20c3c36b1b82017c7f480471e4a00947f192652eb61d048cd818686d707dc117c0151cb9081600a83f707fa3f8c6e08055010d011e0fb8feb00be3fa400a820507ee0ff47f18dc109d613b40aa8046840b3fac02f8fe9021a3f940fb80250a023fb42cf8153140d04367f5805f1fd2005408682050b3e3fb40cb815303690436086805f1fd207dc792822f050f43746e0422f804a397c86c8187a592478c7b0410d80be3fa423583c903ee009400a9367030e3c9428785950b22037413990dd1b8203a4451810c830f061c93242059fd6017c7f483f103ee13740128a070a4e05544148e5f1b8107de02f81f71fca39641f48feb1fd21374012801507aa394c1178fe3074210446e08e5f040a43644148fe70a4e167c7f68197147206d47b0815325923c92117cefd008210f438441f79cb20fa47f484dd004a005420584031b823f8c932803d2eb642a41ea87431fce26d43f7828680bf005402f81f725ce587c51b41f783ee08bc7f383e91fc60dbc26e80251dae4b4c729804108720e643f687f1230a1d2cb5d8e931fca10246e0422f9fd6017c00a847d098607dc932964f215213bc9698e531fca0fa47f18025082619a46e08fef1d2611e43a09185279d07de206805f002a38447f28feb00aa0094ae787d31b463f9ca408e53040a021c6e0405f802a3454219805f00b608bc7f2847f1232115c1d5805509d60ed472990df125e00fc0fb80871efa00946e086771fae376c178c24501a90a1e1b78398847f4b247b0422f9fd6009448c8457075611247298fe721ba3704102c3f5039b0dcc23888b31d25017e2b786ed1a2a4b92012c015028e00946e09041032606d40128dc120823aec0a38105040900960128fe90826017a093c121023a042c2774025804a051c8a280251d76478402683d71b8207340a38015045e064c72a90b9024e06d20e6c025002a345475d814707ae478422d823f283d009601281cd045f41046e04025804a3f8c0a38015284108ae21b90aa839b3aec0128fe3030f01548794073a6a611ca012c147002a00941f483f901163702012ce53087a0e2c24881cd045608bc078843d01ca009411d97db094d00960a380251fc203c46e0805d087a0394aac849d10220bc40d480f101ca023c248897506d63fbc143884300e6062c0c38fed1e4a3d842c1817686d7270401642f1828e3704929823f83264102117c09d08be24d2115c1cd1b823f5c729822b087a1d44402881510ee3c7c11f8fef1fa618b47c48fe6845737040a391c91d06376c75d8053023a3aec0829040839b0734729405f828e017a0e6c147002a022c2058feb28523f920c4c76f02a103c6237846d1fde27047f6405f8116005675d80c5018e03244bf8e5301ea370401c80f100be3fb400a869d0d4626b407e8fe90182345408491e31ec20624115822f039a382c1b581f503de174c2f3823b1fc610f42538755073508be06280c7019225fc729808f01ea370401c80fb1fae03f47f4805f1fda11b44d68ddb1efa3a0c7fa82450e8609ec13a874f1fde3f4c739862d1fcd08ae07d8fd7018a031c064897f1ca603d46e089ad01fa3fa402980551bb63df47f18e83048a483425340f180be005435180fd1fd203c42a386f30ad208ac7298ebb01ea03ec7eb822f00a601546ed8f7d04e23f8c122843d146108be00a80f11d76042402f92e9024908ae02f801501e24ba475d810919e503c600a80c52f89017e07e8fe900be3f8c07880f51b825d6c3a0918523361fa477e8fe50a023c949648f611d76066e8f1852b0a8210647f3410da88a3d82078c0f500be3f8c07e8fe91b8203c47f280c9018a031c4bf8e53087a0432078c5012081017e07e8fe900be11bc235898f1fdd017e02f801501ea3704078904105e245c475d40f180be370400a89ad01920314063897f1ca63a4c3a0919b01e23c949648a731ec103c600a82f1021e465c0d681ab0945017e06480c701823f840778e5301ea26647eb827900be061c7b087a91d75017e6e08039011e00544d680df2466376c0e692bc802b182c07a8dc11fd6005407e8fe900be3f8c07890412852254a078c05f1fc6066c06080c9002a031c4cc8fd701ea37047f589ad01fa3fa47498d5f0e821d2c11f87e9102e3f4c9238fef0c5a3c147f3405f833603040648015018e26647eb80f51b8226b4078805f1abd06fe2348fe681e3066c06080c9002a031c4cc80f51b8203f47f48d1520823aec08285030a0213ec1bd8e0b01e23f920cdc0c10192005406389991fae03d46e0808f00ba15cc4d680fd1fd2037c2198437087e110421e8fe71fc60de4b7c8a391ec206fc7f7846f04f6066c74987411002210c3228643030e1bfa0cdc0f51b82030468a814720823aec02a819b020a0b3a0dfc433002a03f47f484371fce10f47f183792df214f406080c9018e26647eb80f51b82) (ReplayFast.packedGroup 6 0x184c52c88cf2f1e0d04114834b210902ee31087250c26170cbc78115234659d40d880bb11e20a946e985871c92163a0d8c5e7022a0c9435496530c5600fc1e685ad022a0c942f396530c5600fc2e186212116233c30f81d30c264ce48d19175036219aca1682b5210a4ef406c8af3045208e4a778317240506c608a85e70e4a468c05581b10cf1045631081152cb243fc3a941f78d9659aa0e6ca5114f22a446f69038837f2afc51481e51499066eab68aa903be2c7202fc9a900bd063627b842a830f1cac5b041258d524e6208fc4c716c9043635589b91c6e132c72c83a515ea02ea085d3850daa0c743ef887a82130ccc73d8f30820f07fc00040f19f1e45b480c8581264103a62b694f481cb0afc16b88d10f9902161fd83fd1f32428c7cf405f93ca077c4e9405b8ada0992023c5a105990096014802f1c2d005654983b916b1004e065819d022e00d2008c5b12c3d00261bc93f72151000675d8009000200444dc80151e4a04140048fe31fd6047c6e083fb0025004600a8f2500123f8c7f580010b3a00943a388291372047c6e083fb0a52002400a8f25000200447f289b90a020414a2a8e0304c900560088fe51a2a005401881090216011c7f4847f080e4352023c18d1b8200540838f6100123f8c01292ed2eb500560048fe31fd6005402383e907f60812023c7a91ec23fac000859d004a0054964876d21b220ac3a3852709ba03a4009c025030d00460008011001226e2008c0131ca600440238f24802304a400a80131ca6456c1e480091fc600040128d150a1e16042c5803f002216ac7b0822f1fd1004e00980010012027c6cd4013802a0f5472980131fd20f24000805f1e4a016c2d8808480bf004c7f48feb00123f8c1f68001004a047c6e08e930e824614b6085b11fd9016e7f580091fc60fb4000859d004a378c3fc90d910524b242948f6104ca041ca2a40139fd600247f183ed00021674235810d01ca3ce424d400980263fa40048fe51fd6103c6e083f500263fa42078dc11c66394c02a80251d261d043a3919b1052016c26e8125020a041c11f8f2480b73fac000859d004a149a009c0091fca3fac012801507e2004c40a91c900be3f9c02d8e531d2603a63c98dc080b711441ea401380123f9402d80f11fd60fc4235805500021674012818d1b8203a4009849b1ca610cc74983c50e8e20a42f382650a51063600a879281e33fac1f8846b06f253dc7f3805f102a03c40af8dc081e300042ce80e90026092c24d405f9fd60fc46b7405b9fca3fac1f8846b0002167400a805f06f2016c7f38f6d1ca60394115405f89d613747f28feb07e211ac000859d004a149c4128827230a2054b5d8fe728da160424396cf277e10cc72980e5093500260048dc1080a4372004c00100123fa425b90a300aa1d92004c0091ca600e47f580010b3a009402f8433086e3f9c8548ca308da16047f6405f804a3fac1fe8e930e96205c07080010b3a126c23784691fde3f9c04e87f301e23f5a004cfeb004a00541ea8e3308a210cc7f48fe708d2017c6e080e907fa004c40a88132392200c004807880bf015400a8405010d004e7198fe9002a0f547f580010b3a03a41fe843308a206fc24d40018026000400a805f089a0f5202fc18d1b820004209805e831b394c0c68fe300be00042038fe506da0fa40128e930e82461433491631fdd011e0828cf2802700540cd88631b823f9c000805f07d200942038fe50026013402390b903373f9c000805f07d2009400a8f25080e104c7f28dc1039a5aec72987f907aa436421992c9033621820c6c001081a017a009c1cd1ca500060c68fe31fd2017c02380131e4a000423584031fc9004e02a90b8800306347f18055008e004c7f28001030a07da125c4371ca5004e0c68fe30806017a000cfeb1fd2017c1f480250002004c3a08f41211a3702009d18523360f4400991c68013002420d419b9ec214ac8f1418d9fd2066c7f6846d1fd6167c012801504963c94143818d1ec2478c0c8852b036a15ec0af88351b824724bad42879fd2092c792805f004a4b2411790d91fca1d1cbad840b1b81092e00a8153032606d20cdcf41002a017c1c5824b1e4a3fa40128dc12eb61d048cd87e9033608fa125c8632ee908be4448efc821b0054219843d07aa394a02fc0471fd64d740868fe3045e37041fd805f12e2260428a897880bf3fac023935d021a3f8c1178dc107f6017c0618c1d0496287c1438a19067b0afc7ea911a850f011c9ae8feb049604347f1822f1b820fec02f80c3140a005409f8be1032a5acc56a833c849704347f18feb045e37041fd805f0186011c9ae8aeb007a2814012824b05a6257c09f8bed17c2313c1948cf328aa39dc79289e31ec225f471d8ddb22d1092e0078a7903c61ccc7be405f808e4d747f58d17050e017c2df8015132a456c7be824b1ca5017e0868fe31fd608bc6e083fb008e4d7450280250476017c50f836b0bd2176c67987031ca50dae7f5804726ba281468a81dd05a21efc3e5945518de04244af85db2a022864aa38c1c80bf04347f18feb045e37041fd803d008e4d745028025056a3f5c0a980e71e4a3ca403c805f0e8248847b04287940a5e6c88e94a3057a2fb450c42059cba3702086c10d008e5f42031c6270cee018a0fbd4911ec1061e7498cf31ca504360868fe5008e))) (q (ReplayFast.packedGroup 6 0x451497082708a234fb47b494a48a13041441d960a8a0709c40248e1a89eb13d408344ffa8ca4bd227dcffb1b8a0fec1fa8ff289df153c277979a89eb3774a33836889b3195406e870f051a19e2257cd850dae43ba24ac8bd13ce088410f8ea289133a646be821f1d3511be24a8df08837132c43f43d5857e447c18f93e50436156218ecb4b0c3e2d8c18e8b4107aa106a22ccb81272e45ca20dc39108350e5e1c98396883718ec21990250bc221443e482cb0d161a1c95d43d583c6292a18ec00f0c4a2d9a0c6ce6301d6038c6bb4097812e33cc0c683d4862b0b9418a42d79aea106a088c5bd0e51043608689d105ae08ac08889ff0dba187c4fc845913e218944f781b109110b5e0868625017627e424d810c82230444467822a82231574086811113e2189430c861f13de27ec4fc8ca50cfe4542088c10d0c3227ec38b86bb0ff618943258efb22a2187c4f7954b063a27e44e885730b7a10642ae89ed044627641a387e51082450c2898f0113e5043623789ef05ae21ec420811113e204344fc89fd01764304115446f821a18844fc42d785ae27fc19d89fc822304344fc85c3022227cc16b89ff13fa0cec237822b023e13644fa446f821a02ec4fc4111821a04ac4fc410d85ae27fc4fe833b10f6210443986dd114e56ac4ec800f140627cc2378e5913de043411581110a3e48a44fa446f888627c216bc9fd05ae27e423784ae89d738e473d85de895f47f44ec803f0d86229cbbd89f106422444a0742d793fa0b5c25780ab03ba133e43a910d2a4e0b2a257c8750da21b5435889fb0256185c4f9851913dd0b5e4fe82d7268627a216bc9fd05ae27d44a0822b095e27c4055855b099e224c4ec44cf8d86134c35490c911762504453803f03da0c5c30987190f225c9431080ad001512be16b87fb13e90b5e3f186c3114e0ccc257841905ae27b2257c9fd114e184c4fd86b10da221cc89d80bb0456154438c86df0a5627c405581dd091a276401f853b03d607b49b88317158a15c4253c2cb057a4e72251c5bd20e2078c49d449b893612762b58c64893727bc4e8848993e60e4c23bc56108e7078c16882f50a121f1a237c1e313a111a605a80aa88b318ec2ad8838889f21240f1977c8883148428d8ba8887f442437590f6887b189452b442b8236046453889ab09e9106e0c88638804b00740124419a6a2275a208c0cf0ba90f6e26783da881f1724482431186120c42204d7a51ec910164a0858c800f03cc003401181fa0042002c65b000907ee0fd8ede87a30a6c22c43b99372294a080c561020107ce0f99182876b0fa44ed43ab8b72208a1cdc55d048a091cad843998dd629aa1c1c1dd0b710dee01d852f17410db64c88b8a86d731e45b3434b8bce2f947104325a33a372c6f2925d08ed02bebcd80af17510c8671c803f0e32192c77d859908b2260c35742d79df6559c35742878cd2119212bc6a90e32192c0b795bb210a2d4422780b3261a59f2127c5c32c860e1c127424b8b8600841dd94ab1f6659f4985866101b610c211fc6c32dbd08e6bce896881f34f1c045969901f108ae1148625178208ac5de824b0452548430d8bbe84571884114c23f04525e6c5d4963329b508a61158b8f045208e45e08a5f04ae2efc35886cf10f61dcc14381dd01564314ace89f6850f08e45e0822904ae2efc358950484af184c1154229845208fe5e082398c3e08aa114cb8f0a4a27dc11c86cd045108e6115812b0156077426586a912861b2c09f97291e524e748649619057a111c16581310f920f8c43e9521177d08be26585e709dd08ae4a18bbd045e08e45e0800f047e27dc115963309ee1aac2b7801f005e0b14190813f2e525c641478dd7041a2adcba5422b84722f0436a887304562ef2125c873045708ac6e7423f971e08e45e08525047e2dfc36a887310fa1f9c43d877322760d248358a5e847f08e45e08b8f0a4a2ef4007822f0e4e092c56783190a762f0c19d8873103624bc11f424bab561f6c5e188731ba21b3c3588bbe847f2ea4bcd83930abd08e630c8b8f177a08bc52f8bbf10de08e2113c1e305461f6c11342398b7a183c5d4422f971e2ef45ce83910c76297c0f1883e84532f0459686b3045108ae0f18a5e84531edc5e04205862e1e7a0e9d0fd015501a62198068836315bc63241a98ad6223a093c3b10ad645bc0298126822b3da485183830bd103462e285e881771c9405d84b701a219e42b686a90dea5e3c332858e81a3034405d856d0d520d9c2e18725096e59d488840d18d5202ec2b687250dea170c12b96d48177170c35487250c26188405d85e914b204543658a8303525714842930d24ba5b345db972f0a221a944cb80d08353188430986a90cd206a4608803f079a16b401641a98b8602ec327864d0c42233c309811515063dd436585e914b25e3c35481a92e5e18b421885110d4a0e1c06e80d1158658b20d4c5c30bd25e3cb218389178d04562e180bb0bd2184c52c88cf0c3e188435481150b1e0c3c19c88b5045218dc8429643261a19a411d81b10c1a06a20d8c6690c261aa4779979d260a00b20d4c33917fa122208ac5c3017617a43098a59022a12bc26086692b8a421411e81a9045258c44cb41a98d52159445a9659024a42647b89492822b170c05d85e9022a15944a281251ee104562e187252cea06a42e180bb0bd2) (q (ReplayFast.packedGroup 6 0xc7601482c5007e08449b1896c842300a435097a504210c1e1d09172842300a416282c70422111c0fa421180520b144b64029860e0844014830ba6f206da183c029273a170c2e886cb007e132c355813f22e6103c12b83b303ea4d8c183421180524e742e185d122e652fc014917309961b2c01f86ab26c6084412b83b3060d08468998959273a170c313402984221b2c9ce85d10b9e00a42e1803f09961aac03993631c020c1c153ce37036d084601486cb273a170c01f84cb0d5601cc9b18307009a3882014d39d0b8617444ac86cb007e0504081802904221b2c19683b880534e742e1802884230c0c7aa8f80805305040188029005e132c10882571c1e3c643128204842305041638031003a00a401784cb0d561b2cb6489132666119a102c141058e00bc36582052fad040e12b821109ae00c400e8029054e43c4b7486ab0ade2bd408142a78d52084400e81410d963ca4b7f425782821b2c20196c8842300bc01480311c02050436596c908063dd458942018402080c71c867f277a5ac2101c2012f1e080cb3e867f0b86511c0598255049d080ebc780fd09d5080629d858f04ad071e37387c905a229940ef8ad283531ac4368887310f244ec42b860905950666076841482e316f411140c1818a031c06082b901e312b4059409f87be5b24434850c80c3333437a4047a1de364a020c0410c3e4d1418580612266027c6ff80470c3203c45478a47151a446c3e287bf109a05c4519863d18c105c66ff93452266291c5468a8f0b7a235c46986bd061627441a1823b007e2acc54486df2ad214bc1b884c90402080c3128a57072a0ad400b80e90f7a11041538eda81e3011c3128a5707262982023d133268a0c2c030809f13a2011c77b80f10a3610f2078cdff151a2674519803f01d2110421e4047a68a0c2c0309133013e37fc1c58619008e06640788a8f148e2a3488d85bd133a1f14519884d24da177422d892a81e30c2c4e880f102e106660cc88d882e32a5c524899d057e28d4805803f0a2e03a454a40f1898e040452040478c324d1418586bd07160184899809f1bfe011c1bb840307ce591470190e2808f05c428680f1098a011c3e3882109ce296a04fc6bd0d4e048420d84cb1cb225cc1db809f0bf25bfa030d345061627440d480610a4210f2030c6190c3e4d1435e830b22660184312809e80c31af43128061077a16dc77b4061813e45cc0e380a92dd24b3c030409f813e106a0d4c61f087244cc0d4831d1502446c3e2884d042106a63128723268a0c2c89981a902423e3c5238a7d151a0ef42db863b19a6528a21dc8df1da510e69a2830b13a21374090861f0c4a295c1de85b71985084630c861f0c4a2a8454f821114ad071e26595ff038e1432020c61900810f3e1e1805104e10c0670d827082e306640b8850e8083189402042d58bce015c6d281f0838f043c0e341d58d720c02030c0612c6d071e26b8031003a14f48b940a9899645cc28687010a15022e3ac81d5042901069a2830b22661a9c0208215042e00bc01980c701ae036c0a283e705aa143a044c0a9007e09a2020c6bd268a0c2c89986a7011601040448439079e57fc286810f038d0f3e26b9133268a0f3c9a2830b0d4e143c07782d4887344cc9a2830b0d7a106caeb852881134d141b0808884d70ad40f84089a2664d1418586bd2bae1a9c04486bd268a0c2c89986a704d60b561ae90a6838f2e7caff4089883612540628089028a135c0878b9e81131254001850d0d46132c0e382d5011227ba16ac4af01fa087c6c58d8d1b2650a46c841c78bce4c0a044c0fd0b99010635e9345061644cc04f80890081027e104812107ce59142658dcc80831af40209133268a027c0e380310a21071e9a29133079d027e18586a7013e051406c80e391c60f9a04fc0312271018600e80212c360512020c4fb22e6022c0308723268a44cc3538343013e0d4c1b085cb092a12bc13c821f1b2635ec16a818b0082013c9d9891f243208ec96b8ab31b0615b40e3844116822cf488c8b3e808349746c78d8b0006038c02084390876220c7b4845f1b220fdc59d443b8476466421d84751b2219a46cb409f89f649740459345061644cc1b0849503ba0b443e38789013e14247b4861f0699027e04f804f276606042a7926c8a13337c22f89ea89f71af49a2830b22661a9c7428377019e036424584fb0a12051428584cb041614a61b084948a13135c285810f0ca6518a27dc86500aa119a045c6bd268a0c2c353808b0a52428c1bb84fb0a125bf227dd34506165a648998d811d8a3b0c1fe84fa8a534d1418596990d7a44cc20d8d811d8a3afc1fa84fb93de05247458361079e12542f3946281171af49a2830b2266022c29484fb13de106c6c08ec50a5a0524745819304d603f457d441b88360482296c6bd268a0c2c89986a71d7a3b147618ebf2852000c1ae826b01de429a294d7b5278e4e5c98390471d72000c29482451d45022e296808981160224064878c8a5b49742a089ef0a8e3da41f3964501b214b409092cb2dbd14b675e8d811d8a3b0c7608ec70292167c7458b69033214b474c4547806208246c08ec502920f3c74545419b963da41048ebd1b020fec762453d9dca178c489448589a61214b2a452f857e1ae43e588532ad20b6c2fa84c502524532294cec300063afc7168ebc8a4f) (ReplayFast.packedGroup 6 0x2372039c1df0546023c04987b10499001e4aa861f000e07940ef88dc800f25541258619011a07c44aa8095011e024c4a680071c8a393499c8e430c5a39442f78e4b0c4a4972003c08d03e204e40b98091012a05f400382d71ebd001e0468737000e01ca0bec62512a901ce04780931b5649740398e23172104e636d8954811b25540d48139011a25540d487170d76081c0b9817d127206644d38963096222c20bec95503521c5c3d58207127202440478f1503321e14a508916811b02341038557127902364aa81a90d76081c0468091012a072c2b584830ae605f44198533127905f63c5817c8397024404a817d0f0220b40e585351271072e103893c8353072c0d4822a8333024404a8198835302ec103893d12aa1c8410389af0d4e024404a808f047e092401f86f50ad606a44cd42498aae0244047925522f108fe12488330f1600fc048808f1e2a08fa124c091012a14d401f823f92aa1c8435386f501d215ac4c441cb840e3e740e58780840f08fc10390731f3908fe12489410455081e11f820712b9092611f895c840f250411589550272255438b86bb02e6249c48489390962081a11fc23f0dba15747ce878b049224cc8bc89470497187c4aa4249807e25542b49244847f25540b985bb045508e671282118c3e259a0ebc1d72cc5081e3d588a4839f068c5e741cb927a20b4048809520a625720c6c091031906ce047809304a106a629a88330f163c520ccc53510661e2c0c6c08f1e2905ce020895482ab09940ee867d188218ec8c94019856a50f400c8a3e828b1aac5028d48821f0ca457240cb920200340659171021e132c04d812f0a1e56542768f2b07b24382087c09b01964374087802b001a132c4dc8f4b036e046c0b0926509de05540078b91028a4c3c4da851f186505567db8bf102e606340aa8b452a4a2f520c6cb67134630da0b9cb751346310a0aac1550aea225ca928b6082ab05545a6863b14e9055644c89a317b905168548deb02aa143c8748086825f0ddcac940cba6f2026c265917302e6032c795818281974de4795800d061e45cc04d96e909960034087937902e606340a292cf0aee3d2c7348e7f1f16032c0978912831b03640c981838a1e43b42854173832e486c01593790b36122c0068c4d23b63ba404d91732c3e132c27897b302e60f0402b804b04ca06cc45c417386fa18c2087c3d7021d04be1bb8ecb1171043e70c917280571aac006812f00471aac00682390272026c01f871d125a24bcb9284310c5e008c125862680471aac0068239125a00fc38e9725125e10c47fe8173007e008c38a871d125e5c94015892d086200d40c1860709961aaca2d97f7021e08fa0c1c2b3210a07d413880f3016505ce01f80230e2a04e4361800d09321c12011c01b004504e6355800d008204ba065c03f0042527c098409d856a2af204dc03f0d56026c809813901960ecc1d08e590ace060c0b9809d0069060e04d80cb1cb209220b9c02f01960ec41d981f48273032c1d983b1007e05ca08bd21d04e1026e01f82a5013606da065c62122e6032c04d888a8197026c4dc81b7056a00fc72c917307ae09c204dc09b24ca45cc72c803f00561884943894902620f741ed95cb01960abc15b8983027a081c28740cb813645cc72c92650056188401f9287129204c4ae583dd1dae032c316826d1f8e4b4c0cc40cb8136188476b86eb0996367c01f85fb060100ae019809c804700acbc780228137060c2b3856b001a026c06580cf2f4a4d442cd869926765b7a04dc3a10996367c72c81830ace027401a813909da15ac04d800d0d563cac9de812f022e18c47a48fd8822f42fcbe58116813b174404e418387420ec401f86ab0dea4a1c7ff8667175905ce015802281370e842658d9f1cb200fc3558e19013644241b38119242209b413881cb0069026e0d581a51cb238641d083b10996367c01f856709da05cc9b1809a82e707d40e7809d846a096204dc03f169e513406e8173006a0f7c09c96870a19025e15a8bb080ab01540144073915e38341fc8a128053040c08e402383ea4d8a006c029058a0b1c00682110046027401a837f2e520472011c0290d420b14163800d0422132c31b809b006a008c1bb97270239008e1088029058a0b1c3508637013600d43188641001a0a4415e86cb05a6132c35589b90712572c1e483e3060e051c09f971908560e642b9945b0f56025c0ee825504ba01cc7ad82030cd20be4aea83052cde060c18e8dcb1bca09dc0c681a91746180c192916b004506a6ac187c110e61b540d4851f18f50c763cb8b9480e71b2c0394097860e00a435086370136084416282c7006a1b2c006842b2e3226e4318803f0c963ba404b857e860f00a4163800d04220472148c2910c6e026c01a84f704110a4604e842684230034029804d023638dc71081b6801b00a416382c50d421b2c01f821105221a1442597252b0e0034a844291860e00a410886a109960a44854917307665c448ba430784220c1c02b9172860f0844183805122e5096631982590c6d0c1e2658211052200a4132832d007e2d3c138917300361b2c26583b300962e5494d850d02860b844bd8eca842300a416282c7007e08449b18035063a0ddcb949379060e06da196c6cb099658ac21f430780520b14163803f04224d8c01a831d137e0c1c2c2913311f9))))) (q (q (q (ReplayFast.packedGroup 6 0x1609c80f10e4a1b5419d861b2e22172432488cb05ae282c09f82df05f2121425b8e03000a0baa17cca17119619242e497110e4a5c9c83690a907ca12dc175d1e72cea266216fc4d506fe5c9a16bc6ab099615ac9bc8e3715ea2384104429d81e204e436a86d10d620cec2c58143034e24fc28783e1144d094636886b10daa0cec60d851923fa316c0068b1e8273233c078c0f10a7603c436a833b02720b5c00682df053a094426d89ef0a46305216fc2d70da21ac419d83e90c360b7a078c6d50da219ec19d80f10272003416b812b08d20774175851f163230e4ac484cf09190bae07882d70da21ac419d82df01e204e416b846903ba04ac00686d10cf60cec30b880b18024144267848d15dd0b7e3108c1a85af04e400686d50da21ac419d82b30a3e0b5c30d8b1f23fa320216bcb9123fa2bba159cc7723fa2c6214ec9bd0a3e261a09cc6d50da21ac419d86cd183a186c81740f18daa1b443588333040239ec09c80f117521464061861b18e626dc8fe84eb095a2c5415b80b281e339ec71c820106661b5436886b10676145428f8f2f0c36267c14e898301e10a763668c7f23fa2c0a09cc00d04021b4435684cb049a1c6418d813885233de42b684b71c0644a41d34251860a217c234424d8d564324af4911309e5092e35483fe800f001c3af4249800e1cc2120c0070f3508fe00392328423001c3ab41fb800e49d200bc007002d05de003872e805338dc01441358176189a037c2b500de2684a5284b3157902162e9821103e21864a6c8a5d010a1bdc02082112cda45ecb2f818d026a19c438b86bb09b203dc4074135810a0844020965f0dee063409a83e90e2e0d5c1f3803300422b64a3f8f8703f636f209ac0850082084437b818d07d21c5c35d85d30c3219ac33b81f12cda597c8bd84d901ee0e741f3925d0269021610894d9010a05dc31e888682ef05dc37b8211047e28d4a6c85d303e206341f490b30612278403a83971b7a116457e423f8dee0634859830913c214844678b0882ef1bdc1088a3529b2174c0f880850b7a063430c8b11157641dc35c817703fe21542fa83f51f0d021630c804104221bdc0c685d317d22c340f281f11532089c151806d1f42021414e423985be4e7a108c6bb26a208443258efb0346552a108c2111c721aec4c186af13061c5c35d86a7018e195c26c9115052600fc9f8826c8423233c10840e39c72354c0719630842300ac01f85712489081e0208e2a83f343dc020830c83671efc370852e831b2eec0c681b283d34d440608714836706cc06181cb8c4a2ee20d9c62103f230320c6c18d171a06a43108bb48353110c5cd418d8352030c72c8bb5031a05f20d4c62117190666aa18b2a82fb05f45d3418d83c629720bfc991151105f64c882d1045a46ba0bbc1ff20ee078c42e41738c5a117a08bc2e90481024e08b8d6a8123120439c408f99b6322c0a48cc4811b1b745744073a1b625f2003c007011a21cc36886b1129a184c0498007011a21cc03986d10cfa0cec0478091138a0bac47340918126001c046887301221b44358894d0daa57d48fe89b30a2a148c28f899b116e256c0614093800e023443980910da21ac44a686d50676024c0b989032bea23ec28a85230a3e23e4450895b11e905ce0bb8007011a21cc36886b1129a57d40b9861b018505de003808d10e6024436886b1129a1b5419d800d134a14644c24093800e0234439833b01262574003808d10e61b44358894d0c2e001c046887301221b44358894d02ee1b5400695f512de14544bb4177800e023443986d10d62253432c876302e7001c048808d10e61b5428f8519012b00345d44093800e023443986d10d62253419d89032bea185c47d908f11e902460468873000e4484484408d811a02446e781dd012602d44a340938126373a046c091227624cc04688eb012a550c0068908812b001c0ee80ab128e024e0f188c8811b1ebc003808f01263894046894703ba11a2046c08f01265efa012c177004a07a2039c92700e6001c046800f067614ec4ae408d928e01cc00386132a422532039c92710e601cc0468091083a251c3d7808f012605ca048c9390f060632046c873011a21cc417817f03ba44ec0488095033214ec4a3817d054a24f44ae905304550666003800f2a8624720bfc08d128e1c9c0bf408d905e024404a808d127105fe003813902fb1ebc0478093063205ce71288ea827324bc132407390e620bc3c18091012a023c0398727017608ac0b983190a762574829893d2e4a04e20b9d13b11d60d7c46441399e2a24e2039c5c300e5023629a893c80e744ec3c180070122023c48495431e2a07740e98938800f001c0b9807312ca25540038173119a023447780bb027218644b3894d03661ed4a344073800e05cc46680731152023447789550122023c2ae817f0f0a1e1c3b887b3027206cc4b38623120e258209cc00702e6023447789550c7a0842039c00702e6233400381730272243404688ef12aa023c04995b70f8a1ecc11c4007800e02344aa807311f63e743c2877102fa228445f89070c4a23d20bec08d000e22fc046800712aa1c7c0be87ab11d105f6046800700e623ec7ce8785221a2554838861f11fd01ce003808d017623fc048808f02f21e14886947105a1001e048808f02f21e148868073000e230c4aa95450c3e) (q (ReplayFast.packedGroup 6 0x1ac1148b7680d704d430f8b9102e20a4c0358a5702d620e401f863b01d22e220b5c343026a187c5c8871f0d6a05c4149803f036e1eac16581350d4e01ac48788390c762cec074892f03862d0459e8b3f140615d43f0883d112a169429883490df605ac1244171826a187c061829317220abc0358a5702e22bbc2de8343026a20e40f181f1129612d438f82cb156a0b5c16a82ab1d6e0bd40db86690716366c2b690d685af078c46d42d58c8204d438f829f0cf2479c2488ae705aa1be42d28dcf10790b566e792c4859707fc19e42af84520a4c0358ad7055e2e440b88a56855f187c09a42ab8f5604d2149c6e5026a187c5c8889b14ad0a1e30c81348453010409ac22917222e540078229172a0a1c002887500d60a4c3f582ab172218ec5c484b711ca2e543928135070219247c9967b04c90aae5638b95001a0aaa149cb9517225e5c52b4287a3fa2e42114cb9500d60a1c0028875052602ec1148e6d091a2e22114c23b008e2e541578f71017608a426682aa84532e5400288732276295ca68868d0b862e5c1148b6517190abe05d85c3172a074c155c36d04510a4e0158ac6850f170c5ca8b25050e0a4c5ca80bb00562b9c4c88ae285272e5459286b31392295a143d0a503a5030e02380c28217042c0b786c3008e0a1c1498b7b18a61ac44908fca8527233c4c8822a850f233c115899104cf003c494800484bf1b34165976f0f9228649ac410b808e233c30d80c301e205bc361825f17522dec38c810a84bf233c30d80c301e25e6ca6d42038cbe2242078c51901e1005ea01801683db249437084a282df07b4005816e83db05540b741eb8d661ac4adf90c7168507a688185a282df07a40b741cdaaea0f3a0b7d097039a07ac9cf832f0d8205bc44f41eb839a425c44e86510d821c743318172839b374484b41738e3a1c3c3b589c282df164c361864b29cd043e5289525155e011e0aa802b808e00ac2f38621001602ec087816f0746095411980b32b9e080c19b410f8162011c30f800b0056179c2f281eb03da077431086a9021e2e8c5ca8b85179a05cc41e884522761f9c1658347057a384c5e94173892e304c85e8513177249945d7410f8162184c01581eb008e17940f681dd0c42018c43d884110e644ec354976f05960af47098b2521822c9a058c0bb0455018e0029028808f018c023864f270d018e01585e70d52018c12a825d00ce421404e8673046102765a8867880cf19a40b9406380561794354863305ce19ac5b6845304d9011e01585e70bca1bcc84c8267050e18ca015c04700561aa401f8e2f2cfa19ac33a912f2109011e01586210d52170cb3e90fd08b6114412f8b6d210900ae01f86130056188405d800b036e04fc03186a90b8659f437a91750d1e011a031c02b0c421bb4333867504e200348ab967c808f00349cd85708057187c005830f0176184c31080472cfa00acbdc93ad1c5d011e99c8707042e519c826965c8057188405d80ab0c3e184cb3e80b100020dac031838b008e1c641ab802b0cee38ba015c02b0399018e0008bc903fe018c5a28b4d092e11ba023c0ab0176187cac6861306d618840058a5714a229bcb1e8aaf11320c7c2ba80670e6a144c01f8e2f085a2a4200cd4c90009002e023801900160c6405d86a9202600342b84047856a011ca1e809d255602943168e210bce117a04ec7270d520c6437a801906b6027415a8047287a0a4c00580bb021e0d2c0e285c7060a3d2486d87d5252206d4a058d64813b0ad4023864d2879011e15a87270cd2011c04e951b2109027631080bb23b9011e334872706321aa45a8908480330064a52861f0176188439383190d521bd404e827f008d0a766cb8d890df2365204ec7270d520c6437a8019294a188414980bb210a45645ef40198c3e0a741498019052a02ec005835301390a761498019052a07140ca834083234eb4710409d86260d6c13f8f49034a0aba00cc2b517620c6415a826d0e4e1aa437a845305cd002e31087270d520c640e1809d0322006439386a906321bd420e861f056a0d6c05d864d12ae048400540198d52006414e82dd14d10a760c884d3052600647c187270d520c6437a83d11d0e18b42a641918e4e0c6435480bb294a1bd407e804797be421200cc72706321aa40e180bb012e188400c82950fa6529200cc6210e4e0c6435481c3012e071415a80bb053a50f400c8595032218b4bd04019856a02ec20e872706321aa40e181c50c420a7404b86132672187c37a834304760b5c2c88539003225fc06f827f035603d42e18e2105aa0b4c502812127360b840238dcb224e37946d0828305561eec8d487691d41011e090804685af0ad405d872706321aa40e181c50c420a74a1e861f09a6025c1ad82af04fe18b429f9390855f0d64b2080dc853b573c07e801125ce59e40da42938cfe0d6c38a802b01761aa487389370ae1094639383190d52099471086f508b659f205ec63f0179088eadb928d2411011e0238a5681a30ea40684155ad620e1c325816f0e321b0c1d182012da60a4c20c8f66824b15b40924139800a21cc42d949d201d03c628f8ba8800b04e407880bb0da21ac433d86d5067600146408251053a088c72c8154844722041f4818d09761ac44e580bb19021c9433d867d144e316c2a981550ada246c0d6867909562ab41578223163d) (ReplayFast.packedGroup 6 0x1aac07e843308c612dc09e925d089a17ac3028cbf1a46087c0e08d0d03e208ec06a814700e504f603583f91ac603f43348d6904f610cc35486a71ac20dbc31385eb100d03f60088006804f01ac35486ab01fa009a08bc06b0d521aac013c3bd004d03f603580271ab61aa43558b130dde118c03583f3000e1bbc34886951ac612dc22480fd0a1a3d5c84f40fd8cd2001c240869102e604249e940078d221a540038506804f10841fd83f51aa1001e0cf814502a601ac07e8117004e1aa435580070b3a12dc26083bd02ea0fec34886950a1604f466841758cd2039c02e86910d2a35a413d847b0a16056c18a8d4f031e1be413181fa800f067c013811702a605d433480fd028a11fc00386a90d4e400a003c06b0d221a9c355869507ce142c2f58605000e0fec502815719a1001e073805d0d4e35546918d69007a001c6a782e506260c3c0a3834321d505d60a981230d521bc4355837721e255d40e68cc702ea336a0cfc15300d6045c013849102461aa437886ab1a720fd41428d33077a0ddc1059777096e07340ba41459ace048c69d815300d6045c01386a90d560fec1fa8d571aba0ef422b847f04165b0c21984b71982343c0ac814482a71a4434a8507080e009a09ec6ab02ae048207ec027022e054c09e81231a5a1aa43558d4901fa01ac1fd83f51a82350c1de847f041610cc25b81c32d8633fc6ed814588820bc207ec19301fa12ec11f81ba827b04f411f84bb024603f437886e906d2067c0da413d8d521a9c355806b047e051425b83bd027a352211fc6ef0de21ba4135407781ce01da09ec3fb1a81045e34886950a16009c08b8ca10246324c37886a70d56322c08295d325ea321c1388c8f048a277c1da84bb00d5045e1498c94804f045c0138ca0822f009c09186e90cf21a4434a977902a604f46b182af02461a9c0358279080634e46b38d491aaa11b41898117007a0b94691823f1a9d09e634886950a0d08fe0c78279043e08fa158c1231a32087c697413d804e358c0a9813f267604f401386910d2a0ac4035850727a606ac60742b182461ba433c80270d221a54157c3f91aaa02e428342ab8246331c665837b199108860918d37192603fc69a41538d221a5428541138bfa189a03ec1230225009e3488695004e04a42854027824601f4013977901d6324a03ecceb19b2041435581532c2201f20a9c1571a8d01f609186ef0d521bc435386ab25ea574c6a38d0908ca09c418b807d0d6d009e3558027191a322c0a98120804f0aac11088152392473401382af02c2056c66242af8dde1bc43748ce504d7054c030402787fa01ac09186910d561a542858507004e34b4666975d020a4bd401e829119fd009e09183fd0dd219e43538313022e0b4c013826b19961804664402787fa01ac0ac80270fb10aae09183fd0dd219e434886a70d561a5469d8cef0556352c2838313022e0b4c0a08cdd1a4a4bd41bd8d0e8557352c0ab8cdc8527055c64542218b3e11b435486ab0942127c1f483fd07ee10ccba74027807200ec6638027195105661498159191e087c67c415984420562149c123192633f410e8d12852308844e64287824633f407386a70eb601e467c8147029233fc18982e919c1009e0b08026850b048c64983fb1a610a0e66481c1000505d603586ab01e25d52096cd3d024634c46998cfd02ea344a070c12301ce03846584043825a32640218c8e84d71aa4355815709fd092635486ab080249f20e1cd4108ae32d2096c03d0076340a091c1c3025a1a5c124869102460d8417d4123825a070c1a88123027e1aac0908ccc8247092409681c302461a4434b82ff06a25d2a124c1230d2a18145e8812d03861aa4174824904d633fa124c12d05d209240a381c30d521a9c14182b5028a1adc14883448507186c0914249825a092409f810c8493048c302869517a108a61b08355234d04b60e183610246186c03586a9025a07c435386ab19fe1adc0078b710a3235220b8cbd3001e33b2091c17101ee048c09686ef0d521a4435386950cee37e4335862703e2102c2868863199a05743b3831708ca0d145e486b72ae5085e35b8cc682e305c40e1c12d01f61a4cb3282ba82e31a4c15c81712f4a1c520b8c6a702e21aa409681f10d56070c35b9552838704b435481f10562070c9938cfe838704b4091817103861aa40cd958102e20b4c0918217049200041958228849304b4354805f0a3a0b4c09186910d2e0d4418181431a4608a609686a900be14741a28343043a08a4ac18867031e0a0ca2791610f3108a610e803b050a4cd43ce91890ffa1d0437786a90d4e19dc313892307d225d49918f8d07be356210bc12d05624c9c64a41c38d4e1aa40f886ab0626325467f80010d6e06fc02f821d001e3f1454641718d521a9c31386a9025a070c0f8817126b60ae438a82b102460a7c35381af0cd6085c5e486b719f25ddc6888d0d06d617bc2cf8d051a1e0f7c4cc4217801e2dcc35486d110e644eca8541c382e2048c096829f0cee1aa435386ab03e20c3cbef80011a8e33fc35b81bf0076087456e93d302161f649f2819a82e3048c09686970ef248fa091c28b025a085c109801f005e4c9c34b86ab199a048c3bc90ae82d708ccb32826c826b253ca8995a480d701ac1438b9281d30afc18f81e30f85030e2f584f480d701ac0618b9680d7))) (q (ReplayFast.packedGroup 6 0xfac6a0403d800e1bbc35486ab00960ef41e18379275a118201cc0070172102c6a0802787ee01aa003c1230dd21aac0038027007a010c0d180390976161c33c8415053638d4724891b197900e600380430346009c09186930dd200e433c8481097e265c3194039800e010c0d1803900f2048c377848f00e61c2c14d92a90c5a0d04b1682d30686013464a8d2d000246cc693404d86a6010e02180790d2e1a9c03b81f7009901de09180431a5e01e468c8277192e039c158802707d21aa43558343055a1eec8e48dc900fe34040a384ff199d010e03b83850cd2010a03bc0270de200f409186a90dd21aac03b84bb24e219e420a8e3500f607c41a697dd00ae1d8405280be80f701dc03c815900fa06bc03d407d8d2e01e435381f7169101ee03c802707d2048c37886e90d4e1aac1b4831302420b4c1558c8a80ef009c01c803d0d261a4403c800702461bbc35486970de21ba4353869500ee0c0cb3597270342050403d91910966248c1d7839f0cf200d424792a92ec618b43b081da80f7048c37480070342009c01c803d0dde1aa434986ab2f4a5b34954859b085e01ec03e97dd082a12fc4be8233081101f609186f104e21384134407b80f21aa435386ab03e20d1435b8159021a2a8c68640778de200f409186910dd21a9c34a807b06d20c4c029c15b0a19010e09180b28073001c01c803d0d221a5450740398086009c01c803d0829010e013803900a6010c03c815901a6001c04c803d07d2048c25f84b3012219a413980771e5a08ecb6b812c80ef01e40ac803d004e0fa409180e101fa20246998d0501e632e2029c02724f6034c03c83e902461aa4378921903e21d8411d803700a601f48198cc88073009c93d840d0dde1aa4355808f02461ba4013840d0cf21904069807902b200f41f480070ae600e46998d1d1a0a09dc01d96d7047601da01cc123004e1034003819d24f61ba433c8295091e034cbbc897f00f2056401383e901fa202401c803b195103f603c8159004e0fa40918d351a3e341c65d8277007603ce12296d681a7001c0ce8099007a009c1f486a90d261aac64d8c9d08e20dcc31880bf01be12fc64f97e3086610dc21a8c87193201441e280ad1915023e1a6921908c25f7203ec123199501e60138079097e001c240803d0d261a4434a850d0342393c204407b8d521a9c0b84079807a009c1f480070ae6048c35486f10dd21aac33c861b252619046019069267209a400f803300ee323c6848cfd1a0a4c7467d8cff00ba11ac13a82e905c63384680818b110a08448dd8433078a3bf468140778d521a9c3558078807b009c003857302461aa437886e90d4e1aac01e861b080e19e4320807725264ce4647826900f31adc085807a80ef048c3748027080e19e40038693032e01dc38597a5017e01e40d5962c80f300f4bea8353192901de00386910d2e49dc01e81230de21ba435397df06d25f94189403d804e101c01e40738e160a6c0e7404d861e34fa01ec027080601346aa8d63007a01cc686807d01fe03cc6b04073824634e4013861b07d21aa437481f10e8a08ec8198d22809b009c20186a90d56013401e80430e663342026c0270246100c30d97790dd2013435486ab00ee1d048cd807303e251943a2823b01a65154091808f199633641938cc880e701cc03c80f382461ba433c8641000e15cc35486f10d4e192c31682690d6e01eeac1819a80f301cc0268007198e33840a492c92e8e33c203bc02707d2048c35486ab00f2051c0a4808f19c613fc148828680e7048c37486790c82009c201804d0dde117407e80770246009cbbc83e90d521aac0398815239203cc03c807b028e023c27f815881e703cc02140fd804e001c2b986ef0d4e1aacbcd88810fae155203bc0270c361a4c99c863680e7048c013977907d21aa403981f1047603cc0698077004e0fa40918d37026e34d2069c02707d2048c06940f38dde117409186a90de200dc01e876107ae3342069cd312066346a03bd0331a3e04dc690407382465de4021815900ee0884039802707d2056403d87490f7a1d048c4919b19d2341c68f814925920dec2ec8e8121d633d41698d291a9a0d0c94a4077804e0fa409197790086056403d8741231234c46428d1b1a06339c13b90331d020524069807680e7009c1f481232ef2056403d874b102e1d048c486a90d4e088409b8d211a1233ac13b90331d020dec0a4807704765d6435b404d8a02001a013c0f3009a009c035807307ea0ff408b84b71ab103ce013806b00e6013407985b1000d03ce09186e901e50136013806b00e60fd400381230d221ba434a813d0a1a0134079c67901725da2026c691004e1aac3538695000e01ac03983f5027a14343548aeb07f605141de84a519a203cc4ce85bf009a03f20a2c02700d601cc34886ab0d2a001c1fa813d0a1a12041fd8123028a33446658457245e082cb6185eb0506331a0a2c02700d601cc00383f5027a0fec34886ab0d4e1a5428686a915d628144ce85bf009a09240b08d40827b1aac3538a050a0233540ab8d4280e701cc00385b1004e322c64a86a70d56058450240fd82461aa43788dd4809b048c378804d296501ce013806b02461ba433c8c9f07e20fdc64d80b91931009e65086a90d56009c0398d5506ee43c466d4073824634e4013806b07f2358c00386ef0d52) (q (ReplayFast.packedGroup 6 0x49e2b3812682cb3b3401a4159807e15c403d414f829e56bcad8415380fe07d20a8cdff0195053e3728a4303021e143c4910d0fca0b441cd8348829316b403e802d294905160ee83aa828300fc03d41338b7600a204ec133082a01aa003c00701390096003802481c7001c071413d800e22aa09cc00711c504de0038398825b001c5104127800e2382092c0072025048e0038542823f001ca074117800e416a082c00705e503fe0038e9c81fb001c70540f5800e0aa2079c0070799039e003866e81c3001cb7d40d3800e5b1205fc0070f4902de00396188157001c9cd4099800e0d8a04ac0070e75024600393b8811f001c1b34085800e4b9203fc007219101f600385ae80f7001c37a4079800e1a92039d53f294606fa038d56316e1004e003802f2c321ffc00990be80d315a40144061809600ac025861300e259f403081dd00d602ec07881eb0d9e21cc89d80af00d226440394069809601840348071016e00a403580bb01e2184c0f586cf0b86047c025861300e2018403480b7005201ac05d80f103d61b3c43d884124522ea2039c10b00f901c6035804b017601840788613021607ac3678873103644ec1c580710052505c039807903be01ec03ed54316b101ee025806100d602ec07885c30c2607ac367838b00e221cc40d8029282e2ea4039807903be2d94346825e80f352bc55c40738052505ca578a4680e3012c2c480698096018405583c7009602ac0158069242e012430988831de602ec03581330fa64c2a034c04b2b8a19a40358613015600ac4418ef30c1a04ca030c04b00d6018430985c303a6220c2f38ef300d201c49d3921724ca0962038c5e71106170c4258259242e01240998669097a4212034c04b0b86074c2f3891880c300ac025c00f118d010e39288f0807b192ca094029809600a44678bba8053012c05d8043007a31a401495db0c322a5c0388072807b012c01e80290086018454d95db010a29242cb94a322da06c4822406180c2010c5dc406183c601cc01e80290096576c042861917761b740308b5f2a5a447c83f8f7680c3012c01495db007a128c595403d8052012c01e806900c2576c03c807b0c7a2f9c5ae8223152d01ee0348079009600a403095db007a2c2c55d8adb010a18645dd8b0d059628d203cc0690c3e0186021804b161e18f4030407196ba0b2c6334069808600f40348beb00fa001c01e804b0c7601e45ed4069800e010c025806900e231a431d8079185d01a630f806880f300fc1544069809601a401495db00f201ec30c8c6716be18ec1ea907f185901ee025807b00d101e6025806900f201ee003804b0052576c54b8a490c7629fc16482a880f300a402595db05962caa034c405177500a6014810c809b0e4c0354043809a010c0388bb5000a21cc0858bbb0dba01ea026c04d001e001443987db00962404566404d809602ec5da40298096051c014806b00d201e472c826503ba049c00c804c80f301fc025807900d101fe034800f005206340028873227601ac1b282d1299a07741328e59151101f630f8be680d300a40e5806a80c302ec634402980960184480802900d201c4634803d17d62c3c54d8075044d01c605d804a80d3012c2ce822d0a4a01c403f9505270a484c36794af26f60774439887b05820b0c034878322761dcc835814d2836062c03e817880ff012c01e80bb17cd01c6292800f000a21cc43d88490f0644ec3ed8dcf0ee65e24b9681dd03ce01a40a78151029a01c403f8177071a1b940c0817b014606143bb874c80ff1d443bd887702f206140b64079817601e203ed2dd02d901ee5018ba680f30d946234029809601842b58721028e01e401481f880f3012c9bc8061828e04841f48a5d00ea018428d8ba680c3575c6c9402980523b5a025c079021a08ac025806100f601ac52e81e32bb2241a03dc625009501e6025806100961c7c3d5807922761f840258085177601cc4a78b2a80f3446c0cc81e3149101ce01e8b7c809708ac5dc804b009a2ed44c891fd174e0034566404b808e170c5dd8991174e18840e9806b03ba147c3d6908710e62cac89d84a6807b00f4115804b00822ee40b78bbb017601ea025c041177201cc02581a880e701e45da404b809641fc039407980822ee4025812504ca07743ca817c809700f40258041177200140b78bbb0dba21cc0058c5f14060252039c007063200f40208bb902de2eecac18641001652942d78c5f299a2a5201ec079009616740208bb902de01cc132856326ca04e4127803c80e701cc03c804b00822ee40b78bbb05ee01dc03dcacd2b562ed203bd78f00ed01ce03c8041177205f40bf81df00e501e60258041177200340be81dd04a22ed40f1817e80ef3dd42e184cb0ade1b8c2bc407393222bf2030c61f17690136007934316b9012e0208bb900874d0c595403da2ee0d3c31e8af0807302ec5164007800e00e4021803d000e4374666404382461ba480b4039800e00e49398043009600e400386910d2a102c8c7800702461aa437886a70d5645140908271042d012e01c800702ca03d409186ef0d521bc435380430a4e4514a108317068a104c2324043807200f61508006807300e400386910d561a54205803d0a1a333408296e2807b001c20586ef0d221bc437486952516018201cc6691a8e00f46a180391a9100f66a3806b007a) (ReplayFast.packedGroup 6 0x3a5433c40618632002c030819080af19e4089809c8047003418c82a5083a00dc15a800b0e4e015c01186790c4e17f4a2d806e804700dc18c872700ae008c033406f89965392033d0e522b224bc261405786321c9c49781c5006e0c4c0b081ab083a0c640058727012e5b9403d862700ae38845f284f30d361a7c3248611094a529202bc00b0e4e19240479710806f015c01b80a30466019c06c861b0632049415a872700de07147148149034a065c0c980a50cf23c8c18985270c5a502c2a681a71cb2048424a8062814b00dc051823300ce064c0cb949a80df00dc051823300ce036418c835b00dd015e02b835b0661019e1ad871080af002c30d8319024a153c0ee80c10e4e0ad4051825d00ae019c0ca80a50009019e25980670cf102960be85bd014a5442060c0a304ba002c6d240a58c76027a051c037063204941ad82b5001609b41348fc7009e114ca32873e806f029404b80c7018a030401b834104fd00de00580ef1c4206ac445800b056a0c64092872701da12fc30d80c1014a19e499c81a101de3884a3287531b4a015c01b81ab021a0b4c0be862d01be001411d81a7083a3fc466f80a302e2012c0f98751140612248d4876f0ed205320d3c09b0ae103b6076850283430ad4393867906b61992052c2b50e4e12fc33c800b2556029403383af1b4900160028bc48073001401c4187800a061a087c005021d067e00281c6833b00145ec4199800a11120cac0051791063e00286b6831b0014b1e418b800a462a0c2c005230106060028fdc82ff00148ae417d800a2eca0bdc005118105e6002872c82ef00145e94175800a2e120b8c005184905be0028b4c82cf001457c412d800a2ce2093c00516ad045e0028aae8217001458240f3800a2c5a078c00515bd03ae0028b2081af00145b340cf800a310a058c005179902be0028b748157001462e409f800a2e8a049c00515a502260028b32810700145d74077800a2b02031c00514c9012e0028a848063001451e4019800a29ba009c0051521003e01980310a91001600c804b000a21cc89d800f013e0992007c013001a00fc0078bab132203d41154061a75a1e8c04940258aea022200cc02b0027018400981df004a042c04194c900c5004e0128019001e2c04b6c851d00262792012c01903e2099472c86cd0106189a00cc061004a077c00c402580ee09940ee80198032009203bc02505ee01dc310806b218e2b2a041c0830c26012a041c00510e644ec82a8082811f0d3412a84bd0cf1020e05880af070202bc2e48f3301561b2403c84c5019e08ac04785c92f4a1b2403c80c701ae08dc10780830efa42d40fe408f8ada192439291e7011e4442067c5c90052042c0028613001e16745b28c56815f02bc058c5c9015600a4799810b0d9201e4262800510e24244439882f0c26003c62b8681045502be2e480ab0d9201e43868265261a5c44392951b2c9d020e2e4865d041e538a030c00f14c21884030800510e644ec041809f83ba0b42041c4690106264452d40898fea00a2041c0b1001e2982012c62100c1003e0078083001e00941334083801a47f42e9971d0032003a03ec545005100b69748028804b0014439881b2276175c2b0878e8027004c01685ad0b6606bc0a0831b0049016e34f812c805b012c0b78013035e069c09f94ef20da163c3928e0300fa099410c802d281619e40e4828b0485009600981f100b603ca009c0130106049c025813f02ea0224012955f1412278c78c8573015e01aa012c355034a020c093816f009604fc0a382ef013e3cfc81191950c0a17fc055850f2096009482e90a11ed609ec23c905701d6228a04fc20d05de04fc36580f102e201ac067974d07ca120404f8081082a059c1d78116811305dc09f95c7228e02245f041778652169a0bac0130106049c0b7804b027e1b2c734960905fa2f84b4482c51e3201ac12191cb0ae602ba044c2430d1d004e041812702de012c09f8161060a1b2c795979b000a21ec42080131ada15cc0cb81710b4608aa009c6cb00261a8c40e89e28027124c73496090d96004c00f974b011206e40cb82430a1d02261218b8680271b2c14089ab00265d2c10680348107020c0448e69042605bc0448e692c12012c795817702ea00fc0028873227604fc91f940b057a4e440cb899912fe54741384083811239a40b7804b058a020c0e49609247d020e02582c5011239a4795817702ea00fc09f8179247e4ce479189831c12143c0418bac82f306544c68ac8811305d4025813f060a06ac0bc801f058a2fb4114933925120224717417980960c140ba813f02f209f4182803f04ca029c7c083ad04e105e6025830502f20b1cb244179834a012c0bb816f027e1b2c01a84d503ea099421295d482ef05d401f928682eb049cbcd816f00960014439878302ea15cca4580290dbe05dc5688f1682ef0014439881b23fa05dc2ba934f160d05debcd800510e6206c89d817882eb049cbcd816f0096001443d884110e6206c89d817702ea05e65d482b30bae52720bad1fd2f3605d45654177af36001443d884104562eac0bac5150b4502bebcd80f103d202ba093c16f009604fc365800d2e32132c0cb95d526ce049c5eb87d104c905be02586cb02de042c00684cb0c0e093424982650ade0a3c3e84171821603c40358f1907c238120b6c38f00d5)))) (q (q (ReplayFast.packedGroup 6 0x400c822e800300640108009099600b405d86131dae00ac0088f2b030600049004011805a008402a802b0996034430996910d3a006476b80090e4e052c700801121be045492f925d01b641a40ec95bc80230034010802d00aa00ac05a80bb007a006476b838b02fa0074004850f02c20042000c0bb007a031406480e30001004686e87270c262ac400890691bb5015605a80d10c2602ec01680190042003400484cb2cfa5a449cb8313005606dc47687271562438c8ee90691bb6437c0cc4033867205dc81d401d831a007200cc019005b00248b8401980423ca427685e90ade00ac06c886d006621940af86132272590c00c809c8043188430d800d007a06540048e59013605e4002800f01421b74039401b831e433a006c625003610fc00686190d7a025a006c00d0037002435e8207003600fc08d84cb0c3e1af40048c650362107c94384ed027a055c09881390a19006e632801b0c3e00242a780d90ade1b7c47980728037127400480410c3e00f40168021003500b656e959103362afc09a889902d215cc2ba802c804300f426586bd008245ecb2f8c65083e03640ab80e30a15006e00d816326b9006e30f81f10d7a002426580210036015430c80d280ab00f431286bd0996376c0ab850b0a1a122c02a8ed712e60364ae780e280ab189430f80548043187c0f884cb0c4a1af40108ddb1d9e055c07780270a1a36d402ac1b1025d008608d84cb0c4a1af400480d3012202540668e0101820f8c9308fa702920f4a00dc6251b763f340848fb909da3192006c04100120c3421f400980aa187c00480550d960034265858500fe07ba004c055077659f402a800d003e002439380210996561406c856f0b8644d40de80a52a35002602a80090776006c00f802102620a9a004c0090616015400680790206028c2e08f710bd1028e03c8009040901e608e80098012046403c40098d96132c0578055027e3ca4b94812b001a45cc00480fe80f300f40578055027e3ca426586cb00f20af40be800f025600340598c05014603fa059c8f7223902be310805580aa1bac2b580af00823e4202ad109015e3b5c02a80b30f565ca42018136815f00f40be800f001a0014af58092815702c411594c50105028605784a3022d023e03b80a102dd023607580cf00a62672021c5bd00860442025c00f2a7d00e601180ca803b012c9bb8030803311f40de401382ce277406740018c42170c063802f0c3e003c01e8195002643ec05d8c110002137400e8019025a59f40ee808d0156027a00cc0ad132a54e2000c5c3018e00bc30f800f007a004c0be8001024e042c05e81708003187c0ca8c11018e170c3718ed70002021cb4c81ab0031000630f85c3018e00bc76b803d002643ec0be803900020c3c04c85e700fb24540898ece800300040478107043e01dc129816e80733b5c30f801321f600e40478db08073187c187835d0249004e30f803d02fa031c2e180bb006200e4310802f0096062c0c681590c7e2034009838b01b23b5a017c0e100d244d4014807d005e5baa0acc0310096062c0c6863f02da203200ec5c3003a30ec87d812d2cfa0774024800f011a02ac0b781ff1b0204ec75f40ab82da02ac093810b0dba02f2046c08d03fe3af2096c38b0bce04b40ef810b0b7e402c15f8076825b02340ff8ea2811b003c50c9497024d006687d861f032a006401e830f011e041c03b818702de02bc046812c8033187c00c406b879601aa0aac3eb00d505261f8806a82770fbc035411f87e601aa089c3f500d5043e1fc806a82130fec035407580ea01aa082c51b00d503de1f6806a81df0ff403540ed8a2601aa071c52b0b3500a62a5802881c310a401440df8b2a00a206cc5670051031e269802881530cd405440c18d8e0a02059d47b062102a67a9813a814b00ac22a40a385be0822012c5730049010e372958e801f028c0c0854f014a06149b38e370b02003c1df8042814b028c0c089bb0aae00a2051c17b0302430c0bf40678e3e0bb48e84047970622345bc403d807a011a029c39100d500f6029820106661b14033864b26a214ec77d803d1e220c6c0d18487023e03742a797b30a6e00a408286af021203dc051862518220272051c6df032a00140c785bd2a2201ee31e809280a71c640a0807b26a20c8402388cf0e3219fc029407b8d8a011a029c00d02b1011e02386bb040e011c312807b0d76019c38c934701c61414051805300f60c8a051c1392c89025e0b0815b015101ee020804780ce1c6402396db1bba3902023c067032a011c005830f0002018c0ff8088808f1b0c9a8864b02aa011c033803d1df6068c31384b301660a34979820302e5011e033819500f6012c0b78097020e0c3c00581672b6e1f144269469008e001204bc067052d01ee023807a8033043c00c408f83be041c03b407b800a01ec0f1806280f7001431d8067032a55ac002806320e20222033c9311e8e019c146823900f60adc01f8613250e104406e407b9e8e019c14686c1273e3e4c07084f911a9019e7a382390ca21c6433c84a90972265c7c9406183ca059a02bc49700d500de0158004801700dc00582b50e4e019c02b80370e4e0c64005807b056a189cb88951b0b69015e01b806106320ad40058727011e015c03d844b11f9023e011803706320ad40058727039a00846d28e3300cf) (q (ReplayFast.packedGroup 6 0x320a03fc02322cd01ee0118fd080f3008c676407780462b72039c023131501c60118c1880df008c80f4067804650ca002c3090009019635f800480c71af400240618e3e001202dc02314d901660118b7a80af008c19c405580462802029c02317dd012e0118b368093008c186404580462fca020c02314a900fe0118b8280733c2c01c8eff0226364412d803e8073001401f80411b22008401c800101b6082c7588045043a3b0c121861f2f6101160118005007e0ddc01096451e1a002c00086d906ae01046c8803901723c3c7858a670df2001c7768105189a0c244e84041800a0ddc6f780c91d0a1854000866c807f00147858ef5021203dc6c88eff0efe4eb4761803f1db2187c30c925d0002117c2db821b1d6201241a6800500163c2c77a81091b22021c06480f71dfe1dfc761803f1db24eb400186d907ce17ac30a81c11d6207c470d8140807f3bd40058f0b021232b46c840399e1604240898ef51d0a3bfa01bc0050e4215b414c4033804606da016c11f1f81009601183391692418a00ac56d216e11749d6925d0139001e003979b0aae00c2003c00700522eaa003c0251752005400295db00621b7c0168007107218ec5cc4007800a29f43128619000e2a3a016ca5b000a008c0f1856d02421c842e98625096e126c03a80f921ae11949758d7e802b00b400a4031800a008c099402d804a2ea4011800516f61b74af580310c7600b45a38a7d0c320b2c61140318dba29ec41c8a46805b008c002856d16f6380c2b98899157200fc9224025800a008c012859d005a005600286bd007a18645ac8a9318b6005483885bd0366128a017c023000a00b638f8f90804b0094594800500461c7c2ce8f90804b008c5bd894f113238c43f0863b227641c40128a7c8057000403840298c3e0012011c0410009008630c8004803b0134239401b80ce001200cc5e30495004e31280048023523c0c4400f801e00446fb810920cd004607b813b1bf9003e8318df50226417a005d35d0009001e31d8006800b0004002400780a65d7a002c03d000a002c0be800f2f36001c0cf400f807a001405d800b031e05f4003804a801b0b0c120400981c21182002c175007a003c00480050456024c0be814e800b002405d818f000a003c01e80072a7e1b74341958f01d5002601e817d001e001c3f586e7221a0b4401f8382800f001c0ce8007013e18ec01b4007800e03d401f8008800f0034002863d0126001c00680050dca002c0ba808304560134076857d2d6a00fc0a24007807a02c400480070016186c0ca817500c60b2c0444007800e002c004c00d00f60012003c00d000a18f4049800d007e4a1c25985a9001202dc0038637046a0592003c03f01ea00f420b80e1000e2eb411a8011039209bc134845301cd0046162804503ba0b443df882d0155001e006803f01ea002405b81b7250e186c25985a903a200d405383af010208c4003862d0cd62f2a003c03f001a029c0b5842301ea06dc9438633000e260c98680a9241e0162004c69f007e03d430d84b3007a06dcb93906d027e0f7c00880a7075e117c11880090c52038c00381a300b5004634f972707be41b42e886a1007e4a1c07a861b096600f43658153059e3e0412b81f70012068c071400d8056003400886210176020c115857501da20c48a5841710325c44842909123ca0652008c03d016100362e180c7005d002603480e108b900060068011001600640068011007e002400080210996004c065815112320e9408c928720ea03f2009c00d0016004600081f10013003400080050042132c01e800f003a00241c5805312e6004a004c011003a00340008005007a002400d863d005201da00ec00d0046004400080cb007e4d8c0a88919003a13da014c63d01e254940754023803200460088491001a0004010862700165d4c4ac864903ae50f200cc58f143500460118019002215bc2c780848047006400680110002001448c838b089200f40059711032a006c2de863d05ea00c200cc00d0002008401c803d00320014007801300a6003c7d88ae1011900769b18235129209bc2288636803700340be800f0002006c0024011807a00440068009061e00ca008c00d00020044011818e8023004448c856f0002008400684cb1f56189c927872717a2026488b4011803200340008021001e004476b80d90dbe0074000800d00710076002802900a60072014c0610f7100760c78fb88023004400cc001001a00e40bc40118716003400780010022007401c8018803b00740374011801a003c1c58001000a15cc00886df26ae5d7c344819512160192008c001004203648849595002100760008021025e02e488480d915ee3baa00cc005032a5d7c01e86dd1a16079407540118996036406f84d100510006004802100024de46d4861300324424375896b005a0364015800d0022179c1c5830f01261b7c00e80d702de015c9bb401d8dbe00740ca81ff03be56dc3e287a12c6a089414f81ab1f0e03bc0898f85094a2452016c0010032442406c86df0de61bac0158021001a36a400888ed0bce0e2c3098195007a4de4004883702520074016805501d601dc2ba83d5018603c202ac1d503be023c723402d81ae0754079401980220e2c0158021001a00046d4937900120434b4c83132212036436f801d00ea361a008d1730003) (ReplayFast.packedGroup 6 0x215c410800100b200f40228003002607fc35c80248023000400c805900460034014804b0ac2001402a801b002601d400840258be617dc34484e301ee139a00cc023001a00a401e8025003200145b786b903fe02a200cc001004a00f4014800700460034512801b0031009600080070ac20034012913b1036446c166868d09c600ac0028026805700a4597402580061ad4014800d112a1bf4012800519ad0096000800700460094013c01b021900960868001000e006600c801300e9008e006802914c1007e00d807500310036058800d002616f402682f4801b00944e8801b001a1b94009804d1da6213c410801f0d1a1392006c02513a200f453380230026000c35a85bd009a0414274881f1032213442b90910bba17c42f981e700d655bc00686fc804b00f453380030d6a1b740028a03112a01ea011c013009a008c46880030d7216f442a88950be20f240808063098a457c2834023809a16f401e8a6703c602b200fc04d09ca02bcab7401b8026041200cc5610021003e03182d9290604a48f4400980420024001800f2a4a014a007c00314c600240748003007d002e0108b6a8013000c0108b308007004c0148001004600ac005801b0092051c03680630dee1b743208009148e2314526804d067e2914a1b800f004a00641e18051000628a40df8111003e12dcbcd4003828e08ec06a8002804b291c36e833f148a013437b809d096e292c0768024801f17ac32092eb03e25194007823b175a00d42f780d5009e39d2004c02b0016006c2f5806d0dee0024975800f013a087c33b808e801319042f5802b0046002c00d808b00da1bdc03e8677013a007c1de81bf00120adc03c80570129003e036945f00ae003c0238ff302263fda00fc08d01de00b2004c641286e00ac005801b00da1bdc02b801f013a01a41c583c325d601cc02881e312a20024046884f0aa6131c0779382803f00ac37b80570bd6002c00d806d092219dc25b979b003e003c37c804700e6020422780ed20f5007e03697b125d602aa00dc5eb00261904015925d0c62103c04f80488017004c32085eb0056002c024925d00c21bdc11e86310c6a19e42e7840f0512591404380a100ce0a72005c0290c821bdc011802b0016004c00f801b00ae17ac32081bf010a2eb46fb82150131006e030801b0cf237e402b8085004d007e009800b00560184320801f0052006c33c8df90dee015c01381e300f1007e014800b0056008c2f586f70c82007c02581bf175a085402b8cd7014d007e0f1800b8016004c015860d0dee00a40f885eb28be19045d692bd00ae003c4568001008d002e015801300c6002c01485eb1b7a016c6db8215014a03dc00f8db5000202fa015c5eb0c8200140378043002600a404981f1182200ac4e8805f00e2028c02d407183e2042407781131f6a023433b84fd267218d42248096805717ac03780130086304401481f1000a041401580710212044c7568fb50002191a038c06f0086004c0148105005619042f58c1103e2024c002806100b6020cbc38db30cf21be40388dbe8087004c03780050bd6010c014805f03e202cc6088fc0816717ac32085ef1f0e028e99c80a3081e18ca021c06f0c8200a404981f1008601d46de81df2e39010e03780290dba28ac0218a608163000400340938026001403091d12f6a19e2037c0b1002600a4030806f000205042a78a6100ea2eac082801080df02dc00985eb0c8218c492e8bad03a218cc05880610dee00040a08093016a153c0378aff025202ca05bc0b1002601840008141081e153c09480b3016b013400340b38166041427488230eea0532059c5bd05ea296a058c0050219029e6fb80998bde370a02dcdad0bde36da011c6b50dba0afc02d85bd00c6008c18f93d1014e0b62011c05b004607b402040238132018c02d85bd0dba190401185ef0a5e38fa011c4c500c616f415f86b50bd61b74058852f0bea211c42c873d05b604a40118013286e5a42058c1ff008102be37284df08760b32056c2612a85008e2f580228157085403e405b80b600a416981ff0d6a1bdc054c07901c9016e054802900b502a6031831f057e1ad436e93d122020b642f680a7825222642b983470fc221ac262850a80170a8400540a5a8c2002a051c2e9001502860ae800a813f056c005408782ae002a002c0050015020e171800a8093012400540778066233c041807704760484014801303e2021c0038a67020a1b742b0809f1d66091c122907c813f15841a4948f0fc1021e11d802903e2004c041807702420a8c03a808703c22dc4082955d2411021e75297b51afd020e03b89d10546077c11d8121005207c40418ea480ef016403b89d10ac2004c00e802900a901de01980590476027c2b08013020a00a403b8087292d027e0ef801305a21f1c4108059020a452c018409b809a1c6a04cc00100b1025e00083bc812b01a4bdb8026812758c40a18afe81234974917845c80d3024403480ef029237da048cdfb20ca044c83740699bfa047c833400980d20022013c02720ce41bc0aa9062804f009c83280f720c1009e013814920bd023e04780911bce04ec816409181ee04246f0408f9bbe409c089902a811b3f340898fbe803302b400c90f0808f01cc02680788047008c02340898046435a043c023139d02160118b488107008caac40818046))) (q (ReplayFast.packedGroup 3 0x12dc07c80391b260174087811f201613a42be868b0d1a0af416082c3103200ec091841706ea005c00f80258042288a011c02f00370044001800d007a002c01095251901002e001800a803300f408280ed0042288c6398c81000a12dc01b8b6a802300340108011000200f4bcd80070066001400ac01d0006299ca928a4e8023018400080030042001c026856d096e380c00a92eb0062161c2a98091002201fc044807708e603ec7178a3a802301847018587096e15b46318f79035a027c8b2967501b900360008059001a0104009804d08ed0036001802100a5000e01480010022008c00c8059001a158488d87c50f8e) (q (ReplayFast.packedGroup 2 0x441de8121000e1584026801d13a2000400381051ded00260048003004a00040038003003e008455240098002001c008800d000a00f4005911b001e1efc04d9091001253aa007c00d0006446c08087bf098a42443e58021001e3202008c0010006003400880070032158400d8065000a048403b80230ada) (ReplayFast.packedGroup 1 0x2600a4006800300220024003803d000a02c4010801500025eba003c0010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40767 : (runProg 6 (evenMask 217) (s40767,get4 s40767 0) p40767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h10 h14 h26 h28 h29 h30 h64 h78 h80 h84 h90 h93 h107 h108 h116 h117 h120
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s40767 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,Z7620,(R u1 Z3 1)⟩,⟨Z932,Z4832,Z932,Z932⟩,⟨Z1845,Z5662,Z1845,Z1845⟩,⟨(R u116 Z2647 116),Z6856,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z182,Z3868,(R Z7827 u108 108),Z182⟩,⟨(R u7 Z1145 7),(R Z5141 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2012 71),Z5856,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2941 57),(R Z7023 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z387,Z4232,Z387,Z387⟩,⟨Z1392,Z5271,Z1392,Z1392⟩,⟨(R u107 Z2233 107),Z6366,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3235 u64 64),(R (R Z7154 u10 10) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R (R u14 (R Z678 u10 10) 14) u16 16) u30 30),Z4508,(R (R (R u14 (R Z678 u10 10) 14) u16 16) u30 30),(R (R (R u14 (R Z678 u10 10) 14) u16 16) u30 30)⟩,⟨(R u65 Z1700 65),(R (R Z5515 u29 29) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2428 107),(R Z6735 u10 10),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3451,Z7494,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3713,(R Z7692 u28 28),(R u65 Z23 65)⟩,⟨Z982,Z4888,Z982,Z982⟩,⟨Z1899,Z5711,Z1899,Z1899⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6889 u10 10),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u14 Z267 14),Z3983,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1183,(R Z5173 u84 84),Z1183,Z1183⟩,⟨(R Z2055 u56 56),(R Z6014 u108 108),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2962 121),(R (R Z7064 u10 10) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4362,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1562,Z5312,Z1562,Z1562⟩,⟨Z2260,Z6430,Z2260,Z2260⟩,⟨(R u126 Z3302 126),Z7209,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4582,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1740,(R (R Z5537 u29 29) u93 93),Z1740,Z1740⟩,⟨(R Z2475 u64 64),(R Z6760 u108 108),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3512,(R Z7518 u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R Z7741 u28 28),(R u1 Z42 1)⟩,⟨Z1082,(R (R (R Z5088 u29 29) u84 84) u93 93),Z1082,Z1082⟩,⟨Z1940,Z5746,Z1940,Z1940⟩,⟨Z2825,Z6926,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z318 71),(R Z4130 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5220,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u120 Z2076 120),Z6090,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z3055 121),(R Z7101 u10 10),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4394 u29 29) u93 93),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1605 u93 93),Z5447,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2336,(R Z6538 u28 28),Z2336,Z2336⟩,⟨Z3351,Z7259,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z814 1),Z4686,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1761,(R (R Z5570 u29 29) u93 93),Z1761,Z1761⟩,⟨(R u121 Z2535 121),(R Z6808 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3564,(R Z7548 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,Z7771,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1113,(R (R (R Z5109 u29 29) u84 84) u93 93),Z1113,Z1113⟩,⟨(R Z1974 u118 118),Z5818,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u117 Z2866 117),Z6986,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4170 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1370,Z5247,Z1370,Z1370⟩,⟨(R Z2157 u58 58),Z6178,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u62 Z3181 62),(R (R Z7130 u10 10) u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u80 Z584 80),Z4423,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u80 Z1649 80),Z5486,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6658 u108 108),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3390,(R Z7322 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z877,Z4776,Z877,Z877⟩,⟨(R u107 Z1799 107),Z5615,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6832,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3615,(R Z7588 u28 28),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3670,(R Z7629 u108 108),(R u1 Z7 1)⟩,⟨Z942,Z4847,Z942,Z942⟩,⟨Z1851,Z5670,Z1851,Z1851⟩,⟨Z2655,Z6864,Z2655,Z2655⟩⟩,⟨⟨(R Z191 u84 84),Z3876,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u71 Z1158 71),(R Z5149 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),Z5955,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),(R Z7039 u10 10),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4315 u29 29) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1430,Z5285,Z1430,Z1430⟩,⟨(R (R u107 Z2237 107) u108 108),Z6382,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3256,(R Z7160 u10 10),Z3256,Z3256⟩⟩,⟨⟨(R u7 Z720 7),Z4515,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,(R (R Z5521 u29 29) u93 93),Z1706,Z1706⟩,⟨(R u107 Z2433 107),(R Z6739 u10 10),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3456,Z7501,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3729,Z7707,(R u65 Z28 65)⟩,⟨Z1023,(R Z5058 u84 84),Z1023,Z1023⟩,⟨(R u117 Z1905 117),Z5725,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2757 117),(R Z6893 u10 10),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R Z294 u78 78),Z3999,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1205 u56 56),(R Z5182 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 Z2059 120),Z6046,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7086 u10 10),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z493,(R (R Z4372 u29 29) u93 93),Z493,Z493⟩,⟨Z1584,(R (R Z5421 u29 29) u93 93),Z1584,Z1584⟩,⟨(R Z2267 u43 43),Z6470,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u126 Z3306 126),Z7227,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 Z794 80),Z4624,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1746,(R (R Z5544 u29 29) u93 93),Z1746,Z1746⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6775 u108 108),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3522,(R Z7525 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3776,(R Z7749 u28 28),(R u65 Z64 65)⟩,⟨Z1092,(R Z5094 u84 84),Z1092,Z1092⟩,⟨Z1951,Z5766,Z1951,Z1951⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6950,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4135 u29 29) u84 84) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5224 u29 29) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u57 Z2102 57),(R Z6118 u10 10),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3059 121),(R (R Z7108 u10 10) u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z555,(R (R Z4400 u29 29) u93 93),Z555,Z555⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5456,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2345 u125 125),(R (R Z6554 u28 28) u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3357,(R Z7268 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z840 65),Z4706,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R (R Z5579 u29 29) u93 93),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6812,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3570,Z7554,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3833,Z7782,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1124 u118 118),(R Z5115 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1981 7),Z5826,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6993 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4195,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1375,Z5252,Z1375,Z1375⟩,⟨(R (R Z2162 u10 10) u58 58),Z6210,(R (R Z2162 u10 10) u58 58),(R (R Z2162 u10 10) u58 58)⟩,⟨(R u126 Z3200 126),(R (R Z7136 u10 10) u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z599,Z4470,Z599,Z599⟩,⟨Z1654,Z5493,Z1654,Z1654⟩,⟨(R u126 Z2382 126),(R Z6698 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3427,(R Z7356 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z887,(R (R Z4799 u29 29) u93 93),Z887,Z887⟩,⟨Z1818,Z5627,Z1818,Z1818⟩,⟨(R Z2611 u118 118),(R Z6839 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3620,(R Z7592 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R Z7646 u28 28),(R u1 Z15 1)⟩,⟨(R Z964 u84 84),Z4853,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u116 Z1860 116),Z5687,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2665,(R Z6874 u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3880,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5155 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,Z5978,Z2030,Z2030⟩,⟨(R u121 Z2949 121),(R Z7044 u10 10),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4322,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1443 u90 90),Z5291,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u107 Z2241 107),Z6398,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3260 u125 125),(R (R Z7167 u10 10) u108 108),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4546,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1724,(R (R Z5526 u29 29) u93 93),Z1724,Z1724⟩,⟨(R u107 Z2438 107),(R Z6743 u10 10),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3495,Z7507,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,(R Z7723 u108 108),(R u65 Z32 65)⟩,⟨(R (R Z1049 u29 29) u53 53),(R Z5062 u84 84),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1919,Z5731,Z1919,Z1919⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z6897 u10 10) u108 108),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z298 u78 78),Z4019,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u120 Z1217 120),(R (R Z5208 u29 29) u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2067,Z6058,Z2067,Z2067⟩,⟨(R u57 Z3020 57),(R Z7090 u10 10),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4378 u29 29) u93 93),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1589,(R (R Z5426 u29 29) u93 93),Z1589,Z1589⟩,⟨Z2318,Z6502,Z2318,Z2318⟩,⟨Z3322,(R Z7234 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u80 Z804 80),Z4650,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1752,(R (R Z5550 u29 29) u93 93),Z1752,Z1752⟩,⟨(R u80 Z2489 80),(R Z6796 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3530,(R Z7530 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3783,(R (R Z7755 u28 28) u108 108),(R u65 Z68 65)⟩,⟨(R Z1101 u30 30),(R Z5100 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1957,Z5773,Z1957,Z1957⟩,⟨(R u120 Z2856 120),Z6958,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4146 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R (R Z5229 u29 29) u93 93),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2119 121),(R Z6138 u10 10),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7118 u10 10) u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z572 u10 10) u16 16) u28 28),(R (R Z4413 u29 29) u93 93),(R (R (R Z572 u10 10) u16 16) u28 28),(R (R (R Z572 u10 10) u16 16) u28 28)⟩,⟨Z1637,Z5465,Z1637,Z1637⟩,⟨(R u62 Z2351 62),Z6602,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3375,Z7278,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4754 u29 29) u84 84) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1787 u43 43),Z5588,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6818,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3579,(R Z7561 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z159,Z3858,(R Z7791 u108 108),Z159⟩,⟨(R Z1128 u118 118),(R Z5127 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1990 7),Z5837,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2914 120),(R (R Z6997 u28 28) u108 108),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4205,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1379,Z5260,Z1379,Z1379⟩,⟨(R Z2185 u108 108),Z6238,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3206 126),(R Z7145 u10 10),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z647 u78 78),Z4476,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u1 Z1668 1),Z5501,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2396 u78 78),(R Z6721 u28 28),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3434,Z7383,Z3434,Z3434⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4815 u29 29) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1823,Z5641,Z1823,Z1823⟩,⟨(R Z2634 u52 52),(R Z6843 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3641,Z7599,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3707,(R Z7674 u108 108),(R u65 Z19 65)⟩,⟨Z969,Z4866,Z969,Z969⟩,⟨Z1893,Z5697,Z1893,Z1893⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6884 u10 10),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3886,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5167 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2048,Z5998,Z2048,Z2048⟩,⟨(R u121 Z2955 121),(R Z7055 u10 10),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z470,Z4342,Z470,Z470⟩,⟨(R u126 Z1541 126),Z5297,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2256,Z6414,Z2256,Z2256⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7203,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4566,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1734,(R (R Z5532 u29 29) u93 93),Z1734,Z1734⟩,⟨(R u107 Z2446 107),Z6752,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3503,Z7514,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R Z7735 u28 28),(R u1 Z36 1)⟩,⟨(R Z1070 u93 93),(R Z5067 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1931,Z5737,Z1931,Z1931⟩,⟨(R (R u117 Z2771 117) u125 125),Z6906,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z4030,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u120 Z1228 120),Z5212,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u120 Z2072 120),Z6074,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3033 57),(R Z7096 u10 10),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4383 u29 29) u93 93),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1601 u93 93),Z5441,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2325,(R Z6518 u108 108),Z2325,Z2325⟩,⟨Z3333,Z7243,Z3333,Z3333⟩⟩,⟨⟨(R u80 (R Z808 u78 78) 80),Z4666,(R u80 (R Z808 u78 78) 80),(R u80 (R Z808 u78 78) 80)⟩,⟨Z1757,(R (R Z5564 u29 29) u93 93),Z1757,Z1757⟩,⟨(R Z2501 u108 108),Z6800,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3546,Z7541,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z87,Z3792,(R Z7762 u28 28),Z87⟩,⟨Z1105,(R (R (R Z5104 u29 29) u84 84) u93 93),Z1105,Z1105⟩,⟨Z1965,Z5781,Z1965,Z1965⟩,⟨(R u117 Z2862 117),Z6976,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4162 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1364 u28 28),Z5237,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2126 121),(R Z6150 u10 10),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 Z3115 116),(R Z7123 u10 10),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u80 Z577 80),(R (R Z4417 u29 29) u93 93),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u80 Z1642 80),Z5472,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u62 Z2360 62),Z6634,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3384,(R Z7283 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4770 u29 29) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1791 u43 43),Z5598,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6826,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3610,Z7581,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z163,Z3862,(R Z7814 u108 108),Z163⟩,⟨(R u7 Z1137 7),(R Z5136 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),Z5845,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7016,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u71 Z367 71),Z4215,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1388,Z5266,Z1388,Z1388⟩,⟨(R u107 Z2226 107),Z6350,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3231,(R Z7149 u10 10),Z3231,Z3231⟩⟩,⟨⟨(R (R (R u14 (R Z673 u10 10) 14) u16 16) u30 30),Z4488,(R (R (R u14 (R Z673 u10 10) 14) u16 16) u30 30),(R (R (R u14 (R Z673 u10 10) 14) u16 16) u30 30)⟩,⟨(R u65 Z1692 65),(R (R Z5510 u29 29) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2417,(R Z6727 u108 108),Z2417,Z2417⟩,⟨Z3443,Z7489,Z3443,Z3443⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4820 u29 29) u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1831,Z5656,Z1831,Z1831⟩,⟨(R u116 Z2642 116),Z6850,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3647,Z7613,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3663,Z7622,(R u1 Z4 1)⟩,⟨Z935,Z4838,Z935,Z935⟩,⟨(R u116 Z1847 116),Z5665,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2648 116),Z6857,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R Z188 u84 84),Z3873,(R Z7833 u108 108),(R Z188 u84 84)⟩,⟨(R u7 Z1146 7),(R Z5142 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2013 71),Z5862,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2942 57),Z7024,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4251,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,Z5272,Z1393,Z1393⟩,⟨(R u107 Z2234 107),Z6370,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3246,(R Z7155 u10 10),Z3246,Z3246⟩⟩,⟨⟨Z705,Z4510,Z705,Z705⟩,⟨(R u65 Z1701 65),(R (R Z5516 u29 29) u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2429,(R Z6736 u10 10),Z2429,Z2429⟩,⟨Z3452,Z7495,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3715,(R (R Z7693 u28 28) u108 108),(R u65 Z25 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z4889,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u117 Z1900 117),Z5712,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u116 Z2706 116),(R Z6890 u10 10),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z270,Z3990,Z270,Z270⟩,⟨Z1193,(R Z5176 u84 84),Z1193,Z1193⟩,⟨(R Z2056 u56 56),Z6026,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2963 121),(R Z7082 u10 10),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z490 u90 90),Z4364,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1563,(R (R Z5418 u29 29) u93 93),Z1563,Z1563⟩,⟨Z2261,(R Z6434 u108 108),Z2261,Z2261⟩,⟨(R u126 Z3303 126),(R Z7211 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4586,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1741,(R (R Z5540 u29 29) u93 93),Z1741,Z1741⟩,⟨(R (R Z2477 u16 16) u64 64),Z6761,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3517,(R Z7522 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R Z7742 u28 28),(R u1 Z45 1)⟩,⟨Z1083,(R Z5090 u84 84),Z1083,Z1083⟩,⟨Z1943,Z5752,Z1943,Z1943⟩,⟨(R (R Z2848 u53 53) u56 56),Z6946,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4131 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5221,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2078,Z6098,Z2078,Z2078⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7102 u10 10),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4396 u29 29) u93 93),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1606,Z5449,Z1606,Z1606⟩,⟨Z2339,(R Z6542 u28 28),Z2339,Z2339⟩,⟨Z3352,(R Z7261 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z817 1),Z4690,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1762,(R (R Z5571 u29 29) u93 93),Z1762,Z1762⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6809,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3566,Z7549,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3824,(R Z7772 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,(R (R (R Z5110 u29 29) u84 84) u93 93),Z1114,Z1114⟩,⟨(R Z1975 u118 118),Z5821,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2868,Z6987,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z337 7),(R Z4172 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1372,Z5248,Z1372,Z1372⟩,⟨(R (R Z2159 u10 10) u58 58),Z6190,(R (R Z2159 u10 10) u58 58),(R (R Z2159 u10 10) u58 58)⟩,⟨(R u62 Z3182 62),(R (R Z7131 u10 10) u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z586,Z4439,Z586,Z586⟩,⟨Z1650,Z5488,Z1650,Z1650⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6674 u108 108),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3422,Z7326,Z3422,Z3422⟩⟩,⟨⟨(R u26 Z879 26),Z4777,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u107 Z1805 107),Z5616,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 Z2589 116),Z6833,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3616,(R Z7589 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3672,Z7637,(R u1 Z12 1)⟩,⟨Z943,Z4848,Z943,Z943⟩,⟨(R u116 Z1854 116),Z5671,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2656,(R Z6865 u108 108),Z2656,Z2656⟩⟩,⟨⟨(R Z192 u84 84),Z3877,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1161 71),(R Z5150 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2021 71),(R Z5958 u10 10),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2946 57),(R Z7040 u10 10),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4316 u29 29) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1439,Z5286,Z1439,Z1439⟩,⟨(R (R u107 Z2238 107) u108 108),Z6383,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3257,(R (R Z7163 u10 10) u108 108),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z722 7),Z4532,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,(R (R Z5522 u29 29) u93 93),Z1712,Z1712⟩,⟨(R u107 Z2434 107),(R Z6740 u10 10),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3458,Z7503,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3732,(R Z7708 u108 108),(R u65 Z29 65)⟩,⟨(R Z1044 u29 29),(R (R (R Z5059 u29 29) u84 84) u93 93),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u117 Z1909 117),Z5726,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2758 117),(R Z6894 u10 10),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R Z295 u78 78),Z4002,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1206 u56 56),(R Z5185 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2061,Z6047,Z2061,Z2061⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7087 u10 10),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z499,(R (R Z4374 u29 29) u93 93),Z499,Z499⟩,⟨Z1585,(R (R Z5423 u29 29) u93 93),Z1585,Z1585⟩,⟨Z2295,(R Z6478 u108 108),Z2295,Z2295⟩,⟨Z3318,Z7229,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z801 80),Z4626,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1749,(R (R Z5545 u29 29) u93 93),Z1749,Z1749⟩,⟨Z2482,Z6776,Z2482,Z2482⟩,⟨Z3524,(R Z7526 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3778,(R (R Z7750 u28 28) u108 108),(R u65 Z65 65)⟩,⟨Z1095,(R Z5095 u84 84),Z1095,Z1095⟩,⟨Z1952,Z5767,Z1952,Z1952⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6952,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4136 u29 29) u84 84) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5225 u29 29) u93 93),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6126 u10 10),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7110 u10 10),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R (R (R Z567 u10 10) u16 16) u28 28),(R (R Z4402 u29 29) u93 93),(R (R (R Z567 u10 10) u16 16) u28 28),(R (R (R Z567 u10 10) u16 16) u28 28)⟩,⟨Z1633,Z5457,Z1633,Z1633⟩,⟨(R Z2346 u125 125),(R Z6558 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3359,Z7272,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z843 65),Z4708,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1768,(R (R Z5580 u29 29) u93 93),Z1768,Z1768⟩,⟨(R u121 Z2547 121),Z6813,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3572,Z7556,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3835,(R Z7783 u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1125 u118 118),(R Z5117 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1984 7),Z5827,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6994 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4199 u29 29) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1376,Z5253,Z1376,Z1376⟩,⟨Z2171,Z6214,Z2171,Z2171⟩,⟨(R u126 Z3202 126),(R Z7139 u10 10),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u14 Z603 14),Z4472,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1659,Z5494,Z1659,Z1659⟩,⟨(R u126 Z2386 126),(R Z6713 u10 10),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3428,(R (R Z7358 u28 28) u108 108),Z3428,Z3428⟩⟩,⟨⟨Z897,Z4802,Z897,Z897⟩,⟨Z1819,Z5630,Z1819,Z1819⟩,⟨Z2613,(R Z6840 u28 28),Z2613,Z2613⟩,⟨Z3621,(R (R Z7593 u28 28) u108 108),Z3621,Z3621⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,Z7654,(R u1 Z16 1)⟩,⟨(R Z966 u84 84),Z4854,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 Z1863 116),Z5691,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6878 u108 108),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3881,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5156 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2031,Z5986,Z2031,Z2031⟩,⟨(R u121 Z2951 121),(R Z7047 u10 10),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4326,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5292,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2253,Z6406,Z2253,Z2253⟩,⟨(R Z3261 u125 125),(R (R Z7169 u10 10) u108 108),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4548,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1726,(R (R Z5527 u29 29) u93 93),Z1726,Z1726⟩,⟨(R u107 Z2439 107),(R (R Z6744 u10 10) u108 108),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3498,(R Z7508 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3741,(R Z7727 u108 108),(R u65 Z33 65)⟩,⟨(R u117 Z1053 117),(R Z5063 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1924,Z5732,Z1924,Z1924⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6898 u10 10),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),Z4022,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1222,Z5209,Z1222,Z1222⟩,⟨(R u120 Z2068 120),Z6059,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3022 57),(R (R Z7091 u10 10) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4379 u29 29) u93 93),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1597,(R (R Z5429 u29 29) u93 93),Z1597,Z1597⟩,⟨Z2319,Z6506,Z2319,Z2319⟩,⟨Z3325,Z7235,Z3325,Z3325⟩⟩,⟨⟨(R u80 (R Z805 u78 78) 80),Z4651,(R u80 (R Z805 u78 78) 80),(R u80 (R Z805 u78 78) 80)⟩,⟨Z1753,(R (R Z5559 u29 29) u93 93),Z1753,Z1753⟩,⟨(R u80 Z2490 80),Z6797,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3531,Z7533,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3784,(R Z7756 u28 28),(R u65 Z69 65)⟩,⟨(R Z1102 u30 30),(R Z5101 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1959,Z5774,Z1959,Z1959⟩,⟨(R u120 Z2858 120),(R Z6961 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4149 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1341,(R (R Z5233 u29 29) u93 93),Z1341,Z1341⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6139 u10 10),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7120 u10 10),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u80 Z573 80),(R (R Z4414 u29 29) u93 93),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u80 Z1638 80),Z5466,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u62 Z2354 62),Z6610,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3378,(R Z7279 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z851 65),(R Z4762 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,Z5591,Z1788,Z1788⟩,⟨Z2560,Z6820,Z2560,Z2560⟩,⟨Z3606,(R Z7568 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z160,Z3859,Z7798,Z160⟩,⟨Z1129,(R Z5128 u84 84),Z1129,Z1129⟩,⟨(R u7 Z1992 7),Z5838,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u116 Z2921 116) 120),Z7003,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4206,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1384,Z5261,Z1384,Z1384⟩,⟨(R Z2186 u108 108),(R Z6254 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3209 126),(R Z7146 u10 10),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4482,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u1 Z1672 1),Z5502,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2401,Z6723,Z2401,Z2401⟩,⟨Z3437,(R Z7384 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4816 u29 29) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1825,Z5642,Z1825,Z1825⟩,⟨(R Z2635 u52 52),(R (R Z6844 u28 28) u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3642,Z7605,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,(R Z7682 u108 108),(R u65 Z20 65)⟩,⟨Z971,Z4867,Z971,Z971⟩,⟨(R Z1894 u53 53),Z5701,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6885 u10 10),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3903 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5170 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2052,Z6002,Z2052,Z2052⟩,⟨(R u121 Z2956 121),(R Z7057 u10 10),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z481,Z4346,Z481,Z481⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),Z5301,(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨Z2257,Z6418,Z2257,Z2257⟩,⟨(R u126 Z3293 126),Z7204,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4567,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1735,(R (R Z5534 u29 29) u93 93),Z1735,Z1735⟩,⟨Z2451,Z6753,Z2451,Z2451⟩,⟨Z3505,Z7515,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3757,(R Z7736 u28 28),(R u1 Z38 1)⟩,⟨Z1076,(R Z5068 u84 84),Z1076,Z1076⟩,⟨Z1934,Z5738,Z1934,Z1934⟩,⟨(R u62 Z2789 62),Z6909,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z308 7),Z4042,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1229 u84 84),Z5214,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u120 Z2073 120),Z6078,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z3045 121),(R (R Z7097 u10 10) u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z525,(R (R Z4384 u29 29) u93 93),Z525,Z525⟩,⟨(R Z1602 u93 93),Z5443,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2326,Z6522,Z2326,Z2326⟩,⟨Z3337,(R Z7244 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u80 Z809 80),Z4670,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1758,(R (R Z5565 u29 29) u93 93),Z1758,Z1758⟩,⟨Z2507,Z6801,Z2507,Z2507⟩,⟨Z3547,(R Z7542 u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z88,Z3818,(R (R Z7763 u28 28) u108 108),Z88⟩,⟨Z1107,(R (R (R Z5105 u29 29) u84 84) u93 93),Z1107,Z1107⟩,⟨Z1968,Z5782,Z1968,Z1968⟩,⟨(R u117 Z2863 117),(R Z6978 u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4166 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1365 u28 28),Z5239,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2128 121),(R (R Z6154 u10 10) u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3120 u108 108),(R (R Z7124 u10 10) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u80 Z578 80),(R (R Z4418 u29 29) u93 93),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1643,Z5481,Z1643,Z1643⟩,⟨(R u62 Z2362 62),(R Z6638 u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3385,(R Z7287 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z859,Z4772,Z859,Z859⟩,⟨Z1792,Z5600,Z1792,Z1792⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z6829 u28 28),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3611,Z7582,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z164,Z3863,Z7818,Z164⟩,⟨(R u7 Z1139 7),(R Z5137 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),Z5846,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2938 57),Z7017,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4227,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1389,Z5267,Z1389,Z1389⟩,⟨(R u107 Z2228 107),Z6354,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3232 u64 64),(R Z7151 u10 10),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R (R u14 (R Z675 u10 10) 14) u16 16) u30 30),Z4490,(R (R (R u14 (R Z675 u10 10) 14) u16 16) u30 30),(R (R (R u14 (R Z675 u10 10) 14) u16 16) u30 30)⟩,⟨(R u65 Z1694 65),(R (R Z5511 u29 29) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2423 u43 43),(R Z6731 u10 10),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3445,Z7490,Z3445,Z3445⟩⟩,⟨⟨Z917,(R (R Z4821 u29 29) u93 93),Z917,Z917⟩,⟨Z1833,Z5657,Z1833,Z1833⟩,⟨(R u116 Z2643 116),Z6851,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3649,(R Z7614 u108 108),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,(R Z7623 u108 108),(R u1 Z5 1)⟩,⟨Z938,Z4839,Z938,Z938⟩,⟨Z1848,Z5666,Z1848,Z1848⟩,⟨(R u116 Z2649 116),Z6858,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z189,Z3874,Z7834,Z189⟩,⟨(R u7 Z1148 7),(R Z5146 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),Z5923,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2943 57),Z7026,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4313 u29 29) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1426,Z5275,Z1426,Z1426⟩,⟨(R u107 Z2235 107),Z6374,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3254,(R Z7158 u10 10),Z3254,Z3254⟩⟩,⟨⟨(R u7 Z716 7),Z4511,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R (R Z5519 u29 29) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2430,(R Z6737 u10 10),Z2430,Z2430⟩,⟨Z3454,Z7496,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3725,Z7699,(R u65 Z26 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z4893,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1902,Z5715,Z1902,Z1902⟩,⟨(R u120 (R u116 Z2709 116) 120),(R (R Z6891 u10 10) u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z289,(R (R Z3995 u29 29) u93 93),Z289,Z289⟩,⟨Z1203,(R Z5178 u84 84),Z1203,Z1203⟩,⟨Z2057,(R Z6030 u10 10),Z2057,Z2057⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7084 u10 10),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4370 u29 29) u93 93),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1574 u29 29),(R (R Z5419 u29 29) u93 93),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2262,Z6438,Z2262,Z2262⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7217 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u80 Z790 80),Z4587,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1743,(R (R Z5541 u29 29) u93 93),Z1743,Z1743⟩,⟨(R (R Z2478 u16 16) u64 64),Z6767,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3519,(R Z7523 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3764,(R Z7743 u28 28),(R u65 Z62 65)⟩,⟨Z1088,(R Z5091 u84 84),Z1088,Z1088⟩,⟨Z1949,Z5761,Z1949,Z1949⟩,⟨(R (R Z2849 u53 53) u56 56),Z6947,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4132 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1276 121),(R (R Z5222 u29 29) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,(R Z6102 u10 10),Z2083,Z2083⟩,⟨(R u121 Z3057 121),(R (R Z7103 u10 10) u108 108),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z540,(R (R Z4398 u29 29) u93 93),Z540,Z540⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5452,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2342 u125 125),(R Z6546 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3353,Z7266,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z823 1),Z4691,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1763,(R (R Z5575 u29 29) u93 93),Z1763,Z1763⟩,⟨(R u121 Z2541 121),Z6810,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3568,Z7552,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3825,Z7777,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1116,(R (R (R Z5113 u29 29) u84 84) u93 93),Z1116,Z1116⟩,⟨(R Z1976 u118 118),Z5822,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2869,(R Z6988 u108 108),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z338 7),(R Z4182 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1373,Z5250,Z1373,Z1373⟩,⟨(R (R Z2160 u10 10) u58 58),(R Z6194 u28 28),(R (R Z2160 u10 10) u58 58),(R (R Z2160 u10 10) u58 58)⟩,⟨(R u62 Z3191 62),(R (R Z7132 u10 10) u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u80 Z589 80),Z4443,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u80 Z1651 80),Z5489,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u126 Z2377 126),Z6686,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3424,Z7337,Z3424,Z3424⟩⟩,⟨⟨(R u26 Z882 26),Z4778,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u107 Z1808 107),Z5625,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u116 Z2590 116),Z6834,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3618,(R Z7590 u28 28),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3675,Z7638,(R u1 Z13 1)⟩,⟨Z958,Z4849,Z958,Z958⟩,⟨(R u116 Z1856 116),Z5685,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2658,Z6869,Z2658,Z2658⟩⟩,⟨⟨Z194,Z3878,Z194,Z194⟩,⟨(R u71 Z1163 71),(R Z5151 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),Z5962,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),(R Z7042 u10 10),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4319,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5287,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6386 u108 108),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R Z3258 u125 125),(R Z7164 u10 10),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u7 Z723 7),Z4534,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1715,(R (R Z5524 u29 29) u93 93),Z1715,Z1715⟩,⟨Z2435,(R Z6741 u10 10),Z2435,Z2435⟩,⟨Z3489,Z7504,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R Z7714 u108 108),(R u65 Z30 65)⟩,⟨(R Z1046 u53 53),(R Z5060 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1911 117),Z5727,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2761 117),(R Z6895 u10 10),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z296,Z4006,Z296,Z296⟩,⟨(R Z1207 u56 56),(R Z5186 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u120 Z2062 120),Z6050,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3018,(R Z7088 u10 10),Z3018,Z3018⟩⟩,⟨⟨Z514,(R (R Z4376 u29 29) u93 93),Z514,Z514⟩,⟨Z1586,(R (R Z5424 u29 29) u93 93),Z1586,Z1586⟩,⟨Z2310,(R Z6494 u28 28),Z2310,Z2310⟩,⟨Z3319,Z7232,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z802 80),Z4644,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1750,(R (R Z5546 u29 29) u93 93),Z1750,Z1750⟩,⟨(R u80 Z2484 80),Z6793,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3525,(R (R Z7527 u28 28) u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3780,(R Z7751 u28 28),(R u65 Z66 65)⟩,⟨(R Z1097 u30 30),(R Z5096 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1954,Z5768,Z1954,Z1954⟩,⟨(R u120 (R u117 Z2854 117) 120),Z6953,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4139 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R (R Z5227 u29 29) u93 93),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2115 121),(R (R Z6130 u10 10) u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,(R Z7112 u10 10),Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z569 u10 10) u16 16) u28 28),(R (R Z4403 u29 29) u93 93),(R (R (R Z569 u10 10) u16 16) u28 28),(R (R (R Z569 u10 10) u16 16) u28 28)⟩,⟨Z1634,Z5462,Z1634,Z1634⟩,⟨(R Z2347 u125 125),Z6578,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3372,Z7273,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z845 65),Z4730,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1771,(R (R Z5586 u29 29) u93 93),Z1771,Z1771⟩,⟨(R u121 Z2548 121),(R Z6814 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3574,(R Z7557 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z141,Z3841,Z7784,Z141⟩,⟨(R Z1126 u118 118),(R Z5121 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1986 7),Z5830,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2912 120),(R Z6995 u28 28),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4200 u29 29) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1377,Z5256,Z1377,Z1377⟩,⟨Z2180,(R Z6218 u108 108),Z2180,Z2180⟩,⟨(R u126 Z3203 126),(R Z7140 u10 10),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z625 u29 29),Z4474,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u1 Z1663 1),Z5497,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2388 126),Z6717,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3430,Z7364,Z3430,Z3430⟩⟩,⟨⟨Z909,(R (R Z4813 u29 29) u93 93),Z909,Z909⟩,⟨Z1820,Z5636,Z1820,Z1820⟩,⟨Z2626,(R Z6841 u28 28),Z2626,Z2626⟩,⟨Z3632,(R Z7594 u28 28),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,(R Z7656 u108 108),(R u1 Z17 1)⟩,⟨(R Z967 u84 84),Z4857,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1866 u108 108),Z5692,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u116 Z2694 116),(R Z6880 u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3882,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5165 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2035,(R Z5990 u28 28),Z2035,Z2035⟩,⟨(R u121 Z2952 121),(R (R Z7049 u10 10) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4330,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1445 u84 84),Z5293,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2254,(R Z6410 u28 28),Z2254,Z2254⟩,⟨(R Z3263 u125 125),Z7176,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4558,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1728,(R (R Z5530 u29 29) u93 93),Z1728,Z1728⟩,⟨(R u107 Z2440 107),(R Z6745 u10 10),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3500,(R Z7512 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3753,(R Z7733 u28 28),(R u65 Z34 65)⟩,⟨(R u117 Z1056 117),(R Z5065 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1925,Z5733,Z1925,Z1925⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6900 u10 10),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z4026,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u120 Z1223 120),Z5210,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2069,(R Z6062 u28 28),Z2069,Z2069⟩,⟨(R u57 Z3029 57),(R Z7092 u10 10),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4380 u29 29) u93 93),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1598,(R (R Z5430 u29 29) u93 93),Z1598,Z1598⟩,⟨Z2320,Z6510,Z2320,Z2320⟩,⟨Z3326,Z7239,Z3326,Z3326⟩⟩,⟨⟨(R u80 (R Z806 u78 78) 80),Z4654,(R u80 (R Z806 u78 78) 80),(R u80 (R Z806 u78 78) 80)⟩,⟨Z1755,(R (R Z5560 u29 29) u93 93),Z1755,Z1755⟩,⟨(R u80 Z2495 80),Z6798,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3534,Z7539,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3786,(R Z7758 u28 28),(R u65 Z70 65)⟩,⟨Z1103,(R (R (R Z5102 u29 29) u84 84) u93 93),Z1103,Z1103⟩,⟨Z1961,Z5777,Z1961,Z1961⟩,⟨(R u120 Z2859 120),Z6965,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4150 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1358,(R (R Z5234 u29 29) u93 93),Z1358,Z1358⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6142 u10 10),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7121 u10 10),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z574,(R (R Z4415 u29 29) u93 93),Z574,Z574⟩,⟨(R u80 Z1640 80),Z5468,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u62 Z2356 62),(R Z6614 u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3380,Z7280,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z853 65),(R Z4766 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1789 u43 43),Z5596,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2567,Z6823,Z2567,Z2567⟩,⟨Z3608,Z7572,Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z161,Z3860,(R Z7799 u108 108),Z161⟩,⟨(R u7 Z1132 7),(R Z5131 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),Z5841,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z7009,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4207,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1385,Z5262,Z1385,Z1385⟩,⟨Z2187,Z6270,Z2187,Z2187⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7147 u10 10),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4486,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1680,Z5508,Z1680,Z1680⟩,⟨Z2404,Z6725,Z2404,Z2404⟩,⟨Z3439,Z7385,Z3439,Z3439⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4818 u29 29) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1827,Z5653,Z1827,Z1827⟩,⟨(R Z2637 u52 52),Z6848,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3644,Z7607,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R Z7688 u28 28),(R u65 Z21 65)⟩,⟨Z973,Z4881,Z973,Z973⟩,⟨(R Z1895 u53 53),Z5707,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u116 Z2700 116),(R Z6887 u10 10),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z3918 u29 29) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1177,(R Z5171 u84 84),Z1177,Z1177⟩,⟨(R Z2053 u56 56),Z6006,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2957 121),(R (R Z7058 u10 10) u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4347,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1553,Z5302,Z1553,Z1553⟩,⟨Z2258,Z6422,Z2258,Z2258⟩,⟨(R u126 Z3294 126),(R Z7205 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4570,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1738,(R (R Z5535 u29 29) u93 93),Z1738,Z1738⟩,⟨Z2454,Z6758,Z2454,Z2454⟩,⟨Z3506,Z7516,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R (R Z7737 u28 28) u108 108),(R u1 Z39 1)⟩,⟨Z1077,(R Z5071 u84 84),Z1077,Z1077⟩,⟨Z1937,Z5741,Z1937,Z1937⟩,⟨(R u62 Z2790 62),Z6911,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4046,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,Z5215,Z1235,Z1235⟩,⟨Z2074,Z6082,Z2074,Z2074⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7099 u10 10),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4391 u29 29) u93 93),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1603 u93 93),Z5444,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2332,Z6530,Z2332,Z2332⟩,⟨Z3339,(R Z7251 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u80 (R Z810 u78 78) 80),Z4672,(R u80 (R Z810 u78 78) 80),(R u80 (R Z810 u78 78) 80)⟩,⟨Z1759,(R (R Z5566 u29 29) u93 93),Z1759,Z1759⟩,⟨(R u57 Z2509 57),(R Z6802 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3550,Z7546,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3821,(R (R Z7765 u28 28) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R (R (R Z5107 u29 29) u84 84) u93 93),Z1108,Z1108⟩,⟨(R Z1971 u118 118),Z5788,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u117 Z2864 117),(R Z6982 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4167 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1368,Z5241,Z1368,Z1368⟩,⟨Z2136,(R Z6158 u10 10),Z2136,Z2136⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7128 u10 10) u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z580,(R (R Z4419 u29 29) u93 93),Z580,Z580⟩,⟨(R u80 Z1644 80),Z5482,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6642,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3386,(R Z7310 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z864,Z4773,Z864,Z864⟩,⟨(R u107 Z1793 107),Z5606,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6830,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3613,Z7583,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z165,Z3864,Z7820,Z165⟩,⟨(R u7 Z1141 7),(R Z5138 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2007 71),Z5852,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2939 57),(R Z7018 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4230,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1390,Z5269,Z1390,Z1390⟩,⟨(R u107 Z2230 107),Z6358,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3233 u64 64),(R Z7152 u10 10),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),Z4494,(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨(R u65 Z1695 65),(R (R Z5513 u29 29) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2426 u43 43),(R Z6732 u10 10),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3446,(R Z7491 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z922,(R (R Z4824 u29 29) u93 93),Z922,Z922⟩,⟨Z1836,Z5658,Z1836,Z1836⟩,⟨(R u116 Z2645 116),(R Z6852 u108 108),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3651,Z7618,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3668,(R Z7627 u108 108),(R u1 Z6 1)⟩,⟨Z940,Z4842,Z940,Z940⟩,⟨(R u116 Z1850 116),Z5667,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2651,(R Z6859 u108 108),Z2651,Z2651⟩⟩,⟨⟨(R Z190 u84 84),Z3875,(R Z7845 u108 108),(R Z190 u84 84)⟩,⟨(R u7 Z1149 7),(R Z5147 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),Z5954,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2944 57),(R Z7027 u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4314 u29 29) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1427,Z5276,Z1427,Z1427⟩,⟨(R (R u107 Z2236 107) u108 108),Z6378,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3255,(R (R Z7159 u10 10) u108 108),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z719 7),Z4512,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R (R Z5520 u29 29) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u107 Z2432 107),(R (R Z6738 u10 10) u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3455,(R Z7497 u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3727,Z7705,(R u65 Z27 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z4897,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u117 Z1903 117),Z5716,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6892 u10 10),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z292,(R (R Z3996 u29 29) u93 93),Z292,Z292⟩,⟨(R Z1204 u56 56),(R Z5181 u84 84),(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨Z2058,(R Z6031 u10 10),Z2058,Z2058⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7085 u10 10) u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4371 u29 29) u93 93),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1579 u29 29),(R (R Z5420 u29 29) u93 93),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2264 u43 43),(R Z6454 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7221,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u80 Z791 80),Z4623,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1744,(R (R Z5543 u29 29) u93 93),Z1744,Z1744⟩,⟨(R (R Z2479 u16 16) u64 64),Z6773,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3521,(R Z7524 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3775,(R (R Z7744 u28 28) u108 108),(R u65 Z63 65)⟩,⟨Z1089,(R Z5092 u84 84),Z1089,Z1089⟩,⟨Z1950,Z5762,Z1950,Z1950⟩,⟨(R Z2850 u56 56),(R Z6949 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4134 u29 29) u84 84) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),(R (R Z5223 u29 29) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2089 57),(R Z6114 u10 10),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7104 u10 10),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z546,(R (R Z4399 u29 29) u93 93),Z546,Z546⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5454,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2344 u125 125),(R Z6550 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3355,Z7267,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z828 1),Z4702,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1764,(R (R Z5576 u29 29) u93 93),Z1764,Z1764⟩,⟨(R u121 Z2542 121),Z6811,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3569,(R Z7553 u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,(R Z7778 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1119,(R (R (R Z5114 u29 29) u84 84) u93 93),Z1119,Z1119⟩,⟨Z1977,Z5823,Z1977,Z1977⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6992 u28 28),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4187 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1374,Z5251,Z1374,Z1374⟩,⟨(R (R Z2161 u10 10) u58 58),Z6202,(R (R Z2161 u10 10) u58 58),(R (R Z2161 u10 10) u58 58)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R (R Z7133 u10 10) u28 28) u108 108),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z596 u108 108),Z4447,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u80 Z1652 80),Z5492,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u126 Z2380 126),(R Z6690 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3425,Z7347,Z3425,Z3425⟩⟩,⟨⟨(R u26 Z884 26),Z4782,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1814,Z5626,Z1814,Z1814⟩,⟨(R u116 Z2602 116),(R Z6835 u108 108),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3619,(R Z7591 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3679,(R Z7639 u108 108),(R u1 Z14 1)⟩,⟨Z961,Z4852,Z961,Z961⟩,⟨Z1857,Z5686,Z1857,Z1857⟩,⟨Z2659,(R Z6870 u108 108),Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3879,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5152 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),Z5974,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u57 Z2948 57) u58 58),(R (R Z7043 u10 10) u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u65 Z427 65),Z4321,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5290,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R u107 Z2240 107) u108 108),Z6390,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨(R Z3259 u125 125),(R Z7166 u10 10),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u7 Z725 7),Z4545,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1723,(R (R Z5525 u29 29) u93 93),Z1723,Z1723⟩,⟨Z2437,(R Z6742 u10 10),Z2437,Z2437⟩,⟨Z3491,Z7506,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R Z7719 u108 108),(R u65 Z31 65)⟩,⟨(R (R Z1047 u29 29) u53 53),(R Z5061 u84 84),(R (R Z1047 u29 29) u53 53),(R (R Z1047 u29 29) u53 53)⟩,⟨(R u117 Z1914 117),Z5730,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2764 117),(R Z6896 u10 10),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R Z297 u78 78),Z4010,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u120 Z1212 120),(R Z5192 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2064 120),Z6051,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3019 57),(R Z7089 u10 10),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4377 u29 29) u93 93),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1588,(R (R Z5425 u29 29) u93 93),Z1588,Z1588⟩,⟨Z2316,Z6498,Z2316,Z2316⟩,⟨Z3321,Z7233,Z3321,Z3321⟩⟩,⟨⟨(R u80 Z803 80),Z4647,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1751,(R (R Z5549 u29 29) u93 93),Z1751,Z1751⟩,⟨Z2488,Z6795,Z2488,Z2488⟩,⟨Z3528,(R Z7528 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3782,(R Z7754 u28 28),(R u65 Z67 65)⟩,⟨(R Z1100 u30 30),(R Z5097 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1955,Z5772,Z1955,Z1955⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z6955 u108 108),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4142 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R (R Z5228 u29 29) u93 93),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58)⟩,⟨(R u121 Z2117 121),(R Z6134 u10 10),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7114 u10 10) u108 108),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z4404 u29 29) u93 93),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u80 Z1635 80),Z5463,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2348,(R Z6586 u108 108),Z2348,Z2348⟩,⟨Z3373,(R Z7274 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z847 65),(R Z4751 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1777,Z5587,Z1777,Z1777⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6815,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3575,Z7558,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z158,Z3854,(R Z7787 u108 108),Z158⟩,⟨(R Z1127 u118 118),(R Z5125 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1987 7),Z5831,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2913 120),(R Z6996 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4203,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1378,Z5257,Z1378,Z1378⟩,⟨(R Z2183 u108 108),Z6222,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3205 126),(R (R Z7141 u10 10) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4475,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u1 Z1666 1),Z5498,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2391 126),Z6720,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3433,Z7371,Z3433,Z3433⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4814 u29 29) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1822,Z5638,Z1822,Z1822⟩,⟨Z2632,(R Z6842 u28 28),Z2632,Z2632⟩,⟨Z3633,(R Z7596 u28 28),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,Z7673,(R u1 Z18 1)⟩,⟨(R Z968 u84 84),Z4861,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1871,Z5696,Z1871,Z1871⟩,⟨(R u116 Z2695 116),Z6882,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3883,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5166 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2041,Z5994,Z2041,Z2041⟩,⟨(R u121 Z2953 121),(R Z7054 u10 10),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z436,Z4339,Z436,Z436⟩,⟨(R (R Z1446 u84 84) u90 90),Z5296,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2255,(R Z6411 u28 28),Z2255,Z2255⟩,⟨(R u126 Z3291 126),Z7182,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4562,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1729,(R (R Z5531 u29 29) u93 93),Z1729,Z1729⟩,⟨(R u107 Z2444 107),(R Z6747 u10 10),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3501,Z7513,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3754,(R Z7734 u28 28),Z35⟩,⟨(R u117 Z1062 117),(R Z5066 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1928,Z5736,Z1928,Z1928⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6903,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z4027,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u120 Z1224 120),Z5211,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2070 120),(R Z6063 u28 28),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z3031 57),(R Z7094 u10 10),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z522,(R (R Z4382 u29 29) u93 93),Z522,Z522⟩,⟨(R Z1600 u93 93),Z5437,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2323,Z6514,Z2323,Z2323⟩,⟨Z3328,Z7242,Z3328,Z3328⟩⟩,⟨⟨(R u80 (R Z807 u78 78) 80),Z4656,(R u80 (R Z807 u78 78) 80),(R u80 (R Z807 u78 78) 80)⟩,⟨Z1756,(R (R Z5561 u29 29) u93 93),Z1756,Z1756⟩,⟨(R u80 Z2500 80),Z6799,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3545,Z7540,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,(R (R Z7759 u28 28) u108 108),(R u65 Z71 65)⟩,⟨Z1104,(R (R (R Z5103 u29 29) u84 84) u93 93),Z1104,Z1104⟩,⟨Z1963,Z5778,Z1963,Z1963⟩,⟨(R u120 Z2860 120),(R Z6967 u108 108),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4151 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1363 u28 28),Z5235,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6146 u10 10),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u116 Z3106 116),(R Z7122 u10 10),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z575,(R (R Z4416 u29 29) u93 93),Z575,Z575⟩,⟨Z1641,Z5471,Z1641,Z1641⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6618,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3382,Z7282,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z854 65),Z4769,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1790 u43 43),Z5597,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2579,Z6824,Z2579,Z2579⟩,⟨Z3609,(R Z7578 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z162,Z3861,(R Z7808 u108 108),Z162⟩,⟨(R u7 Z1135 7),(R Z5132 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),Z5842,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7010,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z366 71),Z4212,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1386,Z5263,Z1386,Z1386⟩,⟨(R Z2188 u108 108),(R Z6278 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3211,(R (R Z7148 u10 10) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R Z651 u93 93),Z4487,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1689 65),(R (R Z5509 u29 29) u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2415,Z6726,Z2415,Z2415⟩,⟨Z3441,Z7387,Z3441,Z3441⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4819 u29 29) u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1829,Z5655,Z1829,Z1829⟩,⟨(R Z2638 u52 52),Z6849,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3645,(R Z7608 u108 108),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,(R Z7691 u28 28),(R u65 Z22 65)⟩,⟨Z976,Z4887,Z976,Z976⟩,⟨(R Z1897 u53 53),Z5710,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6888 u10 10),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨Z247,(R Z3978 u84 84),Z247,Z247⟩,⟨Z1182,(R Z5172 u84 84),Z1182,Z1182⟩,⟨(R Z2054 u56 56),Z6010,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2961 121),(R Z7062 u10 10),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4350,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1560,Z5306,Z1560,Z1560⟩,⟨Z2259,Z6426,Z2259,Z2259⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7207,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4572,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1739,(R (R Z5536 u29 29) u93 93),Z1739,Z1739⟩,⟨Z2459,Z6759,Z2459,Z2459⟩,⟨Z3509,Z7517,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,(R Z7740 u28 28),(R u1 Z41 1)⟩,⟨Z1079,(R Z5072 u84 84),Z1079,Z1079⟩,⟨Z1939,Z5742,Z1939,Z1939⟩,⟨(R u62 Z2792 62),Z6912,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4123 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5216,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u120 Z2075 120),(R Z6086 u108 108),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z3048 121),(R Z7100 u10 10),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z4392 u29 29) u93 93),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1604,Z5446,Z1604,Z1604⟩,⟨Z2334,(R Z6534 u28 28),Z2334,Z2334⟩,⟨Z3341,(R (R Z7253 u28 28) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z811,Z4674,Z811,Z811⟩,⟨Z1760,(R (R Z5567 u29 29) u93 93),Z1760,Z1760⟩,⟨(R u57 Z2515 57),Z6803,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3563,Z7547,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3822,Z7769,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1110,(R (R (R Z5108 u29 29) u84 84) u93 93),Z1110,Z1110⟩,⟨(R Z1973 u118 118),Z5817,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u117 Z2865 117),Z6983,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z334,(R Z4168 u84 84),Z334,Z334⟩,⟨Z1369,Z5245,Z1369,Z1369⟩,⟨Z2141,(R Z6166 u10 10),Z2141,Z2141⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7129 u10 10) u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u80 Z583 80),(R (R Z4420 u29 29) u93 93),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u80 Z1646 80),Z5483,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u62 Z2365 62),Z6654,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3388,Z7314,Z3388,Z3388⟩⟩,⟨⟨(R u26 Z875 26),Z4774,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u107 Z1796 107),Z5610,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2585 u58 58),Z6831,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3614,(R Z7584 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z166,Z3866,(R Z7823 u108 108),Z166⟩,⟨(R u7 Z1143 7),(R Z5140 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2010 71),Z5855,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2940 57),Z7022,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4231,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1391,Z5270,Z1391,Z1391⟩,⟨(R u107 Z2232 107),(R Z6362 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3234 u64 64),(R Z7153 u10 10),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R u14 (R Z677 u10 10) 14) u30 30),Z4506,(R (R u14 (R Z677 u10 10) 14) u30 30),(R (R u14 (R Z677 u10 10) 14) u30 30)⟩,⟨(R u65 Z1698 65),(R (R Z5514 u29 29) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2427 u43 43),(R Z6734 u10 10),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3447,Z7493,Z3447,Z3447⟩⟩,⟨⟨Z926,(R (R Z4825 u29 29) u93 93),Z926,Z926⟩,⟨(R Z1844 u52 52),Z5661,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2646 116),Z6853,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3656,(R Z7619 u108 108),Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40767 ok40767)
