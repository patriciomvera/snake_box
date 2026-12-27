import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s27940 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 109960223064122) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 8265123229802647207990) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 765696606900404250) (lf 6375989319) (lf 6375989319)) (node (lf 16040902862) (lf 118753161953300) (lf 16040902862) (lf 16040902862))) (node (node (lf 106507) (lf 126453166194790) (lf 106507) (lf 106507)) (node (lf 7583834161) (lf 136347495776314) (lf 7583834161) (lf 7583834161)) (node (lf 135254427451542) (lf 1130534361507938372) (lf 135254427451542) (lf 135254427451542)) (node (lf 3195139) (lf 8781397866791225835556) (lf 3195139) (lf 3195139))) (node (node (lf 3422773267) (lf 819740897981153308) (lf 3422773267) (lf 3422773267)) (node (lf 106115288670369) (lf 1026932872340865100) (lf 106115288670369) (lf 106115288670369)) (node (lf 12913153249393756454942) (lf 738665110377365512) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3408193)) (node (node (lf 1302559) (lf 7822284272944942678060) (lf 1302559) (lf 1302559)) (node (lf 5973352521) (lf 16845283398) (lf 5973352521) (lf 5973352521)) (node (lf 135255904018658) (lf 7969669056758351577100) (lf 135255904018658) (lf 135255904018658)) (lf 9060171787))) (node (node (node (lf 1597573) (lf 900825487650652224) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 1116992771199942710) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 137999447277600) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023603) (lf 7969741119849947774998) (lf 2023603) (lf 2023603))) (node (node (lf 95118293049477) (lf 1026915279751708696) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416606373) (lf 954868681635692608) (lf 12416606373) (lf 12416606373)) (node (lf 16711885013) (lf 5903588682303826657288) (lf 16711885013) (lf 16711885013)) (node (lf 3293453) (lf 909828290939273254) (lf 3293453) (lf 3293453))) (node (node (lf 10256632915856673923078) (lf 1116978477548388380) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 15235375299) (lf 1008922872280514644) (lf 15235375299) (lf 15235375299)) (node (lf 123710025179345) (lf 7969759126551875895304) (lf 123710025179345) (lf 123710025179345)) (lf 3342673)) (node (node (lf 14966579351) (lf 8412670155297269645356) (lf 14966579351) (lf 14966579351)) (node (lf 58829979623499) (lf 137997836664840) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121098341) (lf 6494019602851450667020) (lf 8121098341) (lf 8121098341)) (lf 126452897726488))) (node (node (node (lf 4630585349) (lf 1035937874518523976) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 109958679560250) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 138001058676774) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 6272613645666841002010) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695889) (lf 105560230330392) (lf 1695889) (lf 1695889)) (node (lf 1107986675685179542) (lf 1116998268758081600) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 122610245066955) (lf 909801896485748744) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326231) (lf 8781442906086034505770) (lf 3326231) (lf 3326231))) (node (node (lf 32437539397651) (lf 8412670146501176623132) (lf 32437539397651) (lf 32437539397651)) (node (lf 125908377247941) (lf 9150612001129799385178) (lf 125908377247941) (lf 125908377247941)) (node (lf 9445746397716005126304) (lf 7969876220142187741192) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3424613)) (node (node (lf 864779649745649808) (lf 864791188308705334) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 44535388921925) (lf 1130517865075179532) (lf 44535388921925) (lf 44535388921925)) (node (lf 13355938164705535475786) (lf 792716001010696212) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 819749699241558060))) (node (node (node (lf 581639) (lf 1117009264881107028) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 1035947767908483130) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530437) (lf 138001058758704) (lf 119311307530437) (lf 119311307530437)) (node (lf 2105595) (lf 747685503771656224) (lf 2105595) (lf 2105595))) (node (node (lf 5436088337) (lf 1117015860944044056) (lf 5436088337) (lf 5436088337)) (node (lf 4094009373) (lf 9150620998433449492552) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 6125012661583527231496) (lf 6241820749) (lf 6241820749)) (node (lf 3162411) (lf 972891881070067792) (lf 3162411) (lf 3162411))) (node (node (lf 1286173) (lf 819749694074175532) (lf 1286173) (lf 1286173)) (node (lf 44535120453701) (lf 9150621013826612281444) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307497681061) (lf 747674506507747340) (lf 130307497681061) (lf 130307497681061)) (lf 3539321)) (node (node (lf 12013854883) (lf 8412580088802280210486) (lf 12013854883) (lf 12013854883)) (node (lf 130306155323533) (lf 1130488178931875862) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906480301) (lf 999887084514967572) (lf 15906480301) (lf 15906480301)) (lf 954863185889493046)))) (node (node (node (node (lf 548871) (lf 119856096297018) (lf 548871) (lf 548871)) (node (lf 1035927981061849222) (lf 981884781841825846) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966989007) (lf 1130511268944838682) (lf 14966989007) (lf 14966989007)) (node (lf 62129856716849) (lf 6272586621870053474326) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1155211) (lf 1117019160754192486) (lf 1155211) (lf 1155211)) (node (lf 12886352044) (lf 8486403099391829803072) (lf 12886352044) (lf 12886352044)) (node (lf 53332287332425) (lf 138003608223814) (lf 53332287332425) (lf 53332287332425)) (node (lf 3318163) (lf 8781442902787499622436) (lf 3318163) (lf 3318163))) (node (node (lf 12013756563) (lf 7822239228152575868956) (lf 12013756563) (lf 12013756563)) (node (lf 140750441873584) (lf 1035940071998275660) (lf 140750441873584) (lf 140750441873584)) (node (lf 14967070927) (lf 6494001586253917896712) (lf 14967070927) (lf 14967070927)) (lf 3547567)) (node (node (lf 6375612447) (lf 864785693569187884) (lf 6375612447) (lf 6375612447)) (node (lf 119311039013061) (lf 138004682154094) (lf 119311039013061) (lf 119311039013061)) (node (lf 135255904018598) (lf 7969687071156861091852) (lf 135255904018598) (lf 135255904018598)) (lf 100064886702104))) (node (node (node (lf 1597575) (lf 1035933476472012864) (lf 1597575) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 954868679756480570) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 101553901350691461298454544) (lf 1130534359092019232) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1859795) (lf 972878684648833046) (lf 1859795) (lf 1859795))) (node (node (lf 7527046280383705464964) (lf 864791188308672536) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1507492) (lf 8486484164185122619456) (lf 1507492) (lf 1507492)) (node (lf 123709622493385) (lf 828739306377019400) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244303) (lf 909818389160575014) (lf 3244303) (lf 3244303))) (node (node (lf 18143619768341) (lf 864776897476165660) (lf 18143619768341) (lf 18143619768341)) (node (lf 55531042086981) (lf 9150611997831264501844) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025113761) (lf 7674638242969750470664) (lf 123710025113761) (lf 123710025113761)) (lf 3359067)) (node (node (lf 53328528777241) (lf 9150566939844758159404) (lf 53328528777241) (lf 53328528777241)) (node (lf 99740291179273090748661770) (lf 1130525561388253192) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 991333) (lf 7674638245168773726220) (lf 991333) (lf 991333)) (lf 136348770959384))) (node (node (node (lf 4630683653) (lf 981896878281670732) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 1035940071326974010) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 1130522264866586662) (lf 14295916739) (lf 14295916739)) (node (lf 16577781943) (lf 6272640667264605274138) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695879) (lf 1008916274136809496) (lf 1695879) (lf 1695879)) (node (lf 136902151184567) (lf 8265096218100487585864) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675162) (lf 1071931485487005704) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195163) (lf 1071950177185087530) (lf 3195163) (lf 3195163))) (node (node (lf 50031738707987) (lf 8265123215508996046876) (lf 50031738707987) (lf 50031738707987)) (node (lf 8412670172896167502018) (lf 1117012562409242714) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7181475939) (lf 972852292208869384) (lf 7181475939) (lf 7181475939)) (lf 3539307)) (node (node (lf 1008911880453079184) (lf 981884780365168694) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 42336231399437) (lf 137999044263956) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194667) (lf 972859988789870612) (lf 7584194667) (lf 7584194667)) (lf 94567329038380))) (node (node (node (lf 1122313) (lf 1117012563415990362) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 1026943867054456890) (lf 3154468903) (lf 3154468903)) (node (lf 118761551708356) (lf 1130517867491098672) (lf 118761551708356) (lf 118761551708356)) (node (lf 2105565) (lf 792721500045443104) (lf 2105565) (lf 2105565))) (node (node (lf 11879456909) (lf 126451354222616) (lf 11879456909) (lf 11879456909)) (node (lf 532539) (lf 8265096220299510841420) (lf 532539) (lf 532539)) (node (lf 14832853205) (lf 6125039683181291503624) (lf 14832853205) (lf 14832853205)) (node (lf 3309867) (lf 7969903274725300846660) (lf 3309867) (lf 3309867))) (node (node (lf 18143888187405) (lf 8043600165833586163756) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933703852103) (lf 126451354255462) (lf 48933703852103) (lf 48933703852103)) (node (lf 129757741858980) (lf 882782497342128140) (lf 129757741858980) (lf 129757741858980)) (lf 3391869)) (node (node (lf 1351717) (lf 9150449851752004452406) (lf 1351717) (lf 1351717)) (node (lf 8707800064226900869260) (lf 1130496975025029142) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211051) (lf 792724797103849492) (lf 7584211051) (lf 7584211051)) (lf 1008906381418037302)))) (node (node (node (node (lf 286739) (lf 126453166161978) (lf 286739) (lf 286739)) (node (lf 319525) (lf 1008906379606097974) (lf 319525) (lf 319525)) (node (lf 16040845519) (lf 1130522264061280282) (lf 16040845519) (lf 16040845519)) (node (lf 974947) (lf 828750302432985110) (lf 974947) (lf 974947))) (node (node (lf 1155085) (lf 136348502524016) (lf 1155085) (lf 1155085)) (node (lf 105564995944592) (lf 7822338327135587500096) (lf 105564995944592) (lf 105564995944592)) (node (lf 48933972287513) (lf 1130525565817438282) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178761) (lf 765703200816054310) (lf 3178761) (lf 3178761))) (node (node (lf 10182728842672787832836) (lf 819740901202378780) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4765294659) (lf 8265123246295321624660) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 7453232278088559411208) (lf 53332689952801) (lf 53332689952801)) (lf 3227975)) (node (node (lf 253975) (lf 900814490990870572) (lf 253975) (lf 253975)) (node (lf 118761216090308) (lf 1130488177992351752) (lf 118761216090308) (lf 118761216090308)) (node (lf 6913040457) (lf 7674566187574735667212) (lf 6913040457) (lf 6913040457)) (lf 109960491499544))) (node (node (node (lf 1335443) (lf 105562176880704) (lf 1335443) (lf 1335443)) (node (lf 11544125578) (lf 1035933474257109050) (lf 11544125578) (lf 11544125578)) (node (lf 123709085556881) (lf 138001058660388) (lf 123709085556881) (lf 123709085556881)) (node (lf 991349) (lf 8191237156723686408214) (lf 991349) (lf 991349))) (node (node (lf 385041) (lf 105557411708952) (lf 385041) (lf 385041)) (node (lf 101717107859607) (lf 8412724209487914467392) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 7674476113383164837896) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 8781559997477323096102) (lf 3178773) (lf 3178773))) (node (node (lf 48930482233367) (lf 8486403079600620503068) (lf 48930482233367) (lf 48930482233367)) (node (lf 117111747289283) (lf 1117009263874359380) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709890896033) (lf 101164197134344) (lf 123709890896033) (lf 123709890896033)) (lf 3211615)) (node (node (lf 53330676293657) (lf 1026915280154820652) (lf 53330676293657) (lf 53330676293657)) (node (lf 120410416455883) (lf 1130488178260787212) (lf 120410416455883) (lf 120410416455883)) (node (lf 925769) (lf 936849886958714892) (lf 925769) (lf 925769)) (lf 900805696709787676))) (node (node (node (lf 11074117765) (lf 1035940073810214988) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577765) (lf 981901273039798330) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728659) (lf 138001058709546) (lf 1728659) (lf 1728659)) (node (lf 136905775325369) (lf 8191102050933888303130) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1140957193) (lf 1117004865827602456) (lf 1140957193) (lf 1140957193)) (node (lf 3959840795) (lf 1008916275210747976) (lf 3959840795) (lf 3959840795)) (node (lf 1810525) (lf 828744803935240200) (lf 1810525) (lf 1810525)) (node (lf 3522845) (lf 936845484885590064) (lf 3522845) (lf 3522845))) (node (node (lf 85232590957989897410068490) (lf 8412724189696705167388) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8412670172896167501956) (lf 9150612004428334268512) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15369789603) (lf 7969903241739952013320) (lf 15369789603) (lf 15369789603)) (lf 3482023)) (node (node (lf 2886000675) (lf 100062672142390) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082829) (lf 138000118136852) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194661) (lf 765696601867108372) (lf 7584194661) (lf 7584194661)) (lf 864791193073483830))) (node (node (node (lf 4899151881) (lf 123154362925152) (lf 4899151881) (lf 4899151881)) (node (lf 7449468967) (lf 1117015860944044090) (lf 7449468967) (lf 7449468967)) (node (lf 14564352151) (lf 138002266783818) (lf 14564352151) (lf 14564352151)) (node (lf 974943) (lf 972878685319921696) (lf 974943) (lf 974943))) (node (node (lf 14026940553) (lf 774704901707366428) (lf 14026940553) (lf 14026940553)) (node (lf 483359) (lf 9150539935839179931724) (lf 483359) (lf 483359)) (node (lf 15101305037) (lf 720650711867850760) (lf 15101305037) (lf 15101305037)) (node (lf 3309873) (lf 972891874627551302) (lf 3309873) (lf 3309873))) (node (node (lf 88521223397517) (lf 918828887084318764) (lf 88521223397517) (lf 88521223397517)) (node (lf 48933166964745) (lf 137997837049864) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 972854491231715340) (lf 1892455) (lf 1892455)) (lf 3506557)) (node (node (lf 15369281699) (lf 900819988549009462) (lf 15369281699) (lf 15369281699)) (node (lf 1695823) (lf 1130514567211335702) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 972874282441244692) (lf 7584211023) (lf 7584211023)) (lf 100062672109579)))) (node (node (node (node (lf 1106053) (lf 7516667911) (lf 1106053) (lf 1106053)) (node (lf 3288637449) (lf 1035927976967716918) (lf 3288637449) (lf 3288637449)) (node (lf 62127843434569) (lf 1130494776672829472) (lf 62127843434569) (lf 62127843434569)) (node (lf 13651122103079349665842) (lf 828753600967917590) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 80999653353768227677749252) (lf 1116978477548142616) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466531) (lf 8043735284817523802176) (lf 1466531) (lf 1466531)) (node (lf 66526963769369) (lf 1130534362850115672) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178765) (lf 828759099599880230) (lf 3178765) (lf 3178765))) (node (node (lf 10182981046451145187332) (lf 918820090991296540) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 13624713411) (lf 9150566961834990714964) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738600517664) (lf 6494019600652427411464) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3195211)) (node (node (lf 10805829783) (lf 918828889097732140) (lf 10805829783) (lf 10805829783)) (node (lf 118761216090248) (lf 1130496974085505032) (lf 118761216090248) (lf 118761216090248)) (node (lf 925799) (lf 6272640659568023879692) (lf 925799) (lf 925799)) (lf 116557561364504))) (node (node (node (lf 1089541) (lf 954873081225707592) (lf 1089541) (lf 1089541)) (node (lf 26941055131685) (lf 1008916274136809530) (lf 26941055131685) (lf 26941055131685)) (node (lf 1008921229322190992) (lf 1130525563267301412) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 991351) (lf 7674755344256643710998) (lf 991351) (lf 991351))) (node (node (lf 81605370723245044590002182) (lf 7114014744) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 828762948696850582) (lf 9150611986836148224064) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12765570287955625001034) (lf 792708304429285384) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3162391) (lf 828759099868315690) (lf 3162391) (lf 3162391))) (node (node (lf 48930482233353) (lf 918820093407363100) (lf 48930482233353) (lf 48930482233353)) (node (lf 125907840344261) (lf 1008926170815397978) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345375905) (lf 1071957875511640072) (lf 141302345375905) (lf 141302345375905)) (lf 3408225)) (node (node (lf 106113677910173) (lf 9150620983040286703660) (lf 106113677910173) (lf 106113677910173)) (node (lf 981897982156300426) (lf 1130496974353940492) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 59930564976683) (lf 8781587004781436207116) (lf 59930564976683) (lf 59930564976683)) (lf 1035913685531148316))) (node (node (node (lf 1105927) (lf 1008922874092453972) (lf 1105927) (lf 1105927)) (node (lf 1062946280693907620) (lf 116555346772026) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48933972254741) (lf 1130517867088445482) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153058410315055288) (lf 882790194058133530) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 2214731785) (lf 1117009263874179096) (lf 2214731785) (lf 2214731785)) (node (lf 4094124077) (lf 1026930673720262728) (lf 4094124077) (lf 4094124077)) (node (lf 6241869853) (lf 7674521149379438624776) (lf 6241869853) (lf 6241869853)) (node (lf 3277089) (lf 936856486981271620) (lf 3277089) (lf 3277089))) (node (node (lf 8043492070650799079562) (lf 1026906484464451612) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12027736542807803314182) (lf 123152819372128) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876069) (lf 675616911396077580) (lf 1876069) (lf 1876069)) (lf 3408249)) (node (node (lf 11476967587) (lf 7527136373262611120182) (lf 11476967587) (lf 11476967587)) (node (lf 121510062301381) (lf 16844898324) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693613) (lf 792721498568917012) (lf 7315693613) (lf 7315693613)) (lf 900819990360948790))) (node (node (node (lf 900799099506311300) (lf 125353386180708) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288702993) (lf 126450951569466) (lf 3288702993) (lf 3288702993)) (node (lf 14967005335) (lf 138001863196740) (lf 14967005335) (lf 14967005335)) (node (lf 17249018049) (lf 8781587015776552484896) (lf 17249018049) (lf 17249018049))) (node (node (lf 1204243) (lf 7822194192156302082076) (lf 1204243) (lf 1204243)) (node (lf 1581121) (lf 8412724216084984234060) (lf 1581121) (lf 1581121)) (node (lf 14832738461) (lf 6125057697579801018376) (lf 14832738461) (lf 14832738461)) (lf 3244351)) (node (node (lf 120957017759898) (lf 94565114003500) (lf 120957017759898) (lf 120957017759898)) (node (lf 44535120437257) (lf 137999716098084) (lf 44535120437257) (lf 44535120437257)) (node (lf 65428391780423) (lf 6272568601973985820684) (lf 65428391780423) (lf 65428391780423)) (lf 3408255)) (node (node (lf 15369281669) (lf 8265096208204882935862) (lf 15369281669) (lf 15369281669)) (node (lf 7449747535) (lf 1130534358420930582) (lf 7449747535) (lf 7449747535)) (node (lf 16040902862) (lf 107756837699604) (lf 16040902862) (lf 16040902862)) (lf 1116992772206690358))))) (node (node (node (node (node (lf 155653) (lf 109960491499578) (lf 155653) (lf 155653)) (node (lf 127005875298467) (lf 8412697182392592056374) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731143) (lf 1130496975293464602) (lf 7449731143) (lf 7449731143)) (node (lf 16040902862) (lf 122052099489812) (lf 16040902862) (lf 16040902862))) (node (node (lf 221195) (lf 126452897808486) (lf 221195) (lf 221195)) (node (lf 91882494649641645491191824) (lf 136347495825466) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 135254830153878) (lf 138002265882694) (lf 135254830153878) (lf 135254830153878)) (node (lf 3227907) (lf 6494019616045590200356) (lf 3227907) (lf 3227907))) (node (node (lf 5570256915) (lf 7084369465202851627036) (lf 5570256915) (lf 5570256915)) (node (lf 141300197695665) (lf 1026932872743518284) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101321435) (lf 7969732104954111623176) (lf 15101321435) (lf 15101321435)) (lf 3440961)) (node (node (lf 2214846491) (lf 8265006130714777223212) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852041) (lf 138002266234954) (lf 48933703852041) (lf 48933703852041)) (node (lf 1108016365720846502) (lf 6125012663782550487052) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 85770966892568))) (node (node (node (lf 1138823) (lf 981890280943468608) (lf 1138823) (lf 1138823)) (node (lf 58827831877675) (lf 1116992771199991862) (lf 58827831877675) (lf 58827831877675)) (node (lf 53331750363153) (lf 1130514567882424352) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056419) (lf 8191102048734865047574) (lf 2056419) (lf 2056419))) (node (node (lf 112711552966797) (lf 94565516541976) (lf 112711552966797) (lf 112711552966797)) (node (lf 12349489316) (lf 9150539929242110165056) (lf 12349489316) (lf 12349489316)) (node (lf 15101272265) (lf 6124949611188743929864) (lf 15101272265) (lf 15101272265)) (node (lf 3326221) (lf 936849888703545382) (lf 3326221) (lf 3326221))) (node (node (lf 10256632915856606773254) (lf 7822284264148849655836) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1613893) (lf 9150593983432754987092) (lf 1613893) (lf 1613893)) (node (lf 141302345490649) (lf 828759097586614280) (lf 141302345490649) (lf 141302345490649)) (lf 3391829)) (node (node (lf 1318945) (lf 954857686519414828) (lf 1318945) (lf 1318945)) (node (lf 58829979639883) (lf 1130514566271811592) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584129097) (lf 7231889365801174908940) (lf 7584129097) (lf 7584129097)) (lf 9329000472))) (node (node (node (lf 1409392645) (lf 1035937874786959432) (lf 1409392645) (lf 1409392645)) (node (lf 90673421238059478307651620) (lf 954875276826345530) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5704933395) (lf 137999849930790) (lf 5704933395) (lf 5704933395)) (node (lf 2040055) (lf 828750302701420570) (lf 2040055) (lf 2040055))) (node (node (lf 1302667) (lf 105560632983576) (lf 1302667) (lf 1302667)) (node (lf 1107986125593821334) (lf 1116998268758130752) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610245066907) (lf 936823494652624904) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424537) (lf 909828291207708714) (lf 3424537) (lf 3424537))) (node (node (lf 50029725442067) (lf 8486457122796149047324) (lf 50029725442067) (lf 50029725442067)) (node (lf 117111747289221) (lf 1035947768177016922) (lf 117111747289221) (lf 117111747289221)) (node (lf 9445746397715736690848) (lf 8781532959386884407304) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3359083)) (node (node (lf 1008894837821505680) (lf 900819985864540214) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 51132727140427) (lf 1130525561656688652) (lf 51132727140427) (lf 51132727140427)) (node (lf 13355938164705535475754) (lf 101165136265236) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 819749699509993516))) (node (node (node (lf 1122439) (lf 1008926172627337306) (lf 1122439) (lf 1122439)) (node (lf 3288719399) (lf 119853881704506) (lf 3288719399) (lf 3288719399)) (node (lf 121510599237829) (lf 1130511270421233712) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056429) (lf 7674593220167616217120) (lf 2056429) (lf 2056429))) (node (node (lf 5436219409) (lf 125351439925272) (lf 5436219409) (lf 5436219409)) (node (lf 4362559543) (lf 109958679838792) (lf 4362559543) (lf 4362559543)) (node (lf 6241820701) (lf 6272586614173472079880) (lf 6241820701) (lf 6241820701)) (node (lf 3195179) (lf 999913478834339920) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236565) (lf 7084369473998944649260) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933166964805) (lf 125351842627684) (lf 48933166964805) (lf 48933166964805)) (node (lf 125909316706469) (lf 765688905285664780) (lf 125909316706469) (lf 125909316706469)) (lf 3187075)) (node (node (lf 15235080355) (lf 8486367065097252634678) (lf 15235080355) (lf 15235080355)) (node (lf 121509793800333) (lf 1130491477466808342) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307430383788) (lf 765702099425329172) (lf 130307430383788) (lf 130307430383788)) (lf 981884783385329718)))) (node (node (node (node (lf 155659) (lf 123151745236999) (lf 155659) (lf 155659)) (node (lf 126456052375686) (lf 9150566945342316298294) (lf 126456052375686) (lf 126456052375686)) (node (lf 16040730831) (lf 137999044624410) (lf 16040730831) (lf 16040730831)) (node (lf 7583965233) (lf 8191048005539336503318) (lf 7583965233) (lf 7583965233))) (node (node (lf 1269899) (lf 9329049706) (lf 1269899) (lf 1269899)) (node (lf 11879678096) (lf 900825485704495168) (lf 11879678096) (lf 11879678096)) (node (lf 66526963769429) (lf 138004682096710) (lf 66526963769429) (lf 66526963769429)) (node (lf 3350935) (lf 936838887815823396) (lf 3350935) (lf 3350935))) (node (node (lf 14161240211) (lf 8043600157037493141532) (lf 14161240211) (lf 14161240211)) (node (lf 140750441873568) (lf 112157703094348) (lf 140750441873568) (lf 140750441873568)) (node (lf 14967070879) (lf 828753600028393480) (lf 14967070879) (lf 14967070879)) (lf 3195205)) (node (node (lf 2080595991) (lf 864785693971841068) (lf 2080595991) (lf 2080595991)) (node (lf 114912455598217) (lf 1130480481410842632) (lf 114912455598217) (lf 114912455598217)) (node (lf 1108016365720846502) (lf 6272613637970259607564) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 9060171800))) (node (node (node (lf 1204363) (lf 1035933476740448320) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 981890277923356730) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123709085573325) (lf 1130494776941264932) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859763) (lf 7453367393773962166294) (lf 1859763) (lf 1859763))) (node (node (lf 7527046286980976582794) (lf 900819985864507416) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1499191) (lf 981890278997311552) (lf 1499191) (lf 1499191)) (node (lf 136903762026697) (lf 7231754255613330292744) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260687) (lf 936839987327451174) (lf 3260687) (lf 3260687))) (node (node (lf 13745439023113) (lf 864776897878818844) (lf 13745439023113) (lf 13745439023113)) (node (lf 97926681079912863791333380) (lf 1035944469642133588) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345490593) (lf 7969786148149640167432) (lf 141302345490593) (lf 141302345490593)) (lf 3391835)) (node (node (lf 53328528777233) (lf 8412724198492798189612) (lf 53328528777233) (lf 53328528777233)) (node (lf 99740291233317385855918090) (lf 1130534357481406472) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 827465) (lf 7969786150348663422988) (lf 827465) (lf 827465)) (lf 819740903148535836))) (node (node (node (lf 9463472261) (lf 1008918476045942860) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292621) (lf 112157300195386) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916691) (lf 1130525563401519142) (lf 14295916691) (lf 14295916691)) (node (lf 2023607) (lf 828753601236353050) (lf 2023607) (lf 2023607))) (node (node (lf 1695903) (lf 1035937872303685656) (lf 1695903) (lf 1695903)) (node (lf 16711688377) (lf 954873079682203720) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029609626) (lf 5903633718300100444168) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244315) (lf 936849889374634032) (lf 3244315) (lf 3244315))) (node (node (lf 85231410240267290920763402) (lf 8412697168098940895260) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7822338331541218279556) (lf 1117012562409291866) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7181492323) (lf 999873890375745544) (lf 7181492323) (lf 7181492323)) (lf 3285391)) (node (node (lf 1008911880453062800) (lf 1008906378532044854) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 44535388872717) (lf 137999446966292) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742821) (lf 999881586956746772) (lf 7315742821) (lf 7315742821)) (lf 1116987274916986924))) (node (node (node (lf 1677860873) (lf 1035951068658057312) (lf 1677860873) (lf 1677860873)) (node (lf 385067) (lf 1035951066443415610) (lf 385067) (lf 385067)) (node (lf 120960574963908) (lf 1130522265537675312) (lf 120960574963908) (lf 120960574963908)) (node (lf 1941725) (lf 7453277327278972731424) (lf 1941725) (lf 1941725))) (node (node (lf 14026940557) (lf 7517061144) (lf 14026940557) (lf 14026940557)) (node (lf 532535) (lf 8412670172889455689804) (lf 532535) (lf 532535)) (node (lf 14832853197) (lf 6493974564656153624584) (lf 14832853197) (lf 14832853197)) (node (lf 3457325) (lf 7969930296323065118788) (lf 3457325) (lf 3457325))) (node (node (lf 85837127663781805736280084) (lf 8264961094718503436332) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5436416071) (lf 1117019159479009382) (lf 5436416071) (lf 5436416071)) (node (lf 125909249589412) (lf 76970511728652) (lf 125909249589412) (lf 125909249589412)) (lf 3416479)) (node (node (lf 6778363941) (lf 7822320307239519846454) (lf 6778363941) (lf 6778363941)) (node (lf 8707854109071898132620) (lf 1130500273559961622) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856929871) (lf 792726996127137812) (lf 62129856929871) (lf 62129856929871)) (lf 1035927978913873974)))) (node (node (node (node (lf 548883) (lf 7114014727) (lf 548883) (lf 548883)) (node (lf 3288653833) (lf 9150593966940080570422) (lf 3288653833) (lf 3288653833)) (node (lf 1071978771065200842) (lf 1130525562596212762) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 974931) (lf 7231844335302459260950) (lf 974931) (lf 974931))) (node (node (lf 24740957921293) (lf 136348770959472) (lf 24740957921293) (lf 24740957921293)) (node (lf 3959840803) (lf 8265060184905422045248) (lf 3959840803) (lf 3959840803)) (node (lf 66526426865689) (lf 1130534361910591562) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211529) (lf 7453250308979743342630) (lf 3211529) (lf 3211529))) (node (node (lf 83418980732527781374738436) (lf 9150404801462079504412) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 5033730115) (lf 8412697198885266473044) (lf 5033730115) (lf 5033730115)) (node (lf 53332555735073) (lf 7674593206973476683784) (lf 53332555735073) (lf 53332555735073)) (lf 3260743)) (node (node (lf 6375596055) (lf 7822338316140471222316) (lf 6375596055) (lf 6375596055)) (node (lf 972891882211803272) (lf 1130491476527284232) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 843877) (lf 7969714092754625363980) (lf 843877) (lf 843877)) (lf 112159246352408))) (node (node (node (lf 1597587) (lf 1116998269764829248) (lf 1597587) (lf 1597587)) (node (lf 94569476931722) (lf 105560230330426) (lf 94569476931722) (lf 94569476931722)) (node (lf 1008921229322191048) (lf 137999715713060) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 958565) (lf 936831191234428950) (lf 958565) (lf 958565))) (node (node (lf 647185) (lf 109955995090968) (lf 647185) (lf 647185)) (node (lf 135802102669479) (lf 1008911877164236864) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398212635) (lf 7969624018563054534664) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195157) (lf 7969930279830390702118) (lf 3195157) (lf 3195157))) (node (node (lf 48929945346057) (lf 900805694897848348) (lf 48929945346057) (lf 48929945346057)) (node (lf 125907840311491) (lf 1117009263874408532) (lf 125907840311491) (lf 125907840311491)) (node (lf 141302345441489) (lf 936849886690279432) (lf 141302345441489) (lf 141302345441489)) (lf 3277151)) (node (node (lf 87045020344130017658339344) (lf 1026915280557473836) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 120410282221763) (lf 1130491476795719692) (lf 120410282221763) (lf 120410282221763)) (node (lf 991305) (lf 882782497476739084) (lf 991305) (lf 991305)) (lf 918820095219302428))) (node (node (node (lf 13221601413) (lf 112159515033676) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577741) (lf 1008922871206674490) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569923) (lf 1130511270018580522) (lf 14698569923) (lf 14698569923)) (node (lf 141303956054201) (lf 6494019610548032061466) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2214731789) (lf 1008922871206674456) (lf 2214731789) (lf 2214731789)) (node (lf 3959775259) (lf 9150593976835685220424) (lf 3959775259) (lf 3959775259)) (node (lf 6510321755) (lf 7231799291609604079624) (lf 6510321755) (lf 6510321755)) (node (lf 3178785) (lf 972874282441424944) (lf 3178785) (lf 3178785))) (node (node (lf 120407194837147) (lf 8486511165991677591580) (lf 120407194837147) (lf 120407194837147)) (node (lf 56630151028807) (lf 1035951066711900256) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504007363) (lf 7969930263337716285448) (lf 15504007363) (lf 15504007363)) (lf 3359091)) (node (node (lf 3422904355) (lf 100063074795574) (lf 3422904355) (lf 3422904355)) (node (lf 121509793849541) (lf 138000520839188) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584194637) (lf 84667093172244) (lf 7584194637) (lf 7584194637)) (lf 864791188308672523))) (node (node (node (lf 79791760533807327459983364) (lf 1117015861950873696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 909359) (lf 125351439925306) (lf 909359) (lf 909359)) (node (lf 16577716441) (lf 138002669437008) (lf 16577716441) (lf 16577716441)) (node (lf 909407) (lf 7674728328156437577760) (lf 909407) (lf 909407))) (node (node (lf 11879587985) (lf 7084324429206577840156) (lf 11879587985) (lf 11879587985)) (node (lf 450607) (lf 8265123241897275113548) (lf 450607) (lf 450607)) (node (lf 15101304989) (lf 7674566185375712411656) (lf 15101304989) (lf 15101304989)) (node (lf 3359035) (lf 1071971067906097222) (lf 3359035) (lf 3359035))) (node (node (lf 121506572230797) (lf 954857684640153644) (lf 121506572230797) (lf 121506572230797)) (node (lf 4899528713) (lf 137998105485324) (lf 4899528713) (lf 4899528713)) (node (lf 7449927751) (lf 999876089398591500) (lf 7449927751) (lf 7449927751)) (lf 3539325)) (node (node (lf 11611185285) (lf 9150485880549023481910) (lf 11611185285) (lf 11611185285)) (node (lf 5436465227) (lf 1130517865746268182) (lf 5436465227) (lf 5436465227)) (node (lf 7449960551) (lf 1071953475719790612) (lf 7449960551) (lf 7449960551)) (lf 100064887128118)))) (node (node (node (node (lf 1138821) (lf 9329049658) (lf 1138821) (lf 1138821)) (node (lf 401445) (lf 1035927977370370102) (lf 401445) (lf 401445)) (node (lf 53331750395977) (lf 1130496975696117792) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056439) (lf 7231871356900223533078) (lf 2056439) (lf 2056439))) (node (node (lf 81000833945388945089052676) (lf 864785690750451736) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466515) (lf 8265096213702441074752) (lf 1466515) (lf 1466515)) (node (lf 66526426767385) (lf 1130534363252768862) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195149) (lf 792724798580326438) (lf 3195149) (lf 3195149))) (node (node (lf 1237015) (lf 981870486714007580) (lf 1237015) (lf 1237015)) (node (lf 14161584323) (lf 8412724220483030745172) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738332016672) (lf 828755799051681800) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3293515)) (node (node (lf 14966595743) (lf 918828889500385324) (lf 14966595743) (lf 14966595743)) (node (lf 1663051) (lf 1130500272620437512) (lf 1663051) (lf 1663051)) (node (lf 8121016393) (lf 6494001588452941152268) (lf 8121016393) (lf 8121016393)) (lf 119855827861528))) (node (node (node (lf 872488965) (lf 981894678989979720) (lf 872488965) (lf 872488965)) (node (lf 33538393350187) (lf 1026930672914726970) (lf 33538393350187) (lf 33538393350187)) (node (lf 1008921229322158224) (lf 1130534359360454692) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147495) (lf 7969930271034297679894) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187979) (lf 7516667928) (lf 1187979) (lf 1187979)) (node (lf 1107986675685277862) (lf 1035933474928508992) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12765570287955625000986) (lf 101164196724744) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3211543) (lf 792726997603581994) (lf 3211543) (lf 3211543))) (node (node (lf 10330573015638421454868) (lf 9150503880653881835548) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 125908377215173) (lf 9150593986731289870426) (lf 125908377215173) (lf 125908377215173)) (node (lf 9445746397716005191888) (lf 882780298453483528) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3440993)) (node (node (lf 123705863954589) (lf 94565517049900) (lf 123705863954589) (lf 123705863954589)) (node (lf 981896882577490058) (lf 1130500272888872972) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 61030076801099) (lf 693636807732150292) (lf 61030076801099) (lf 61030076801099)) (lf 85771235967004))) (node (node (node (lf 73735) (lf 1035944471588290644) (lf 73735) (lf 73735)) (node (lf 1062946280693907596) (lf 116555749425210) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 102762974726248130400632900) (lf 1130522265135022122) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905708208312) (lf 972862187813519386) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 3288473609) (lf 1008926169741606936) (lf 3288473609) (lf 3288473609)) (node (lf 4094124061) (lf 9150611991234194735176) (lf 4094124061) (lf 4094124061)) (node (lf 6510321749) (lf 7969669054559328321544) (lf 6510321749) (lf 6510321749)) (node (lf 3211559) (lf 114361557975110) (lf 3211559) (lf 3211559))) (node (node (lf 981871590655615114) (lf 1035913683719208988) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12027736546106405347334) (lf 1117015860944126048) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7315693637) (lf 693631310173995020) (lf 7315693637) (lf 7315693637)) (lf 3424633)) (node (node (lf 12013838499) (lf 7822284278442500816950) (lf 12013838499) (lf 12013838499)) (node (lf 130306155323589) (lf 138002265882644) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315497005) (lf 101165807435796) (lf 7315497005) (lf 7315497005)) (lf 918834388602028086))) (node (node (node (lf 109960357789828) (lf 125353654616164) (lf 109960357789828) (lf 109960357789828)) (node (lf 7583703085) (lf 126451354222650) (lf 7583703085) (lf 7583703085)) (node (lf 135254830153938) (lf 1130517868833275972) (lf 135254830153938) (lf 135254830153938)) (node (lf 17248821441) (lf 6272640672762163413028) (lf 17248821441) (lf 17248821441))) (node (node (lf 1543675923) (lf 8043555121041219354652) (lf 1543675923) (lf 1543675923)) (node (lf 4362575921) (lf 8486511192379956658252) (lf 4362575921) (lf 4362575921)) (node (lf 1826911) (lf 6272631650169745866760) (lf 1826911) (lf 1826911)) (lf 3277119)) (node (node (lf 990879889489084556) (lf 94565516656684) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5973286981) (lf 137999850315814) (lf 5973286981) (lf 5973286981)) (node (lf 61029808136231) (lf 7231799293808627335180) (lf 61029808136231) (lf 61029808136231)) (lf 3506559)) (node (node (lf 1026915284114751620) (lf 8412670160794827784246) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302214727) (lf 1130491477735243802) (lf 5302214727) (lf 5302214727)) (node (lf 1958118) (lf 909834881834975252) (lf 1958118) (lf 1958118)) (lf 1116992772475125814))))) (node (node (node (node (node (lf 286725) (lf 116557292929082) (lf 286725) (lf 286725)) (node (lf 100066766635142) (lf 8486484158687564480566) (lf 100066766635142) (lf 100066766635142)) (node (lf 7449862223) (lf 1130500273828397082) (lf 7449862223) (lf 7449862223)) (node (lf 7584211025) (lf 936859778536783892) (lf 7584211025) (lf 7584211025))) (node (node (lf 352267) (lf 126453166243942) (lf 352267) (lf 352267)) (node (lf 106114751766673) (lf 7822320312737077985344) (lf 106114751766673) (lf 106114751766673)) (node (lf 135254830104726) (lf 138002668585030) (lf 135254830104726) (lf 135254830104726)) (node (lf 3252619) (lf 7969759141945038684196) (lf 3252619) (lf 3252619))) (node (node (lf 10403111059) (lf 7379517370382741323804) (lf 10403111059) (lf 10403111059)) (node (lf 141300197695649) (lf 9150611993433217990732) (lf 141300197695649) (lf 141300197695649)) (node (lf 15101321423) (lf 8781388844198808289288) (lf 15101321423) (lf 15101321423)) (lf 3506497)) (node (node (lf 2214846487) (lf 8412580083304722071596) (lf 2214846487) (lf 2214846487)) (node (lf 5436416009) (lf 138002668888144) (lf 5436416009) (lf 5436416009)) (node (lf 130857387704486) (lf 6272586616372495335436) (lf 130857387704486) (lf 130857387704486)) (lf 85771235328024))) (node (node (node (lf 1204359) (lf 981890281211904064) (lf 1204359) (lf 1204359)) (node (lf 58827831894059) (lf 900825483422728250) (lf 58827831894059) (lf 58827831894059)) (node (lf 101553310987325458780586000) (lf 1130517866417356832) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056403) (lf 7453250300183650320406) (lf 2056403) (lf 2056403))) (node (node (lf 6346382602072256233604) (lf 1116987273641295896) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1507506) (lf 8265123235300205346880) (lf 1507506) (lf 1507506)) (node (lf 16711950553) (lf 6272523563778688778248) (lf 16711950553) (lf 16711950553)) (node (lf 3162383) (lf 882796791127900198) (lf 3162383) (lf 3162383))) (node (node (lf 12282159251) (lf 8043645193033766928412) (lf 12282159251) (lf 12282159251)) (node (lf 46734412161093) (lf 1026937270387376212) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025179297) (lf 7231916385199915925512) (lf 123710025179297) (lf 123710025179297)) (lf 3424597)) (node (node (lf 53328528793629) (lf 9150539918246993887276) (lf 53328528793629) (lf 53328528793629)) (node (lf 58829979607107) (lf 1130517864806744072) (lf 58829979607107) (lf 58829979607107)) (node (lf 925797) (lf 7453250294686092181516) (lf 925797) (lf 925797)) (lf 9060614168))) (node (node (node (lf 2483134469) (lf 109960223391816) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238059478307651596) (lf 981896874993221690) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1745107) (lf 1130514568285077542) (lf 1745107) (lf 1745107)) (node (lf 16712130743) (lf 720660607472500762) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695883) (lf 1116998268757737496) (lf 1695883) (lf 1695883)) (node (lf 12953526455) (lf 918844282663174216) (lf 12953526455) (lf 12953526455)) (node (lf 122610245001371) (lf 972852292208459784) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490073) (lf 936849888971980842) (lf 3490073) (lf 3490073))) (node (node (lf 50031738724379) (lf 954848890426392604) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840311429) (lf 1035947768579670106) (lf 125907840311429) (lf 125907840311429)) (node (lf 9445746396616225063072) (lf 909801896486158344) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3391851)) (node (node (lf 1008911880453079196) (lf 918834384642457654) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 44535388921869) (lf 1130534357749841932) (lf 44535388921869) (lf 44535388921869)) (node (lf 13355938164705535279146) (lf 82468069883924) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 94561892663303))) (node (node (node (lf 1237127) (lf 1035947770123173978) (lf 1237127) (lf 1237127)) (node (lf 401455) (lf 119854284357690) (lf 401455) (lf 401455)) (node (lf 990910679573217476) (lf 138000521019440) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2056413) (lf 8191102054232423186464) (lf 2056413) (lf 2056413))) (node (node (lf 9731940489) (lf 125351842578456) (lf 9731940489) (lf 9731940489)) (node (lf 4362559535) (lf 1117002666804641864) (lf 4362559535) (lf 4362559535)) (node (lf 6241755165) (lf 693629114103578632) (lf 6241755165) (lf 6241755165)) (node (lf 3244331) (lf 936856480001867844) (lf 3244331) (lf 3244331))) (node (node (lf 18143888236557) (lf 7379517379178834346028) (lf 18143888236557) (lf 18143888236557)) (node (lf 4899528773) (lf 1117018059967381604) (lf 4899528773) (lf 4899528773)) (node (lf 130307497435301) (lf 792710503452540940) (lf 130307497435301) (lf 130307497435301)) (lf 3219847)) (node (node (lf 12013887651) (lf 864791191127326774) (lf 12013887651) (lf 12013887651)) (node (lf 8707854109071898132676) (lf 1130493676490096662) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 792723697592205332) (lf 1957999) (lf 1957999)) (lf 981884783653765174)))) (node (node (node (node (lf 286731) (lf 125353654517818) (lf 286731) (lf 286731)) (node (lf 3288653861) (lf 8412724203990356328502) (lf 3288653861) (lf 3288653861)) (node (lf 14966972619) (lf 1130514567479771162) (lf 14966972619) (lf 14966972619)) (node (lf 13577312605488510795824) (lf 6125039690877872898070) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1400971) (lf 136348502524010) (lf 1400971) (lf 1400971)) (node (lf 105564995944592) (lf 900825486107148352) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332287332377) (lf 1130517869235929162) (lf 53332287332377) (lf 53332287332377)) (node (lf 3482023) (lf 6494019617145101828134) (lf 3482023) (lf 3482023))) (node (node (lf 945853788618670227) (lf 8264961085922410414108) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 140750441808032) (lf 1117004865827848268) (lf 140750441808032) (lf 140750441808032)) (node (lf 1008928926708908190) (lf 7231871349203642138632) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3162439)) (node (node (lf 253979) (lf 9150449846254446313516) (lf 253979) (lf 253979)) (node (lf 119310502109321) (lf 137997836255240) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584145509) (lf 6493974566855176880140) (lf 7584145509) (lf 7584145509)) (lf 105562176487448))) (node (node (node (lf 1335435) (lf 105562176831552) (lf 1335435) (lf 1335435)) (node (lf 90068884532267570048622602) (lf 1008911876090232890) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 123709085573321) (lf 1130496975964553252) (lf 123709085573321) (lf 123709085573321)) (node (lf 1728691) (lf 7674728322658879438870) (lf 1728691) (lf 1728691))) (node (node (lf 7527046286980775231620) (lf 981884780365135896) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3691307031) (lf 981890279399964736) (lf 3691307031) (lf 3691307031)) (node (lf 136904298930377) (lf 630578719320277000) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293455) (lf 972868784883286054) (lf 3293455) (lf 3293455))) (node (node (lf 48929945346069) (lf 9150449837458353291292) (lf 48929945346069) (lf 48929945346069)) (node (lf 117111478853827) (lf 1035944470044786772) (lf 117111478853827) (lf 117111478853827)) (node (lf 123709890961617) (lf 8781442887394336833544) (lf 123709890961617) (lf 123709890961617)) (lf 3473755)) (node (node (lf 53330676293661) (lf 9150593961442522431532) (lf 53330676293661) (lf 53330676293661)) (node (lf 99740291233317385788735498) (lf 137998104690700) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121098313) (lf 8781442889593360089100) (lf 8121098313) (lf 8121098313)) (lf 819740903416971292))) (node (node (node (lf 11074084997) (lf 1026932874287022156) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 112157702848570) (lf 95119232770189) (lf 95119232770189)) (node (lf 1794259) (lf 1130534359494672422) (lf 1794259) (lf 1794259)) (node (lf 2039929) (lf 747682205236772890) (lf 2039929) (lf 2039929))) (node (node (lf 927828394321723526) (lf 109958679560216) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 136352328261814) (lf 9150539933640156676168) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224362949183415074970) (lf 6124994647185017716744) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277083) (lf 882802288686039088) (lf 3277083) (lf 3277083))) (node (node (lf 85232590831888008332066826) (lf 981870488190664732) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8412670170696942895236) (lf 1026943867457142880) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504023779) (lf 1071931485487415304) (lf 15504023779) (lf 15504023779)) (lf 3408241)) (node (node (lf 1335331) (lf 1026920777309962294) (lf 1335331) (lf 1335331)) (node (lf 114912724082885) (lf 137999715434516) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742797) (lf 720660604922314772) (lf 7315742797) (lf 7315742797)) (lf 100064618299446))) (node (node (node (lf 40133852274697) (lf 1035951068926492768) (lf 40133852274697) (lf 40133852274697)) (node (lf 7449468971) (lf 123152416636986) (lf 7449468971) (lf 7449468971)) (node (lf 120960776315076) (lf 1130525564072607792) (lf 120960776315076) (lf 120960776315076)) (node (lf 140754267504860) (lf 7674638256163890004000) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 10805715081) (lf 136347495776280) (lf 10805715081) (lf 10805715081)) (node (lf 483383) (lf 8486457149184428113996) (lf 483383) (lf 483383)) (node (lf 14832853149) (lf 828750301493461000) (lf 14832853149) (lf 14832853149)) (node (lf 3522861) (lf 8191327254005001420868) (lf 3522861) (lf 3522861))) (node (node (lf 85837127663780156267462668) (lf 819749697698054188) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 44535120453641) (lf 1117019159479058534) (lf 44535120453641) (lf 44535120453641)) (node (lf 1062975421309026468) (lf 909804095509004300) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3441021)) (node (node (lf 11611185315) (lf 8265042165009354391606) (lf 11611185315) (lf 11611185315)) (node (lf 8707854107422429315212) (lf 138001058545686) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856929839) (lf 882802288551657492) (lf 62129856929839) (lf 62129856929839)) (lf 1035927979182309430)))) (node (node (node (node (lf 548899) (lf 9060565050) (lf 548899) (lf 548899)) (node (lf 401447) (lf 1026920778115612726) (lf 401447) (lf 401447)) (node (lf 1712209) (lf 1130534358689366042) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 7969714098252183502870) (lf 811091) (lf 811091))) (node (node (lf 24740957888517) (lf 774704900767711256) (lf 24740957888517) (lf 24740957888517)) (node (lf 3959840787) (lf 918839884616663104) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769417) (lf 1130525566220091472) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227913) (lf 8191120071929467584550) (lf 3227913) (lf 3227913))) (node (node (lf 10182981044251920580612) (lf 864776894657544220) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 5033746499) (lf 981901274113589332) (lf 5033746499) (lf 5033746499)) (node (lf 53332287299617) (lf 7969741112153366380552) (lf 53332287299617) (lf 53332287299617)) (lf 3342663)) (node (node (lf 778271) (lf 8043699245025388494892) (lf 778271) (lf 778271)) (node (lf 114362699776136) (lf 1130493675550572552) (lf 114362699776136) (lf 114362699776136)) (node (lf 8121098343) (lf 8781370831999322030092) (lf 8121098343) (lf 8121098343)) (lf 112159514787864))) (node (node (node (lf 1597603) (lf 1116998270033264704) (lf 1597603) (lf 1597603)) (node (lf 11476942986) (lf 105560632983610) (lf 11476942986) (lf 11476942986)) (node (lf 8265082710607389065360) (lf 1130514568150859812) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 958549) (lf 972859988790263830) (lf 958549) (lf 958549))) (node (node (lf 647199) (lf 119852807700504) (lf 647199) (lf 647199)) (node (lf 100617327796375) (lf 9150593972437638709312) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909840411) (lf 720650709317615624) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 8781587019075087368230) (lf 3227925) (lf 3227925))) (node (node (lf 18143619751945) (lf 7822338307344378200092) (lf 18143619751945) (lf 18143619751945)) (node (lf 125908377182403) (lf 8412724223781565628506) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709622460577) (lf 972878683709308936) (lf 123709622460577) (lf 123709622460577)) (lf 3318163)) (node (node (lf 87046200935750735069642768) (lf 1035922479409578028) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8043708269824413548682) (lf 1130493675819008012) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030211084363) (lf 7969876222341210996748) (lf 61030211084363) (lf 61030211084363)) (lf 981870490002604060))) (node (node (node (lf 13221798021) (lf 1117004866834595916) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 1026937269984591930) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569875) (lf 138000118366250) (lf 14698569875) (lf 14698569875)) (node (lf 140754200477912) (lf 828755800259641370) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 3288473613) (lf 1035944469373550616) (lf 3288473613) (lf 3288473613)) (node (lf 11584825526706189451290) (lf 8486529204579442917448) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6241869909) (lf 675614715594063880) (lf 6241869909) (lf 6241869909)) (node (lf 3211553) (lf 7969930285327948841008) (lf 3211553) (lf 3211553))) (node (node (lf 120407060603027) (lf 1008892085954936860) (lf 120407060603027) (lf 120407060603027)) (node (lf 12027628456416746422278) (lf 1035951067114553440) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15504007331) (lf 8191291192222633558024) (lf 15504007331) (lf 15504007331)) (lf 3252619)) (node (node (lf 6644129827) (lf 1116992771199549494) (lf 6644129827) (lf 6644129827)) (node (lf 130305886871749) (lf 16845832212) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584194605) (lf 972862187813158932) (lf 7584194605) (lf 7584194605)) (lf 864791193341919286))) (node (node (node (lf 79174032212100) (lf 1035953267681312868) (lf 79174032212100) (lf 79174032212100)) (node (lf 4362477615) (lf 125351842578490) (lf 4362477615) (lf 4362477615)) (node (lf 14967054487) (lf 138003608961118) (lf 14967054487) (lf 14967054487)) (node (lf 210014640652382) (lf 8781532972581023940640) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14027071633) (lf 7379472334386467536924) (lf 14027071633) (lf 14027071633)) (node (lf 450591) (lf 8412697194487219961932) (lf 450591) (lf 450591)) (node (lf 14832804045) (lf 7969714090555602108424) (lf 14832804045) (lf 14832804045)) (node (lf 3522875) (lf 8191327260602071187536) (lf 3522875) (lf 3522875))) (node (node (lf 121506840682637) (lf 981879282807029804) (lf 121506840682637) (lf 121506840682637)) (node (lf 48933703852101) (lf 137998776573974) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927719) (lf 1071933684510261260) (lf 7449927719) (lf 7449927719)) (lf 3359103)) (node (node (lf 15369347237) (lf 918834387058524214) (lf 15369347237) (lf 15369347237)) (node (lf 5436465223) (lf 1130522263792844822) (lf 5436465223) (lf 5436465223)) (node (lf 7449960527) (lf 114361557975060) (lf 7449960527) (lf 7449960527)) (lf 100064618741814)))) (node (node (node (node (lf 1204357) (lf 136348502523962) (lf 1204357) (lf 1204357)) (node (lf 303113) (lf 9150620988537844842550) (lf 303113) (lf 303113)) (node (lf 62127843418185) (lf 1130500274231050272) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023651) (lf 747680006213517334) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017446539126980612) (lf 900814488306286616) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388643) (lf 8412670166292385923136) (lf 12282388643) (lf 12282388643)) (node (lf 15101272277) (lf 630578715964833800) (lf 15101272277) (lf 15101272277)) (node (lf 3244301) (lf 7969786164642314584102) (lf 3244301) (lf 3244301))) (node (node (lf 84022336846697872777953286) (lf 85769020981276) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15235326147) (lf 8486511196778003169364) (lf 15235326147) (lf 15235326147)) (node (lf 12986944727638820388896) (lf 7231889363602151653384) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3178833)) (node (node (lf 10671579287) (lf 8043735273822407524396) (lf 10671579287) (lf 10671579287)) (node (lf 50033081294923) (lf 138001058430984) (lf 50033081294923) (lf 50033081294923)) (node (lf 991335) (lf 828753600296828940) (lf 991335) (lf 991335)) (lf 123154362794008))) (node (node (node (lf 1409359877) (lf 1008916276754251848) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 1035937872303685690) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008921229187940496) (lf 1130496976098770982) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8121147447) (lf 8781587010278994346006) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187975) (lf 136347495383064) (lf 1187975) (lf 1187975)) (node (lf 1107986675685277846) (lf 9150620994035402981440) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12765561280206010400794) (lf 882780298318872584) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227927) (lf 7453277332776530870314) (lf 3227927) (lf 3227927))) (node (node (lf 10330573015638421438472) (lf 8043735265026314502172) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 117111478853765) (lf 8486529214475047567450) (lf 117111478853765) (lf 117111478853765)) (node (lf 8302034753247350751392) (lf 7453367386077380771848) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3490145)) (node (node (lf 123708011454623) (lf 1116987273641803820) (lf 123708011454623) (lf 123708011454623)) (node (lf 981897982089117834) (lf 137998105100300) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61030076604459) (lf 747680004065902612) (lf 61030076604459) (lf 61030076604459)) (lf 85770967580700))) (node (node (node (lf 188423) (lf 116557561544788) (lf 188423) (lf 188423)) (node (lf 1062944631225090188) (lf 1117009263874179130) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974726248130400632852) (lf 1130525563669954602) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056411) (lf 6494001599448057430048) (lf 2056411) (lf 2056411))) (node (node (lf 5435957257) (lf 1035951066443415576) (lf 5435957257) (lf 5435957257)) (node (lf 4362575917) (lf 1035937872572366920) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 8191029983444245594120) (lf 6510321741) (lf 6510321741)) (node (lf 3227943) (lf 118759604551750) (lf 3227943) (lf 3227943))) (node (node (lf 981870491076804746) (lf 9150620974244193681436) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12027736546106338197510) (lf 1117015860944175200) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6778560549) (lf 720652908340871180) (lf 6778560549) (lf 6778560549)) (lf 3449251)) (node (node (lf 15235063971) (lf 8043645207327418089526) (lf 15235063971) (lf 15235063971)) (node (lf 114912724033677) (lf 138003608223764) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 87965628104724) (lf 15906676941) (lf 15906676941)) (lf 918834388870463542))) (node (node (node (lf 109960827576454) (lf 1117018060974129252) (lf 109960827576454) (lf 109960827576454)) (node (lf 62126769446957) (lf 1117019159478976570) (lf 62126769446957) (lf 62126769446957)) (node (lf 122060287918230) (lf 1130522266879852612) (lf 122060287918230) (lf 122060287918230)) (node (lf 141303889002688) (lf 6494001601647080685604) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1812111379) (lf 8264916049926136627228) (lf 1812111379) (lf 1812111379)) (node (lf 4362477601) (lf 1008918474234003532) (lf 4362477601) (lf 4362477601)) (node (lf 6510338139) (lf 6493992579054663139336) (lf 6510338139) (lf 6510338139)) (lf 3309887)) (node (node (lf 120956816408716) (lf 1116987273641410604) (lf 120956816408716) (lf 120956816408716)) (node (lf 48933166948361) (lf 138000118751274) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407143526567) (lf 7453160222693544607756) (lf 131407143526567) (lf 131407143526567)) (lf 9059893259)) (node (node (lf 1368103) (lf 954863184077553718) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 1130493676758532122) (lf 6375989323) (lf 6375989323)) (node (lf 16040902862) (lf 936856480001851412) (lf 16040902862) (lf 16040902862)) (lf 105557411708935))))) (node (node (node (node (node (lf 548869) (lf 119855827861562) (lf 548869) (lf 548869)) (node (lf 126455045701766) (lf 981884781439172662) (lf 126455045701766) (lf 126455045701766)) (node (lf 14027448523) (lf 138001058578458) (lf 14027448523) (lf 14027448523)) (node (lf 7584210993) (lf 5903651740395191353366) (lf 7584210993) (lf 7584210993))) (node (node (lf 614411) (lf 1117019160485757030) (lf 614411) (lf 614411)) (node (lf 105564995944592) (lf 8412616123096857378880) (lf 105564995944592) (lf 105564995944592)) (node (lf 1777753) (lf 138003205521478) (lf 1777753) (lf 1777753)) (node (lf 3293443) (lf 7969786163542802956324) (lf 3293443) (lf 3293443))) (node (node (lf 12013723795) (lf 7527091322972686172188) (lf 12013723795) (lf 12013723795)) (node (lf 141300197630113) (lf 1035940071595622476) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101321375) (lf 6272640657369000624136) (lf 15101321375) (lf 15101321375)) (lf 3522881)) (node (node (lf 270367) (lf 8486367059599694495788) (lf 270367) (lf 270367)) (node (lf 5973286921) (lf 138003608412254) (lf 5973286921) (lf 5973286921)) (node (lf 135255434215590) (lf 693631313126834188) (lf 135255434215590) (lf 135255434215590)) (lf 100064618266648))) (node (node (node (lf 1335431) (lf 1026926277485690944) (lf 1335431) (lf 1335431)) (node (lf 58827831861283) (lf 918839882200645690) (lf 58827831861283) (lf 58827831861283)) (node (lf 101553901283135817486237712) (lf 1130525562998865952) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056371) (lf 936849887629803542) (lf 2056371) (lf 2056371))) (node (node (lf 7526974222789667537028) (lf 100059450884120) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1458340) (lf 8412697187890150195264) (lf 1458340) (lf 1458340)) (node (lf 16711885001) (lf 6493884492663606050824) (lf 16711885001) (lf 16711885001)) (node (lf 3211535) (lf 7969876236634862157862) (lf 3211535) (lf 3211535))) (node (node (lf 819742003734659206) (lf 8265006121918684200988) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 55531042054213) (lf 1026937270790029396) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345490641) (lf 792708305905909768) (lf 141302345490641) (lf 141302345490641)) (lf 3490133)) (node (node (lf 35736342732825) (lf 8265123224305089069100) (lf 35736342732825) (lf 35736342732825)) (node (lf 99739700883462732043010058) (lf 1130522262853320712) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121000009) (lf 7969759128750899150860) (lf 8121000009) (lf 8121000009)) (lf 136348502523928))) (node (node (node (lf 4630618117) (lf 1117002667811340360) (lf 4630618117) (lf 4630618117)) (node (lf 90673421238059478307602444) (lf 1008918473160097850) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698586323) (lf 1130517866820010022) (lf 14698586323) (lf 14698586323)) (node (lf 2023655) (lf 7969714100451206758426) (lf 2023655) (lf 2023655))) (node (node (lf 1302663) (lf 954873077803057176) (lf 1302663) (lf 1302663)) (node (lf 16711622839) (lf 9150503904843137646664) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675210) (lf 999873890375335944) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162395) (lf 1071957877793341482) (lf 3162395) (lf 3162395))) (node (node (lf 50031738740763) (lf 9150539909450900865052) (lf 50031738740763) (lf 50031738740763)) (node (lf 125908377182341) (lf 119854284488794) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859683) (lf 936823494653034504) (lf 1859683) (lf 1859683)) (lf 3457387)) (node (node (lf 8265006124671624773776) (lf 954863182198292534) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 59928551710789) (lf 137998775795732) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 936831191234035732) (lf 1941613) (lf 1941613)) (lf 94567328989228))) (node (node (node (lf 1368199) (lf 119856096428122) (lf 1368199) (lf 1368199)) (node (lf 7449485359) (lf 1117012562409111610) (lf 7449485359) (lf 7449485359)) (node (lf 120960776315090) (lf 1130514568956166192) (lf 120960776315090) (lf 120960776315090)) (node (lf 2105581) (lf 7231916398394055458848) (lf 2105581) (lf 2105581))) (node (node (lf 10805715085) (lf 1117018059967332376) (lf 10805715085) (lf 10805715085)) (node (lf 4362559519) (lf 8043735291414593568844) (lf 4362559519) (lf 4362559519)) (node (lf 15101305051) (lf 6051252706886319079432) (lf 15101305051) (lf 15101305051)) (node (lf 3260715) (lf 972885277557702724) (lf 3260715) (lf 3260715))) (node (node (lf 15944730714125) (lf 7822239236948668891180) (lf 15944730714125) (lf 15944730714125)) (node (lf 40136939708425) (lf 1117018059967430756) (lf 40136939708425) (lf 40136939708425)) (node (lf 129757741859012) (lf 101164465160204) (lf 129757741859012) (lf 129757741859012)) (lf 3375485)) (node (node (lf 15235113123) (lf 864791191529979958) (lf 15235113123) (lf 15235113123)) (node (lf 8117504253868195217548) (lf 1130494776001740822) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856929895) (lf 765703198936973332) (lf 62129856929895) (lf 62129856929895)) (lf 1008906381149601846)))) (node (node (node (node (lf 548875) (lf 126452897726522) (lf 548875) (lf 548875)) (node (lf 2617548809) (lf 1008906379203444790) (lf 2617548809) (lf 2617548809)) (node (lf 16040714443) (lf 1130517866014703642) (lf 16040714443) (lf 16040714443)) (node (lf 958563) (lf 6493974572352735019030) (lf 958563) (lf 958563))) (node (node (lf 1663115) (lf 136348770959466) (lf 1663115) (lf 1663115)) (node (lf 12886352016) (lf 9150485886046581620800) (lf 12886352016) (lf 12886352016)) (node (lf 66526426865737) (lf 1130522267282505802) (lf 66526426865737) (lf 66526426865737)) (node (lf 3514795) (lf 828755801064947750) (lf 3514795) (lf 3514795))) (node (node (lf 46731190542357) (lf 8486322014807327686684) (lf 46731190542357) (lf 46731190542357)) (node (lf 1597507) (lf 1117004865827897420) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 747672309632122888) (lf 1843297) (lf 1843297)) (lf 3211591)) (node (node (lf 6375596059) (lf 900814490588217388) (lf 6375596059) (lf 6375596059)) (node (lf 119311039013001) (lf 1130485978969063432) (lf 119311039013001) (lf 119311039013001)) (node (lf 8121016421) (lf 720652910891106316) (lf 8121016421) (lf 8121016421)) (lf 109960223064088))) (node (node (node (lf 1597579) (lf 105560230330379) (lf 1597579) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 1026926274868150330) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085556937) (lf 1130500274499485732) (lf 123709085556937) (lf 123709085556937)) (node (lf 1126035161941164210) (lf 7969876227838769135638) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 253969) (lf 100062672109592) (lf 253969) (lf 253969)) (node (lf 101717107957927) (lf 9150566950839874437184) (lf 101717107957927) (lf 101717107957927)) (node (lf 1117015867454554312) (lf 7453115184498247565320) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326223) (lf 1071947978161831974) (lf 3326223) (lf 3326223))) (node (node (lf 18143619768329) (lf 8043681221830785957916) (lf 18143619768329) (lf 18143619768329)) (node (lf 125907571876035) (lf 116555749605460) (lf 125907571876035) (lf 125907571876035)) (node (lf 123709890961569) (lf 882806691161735176) (lf 123709890961569) (lf 123709890961569)) (lf 3490139)) (node (node (lf 53328528744465) (lf 8486529189186280128556) (lf 53328528744465) (lf 53328528744465)) (node (lf 113813212455107) (lf 1130485979237498892) (lf 113813212455107) (lf 113813212455107)) (node (lf 991345) (lf 909828289194442764) (lf 991345) (lf 991345)) (lf 85770967138332))) (node (node (node (lf 13221568645) (lf 1035940073541779532) (lf 13221568645) (lf 13221568645)) (node (lf 97318390243469) (lf 1117004865827602490) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728707) (lf 1130500274902138922) (lf 1728707) (lf 1728707)) (node (lf 1693419988264583256) (lf 7453232287984164061210) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187857) (lf 1117002666804314136) (lf 1187857) (lf 1187857)) (node (lf 4094124059) (lf 981894677446475848) (lf 4094124059) (lf 4094124059)) (node (lf 9224371956382669815962) (lf 6493929528659879837704) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293467) (lf 7969876242132420296752) (lf 3293467) (lf 3293467))) (node (node (lf 85232590957989897477251082) (lf 9150566931048665137180) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8412670172895966150788) (lf 1026943867859796064) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789635) (lf 7674755336560062316552) (lf 15369789635) (lf 15369789635)) (lf 3457393)) (node (node (lf 2885984291) (lf 1035927976698921014) (lf 2885984291) (lf 2885984291)) (node (lf 130306155323595) (lf 137999849668628) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742765) (lf 747682203089190932) (lf 7315742765) (lf 7315742765)) (lf 100064886734902))) (node (node (node (lf 4899086345) (lf 123154631311456) (lf 4899086345) (lf 4899086345)) (node (lf 385063) (lf 123152819290170) (lf 385063) (lf 385063)) (node (lf 14967054547) (lf 1130534360165761072) (lf 14967054547) (lf 14967054547)) (node (lf 974959) (lf 936849888300892192) (lf 974959) (lf 974959))) (node (node (lf 11879456905) (lf 136347495825432) (lf 11879456905) (lf 11879456905)) (node (lf 483375) (lf 954875278705459276) (lf 483375) (lf 483375)) (node (lf 15101305045) (lf 7231844327605877866504) (lf 15101305045) (lf 15101305045)) (node (lf 3244337) (lf 1071967769371164742) (lf 3244337) (lf 3244337))) (node (node (lf 85837127663781805736230924) (lf 864785690750566444) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5973286983) (lf 136347495825514) (lf 5973286983) (lf 5973286983)) (node (lf 129757741613220) (lf 936825693675880460) (lf 129757741613220) (lf 129757741613220)) (lf 3473789)) (node (node (lf 125905692565667) (lf 8486403093894271664182) (lf 125905692565667) (lf 125905692565667)) (node (lf 8707854109071898083468) (lf 137998776188950) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211047) (lf 96761721258004) (lf 7584211047) (lf 7584211047)) (lf 100064618692662)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9329000506) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319497) (lf 9150611981338590085174) (lf 319497) (lf 319497)) (node (lf 53331750412361) (lf 1130493677161185312) (lf 53331750412361) (lf 53331750412361)) (node (lf 811059) (lf 8191075027137100775446) (lf 811059) (lf 811059))) (node (node (lf 42334217805837) (lf 85769423388696) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499315) (lf 9150503900445091135552) (lf 1499315) (lf 1499315)) (node (lf 53332287234073) (lf 1130534362313244752) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260681) (lf 8781415882289246978086) (lf 3260681) (lf 3260681))) (node (node (lf 10182981046450943836164) (lf 900805692213379100) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 5570617411) (lf 981901274516242516) (lf 5570617411) (lf 5570617411)) (node (lf 12986944728738600517712) (lf 8781397851398063046664) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162443)) (node (node (lf 10805829787) (lf 8265060173910305767468) (lf 10805829787) (lf 10805829787)) (node (lf 118760746287240) (lf 1130494775062216712) (lf 118760746287240) (lf 118760746287240)) (node (lf 7584145481) (lf 7969732107153134878732) (lf 7584145481) (lf 7584145481)) (lf 116557292929048))) (node (node (node (lf 7158066364012550996100) (lf 918844284206678088) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 1116998268757737530) (lf 1417261) (lf 1417261)) (node (lf 941365585509941392) (lf 1130517866685792292) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023543) (lf 999881586957139990) (lf 2023543) (lf 2023543))) (node (node (lf 647215) (lf 125351036928024) (lf 647215) (lf 647215)) (node (lf 135801968320663) (lf 1026926275673751616) (lf 135801968320663) (lf 135801968320663)) (node (lf 50033349713947) (lf 747672307484491784) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277077) (lf 8191327237512327004198) (lf 3277077) (lf 3277077))) (node (node (lf 48929945329673) (lf 8265060165114212745244) (lf 48929945329673) (lf 48929945329673)) (node (lf 117111747322053) (lf 1008926170412744794) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345441441) (lf 999900281473581064) (lf 141302345441441) (lf 141302345441441)) (lf 3342687)) (node (node (lf 87046201075363972919820304) (lf 1035922479812231212) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 927853687049044106) (lf 1130494775330652172) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030211084331) (lf 936825693676290060) (lf 61030211084331) (lf 61030211084331)) (lf 1035913685262712860))) (node (node (node (lf 882795696314450053) (lf 1008922873824018516) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 792728653582860428) (lf 1035944469373550650) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1744981) (lf 1130514568553513002) (lf 1744981) (lf 1744981)) (node (lf 140754200477880) (lf 936849887898239002) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5435957261) (lf 116555749425176) (lf 5435957261) (lf 5435957261)) (node (lf 4362575931) (lf 1026930673317609544) (lf 4362575931) (lf 4362575931)) (node (lf 6241869901) (lf 7453160220494521352200) (lf 6241869901) (lf 6241869901)) (node (lf 3244321) (lf 8191327243009885143088) (lf 3244321) (lf 3244321))) (node (node (lf 711654513434574986) (lf 9150593952646429409308) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 98531217785703672605851654) (lf 9150621011627589025888) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1035953273856082082) (lf 8191327221019652587528) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3375481)) (node (node (lf 11208532131) (lf 7379562420672666271798) (lf 11208532131) (lf 11208532131)) (node (lf 112713566560397) (lf 138001863180308) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693645) (lf 765699900402040852) (lf 7315693645) (lf 7315693645)) (lf 900819990092513334))) (node (node (node (lf 900799099506311300) (lf 1035953267949748324) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4362477613) (lf 1117018059967332410) (lf 4362477613) (lf 4362477613)) (node (lf 16577667223) (lf 138004682702958) (lf 16577667223) (lf 16577667223)) (node (lf 17249018081) (lf 936836688792567840) (lf 17249018081) (lf 17249018081))) (node (node (lf 14027202705) (lf 7527046286976412385308) (lf 14027202705) (lf 14027202705)) (node (lf 11732417493144888000542) (lf 9150566957436944203852) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 14832803997) (lf 8191075019440519381000) (lf 14832803997) (lf 14832803997)) (lf 3211583)) (node (node (lf 87971467575436) (lf 1008900880973905964) (lf 87971467575436) (lf 87971467575436)) (node (lf 5436416069) (lf 137999447662624) (lf 5436416069) (lf 5436416069)) (node (lf 6912794663) (lf 5682272791614206427148) (lf 6912794663) (lf 6912794663)) (lf 3383707)) (node (node (lf 125905692565637) (lf 8043735279319965663286) (lf 125905692565637) (lf 125905692565637)) (node (lf 6376005711) (lf 1130525562327777302) (lf 6376005711) (lf 6376005711)) (node (lf 7449927759) (lf 118759604551700) (lf 7449927759) (lf 7449927759)) (lf 100064887177270)))) (node (node (node (node (lf 1335429) (lf 136348770959418) (lf 1335429) (lf 1335429)) (node (lf 401417) (lf 100063075188790) (lf 401417) (lf 401417)) (node (lf 62128917192781) (lf 1130511269347491872) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023635) (lf 7674593214670058078230) (lf 2023635) (lf 2023635))) (node (node (lf 95118293082253) (lf 1008900880973791256) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282388627) (lf 954868681233039424) (lf 12282388627) (lf 12282388627)) (node (lf 14564368585) (lf 5682227753418909384712) (lf 14564368585) (lf 14564368585)) (node (lf 3260685) (lf 101166210400294) (lf 3260685) (lf 3260685))) (node (node (lf 10256524826167014998022) (lf 85769423634460) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 14161633475) (lf 1008922871877861460) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212113) (lf 765686708141637640) (lf 123710025212113) (lf 123710025212113)) (lf 3244369)) (node (node (lf 14966579355) (lf 8265096202707324796972) (lf 14966579355) (lf 14966579355)) (node (lf 50032947060803) (lf 1130511267736879112) (lf 50032947060803) (lf 50032947060803)) (node (lf 843849) (lf 747674508655378444) (lf 843849) (lf 843849)) (lf 125353386082328))) (node (node (node (lf 2483101701) (lf 1026930675263766600) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 109958276907066) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 1130500274633703462) (lf 1728595) (lf 1728595)) (node (lf 974903) (lf 6125039693076896153626) (lf 974903) (lf 974903))) (node (node (lf 1302673) (lf 981890277923356696) (lf 1302673) (lf 1302673)) (node (lf 9076626847213796245654) (lf 105560633327680) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610379350171) (lf 74771488473096) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277079) (lf 7969786166841337839658) (lf 3277079) (lf 3277079))) (node (node (lf 1269787) (lf 8265096193911231774748) (lf 1269787) (lf 1269787)) (node (lf 125907571875973) (lf 1026940569324912730) (lf 125907571875973) (lf 125907571875973)) (node (lf 9445746397716005191840) (lf 7674728314962298044424) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3514795)) (node (node (lf 123708011454621) (lf 1116987273641852972) (lf 123708011454621) (lf 123708011454621)) (node (lf 1679437) (lf 1130514566540247052) (lf 1679437) (lf 1679437)) (node (lf 58830516477995) (lf 765694402843820052) (lf 58830516477995) (lf 58830516477995)) (lf 85771236016156))) (node (node (node (lf 319495) (lf 116557293158484) (lf 319495) (lf 319495)) (node (lf 1062946280693858444) (lf 1008926169741606970) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 102762974726248130400518164) (lf 1130534359763107882) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1711431637323710524) (lf 828753601639006240) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 3288604689) (lf 123152819290136) (lf 3288604689) (lf 3288604689)) (node (lf 4362575901) (lf 1035937872975020104) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 5903651732698609958920) (lf 6510321693) (lf 6510321693)) (node (lf 3260711) (lf 936859785516154954) (lf 3260711) (lf 3260711))) (node (node (lf 981871590588432522) (lf 1116978477548830748) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1646665) (lf 1035953266137808996) (lf 1646665) (lf 1646665)) (node (lf 107598678076771388835266596) (lf 738667307118788620) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506553)) (node (node (lf 11476983971) (lf 8265006136212335362102) (lf 11476983971) (lf 11476983971)) (node (lf 121510062301325) (lf 138004682096660) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906676909) (lf 972865486348091412) (lf 15906676909) (lf 15906676909)) (lf 954863185621057590))) (node (node (node (lf 1138699) (lf 1117018061242564708) (lf 1138699) (lf 1138699)) (node (lf 4362477585) (lf 7517061178) (lf 4362477585) (lf 4362477585)) (node (lf 1108007568621060246) (lf 1130525565414785092) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3162371) (lf 828753601907441700) (lf 3162371) (lf 3162371))) (node (node (lf 1812127763) (lf 774704905331245084) (lf 1812127763) (lf 1812127763)) (node (lf 1441187618913386528) (lf 9150593979034708475980) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6376087631) (lf 828752500516749320) (lf 6376087631) (lf 6376087631)) (lf 3350935)) (node (node (lf 120957017759884) (lf 7379562415175108132908) (lf 120957017759884) (lf 120957017759884)) (node (lf 4899512329) (lf 138000521404464) (lf 4899512329) (lf 4899512329)) (node (lf 135805726941351) (lf 7674521151578461880332) (lf 135805726941351) (lf 135805726941351)) (lf 100064886702087)) (node (node (lf 6912663591) (lf 9150539923744552026166) (lf 6912663591) (lf 6912663591)) (node (lf 7449731147) (lf 1130494776270176282) (lf 7449731147) (lf 7449731147)) (node (lf 1958094) (lf 114354578571284) (lf 1958094) (lf 1958094)) (lf 105562444922938))))))
set_option maxRecDepth 524288 in
private def p27940 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x197453189e5209613ec33984fd182a29b43ba88b9147e06fc52c8b75821e247251fc6650c4a41323bac6650cc21acc2a0472b8bfe2fe20fed0111f0a274440a86650c4e1894395846703fa2f9c7bc82a683fb1284540848716ea18fc0fe81ff14f2193c3ab87770eea127432e8a630c46186c53684fd0cea17942c5472b9f0a29648088bed0cba298c26a844116ea274431f89e520960b2c45c8a8109262fd432787590ed61cac25d84fd14da128c2d98a3ea02327441568815117241448084f678c62110424984d51ecd1a3e3478726a023189c1538f7920223062828c9d11172205c32e8a6313ca412c31381a320a2065c0ad81bf054a29b416584fd09a62a0431884991e0e10f621e8518a0a3046c4f2904b0c361894603830120a2416e81a8484a0b32ff410d8c04a0af189c15350558ed61caa829c135171d41163ae875a97db2fb47c28c068e471dac39149e585f227948225051982a301432e867318263c3c607904f8c1229fa826c49d08cd26264bc82e91311412e4f28a32a0933054823c6731825279617682e913c9411617589d0a08706fc1865041811608c27c2c19d1f0940fe097812b17963ecc5d646b3881617fa349c6b30eca1a4a81ecc030b7a303281dc04d20593c467888b90a07340d481bc6250c36121281ac4110bfd40ce20580cca0630864615502fa05e40c45d68163176140c60b48165179140be5e58bfb02ce2eca816c06300ea40ae06085fea0530fc42ff5027819617fa7e2cfc5204b017c35586df017217dc100501581723e9c37146e18ec61b827fed0151ffa2ee2811c40307f20fc48008fe8a04307442bd8200a03f1d5436e501d97d22f445cc901b8256047280cc0db01aa2e2a80bc20d04262e5280ac241047a30b2809c20d182d1a563aa8694a02304a45e7500f80ba047a806c5bd1889402e0728074a01304bc0d950078806310a342c05d0d09401607180b88de71ddc379500381ea14d40e450018cba023c1dc8bbd07a232127ffc0df01b62e4a7fec23917693fee622857b19053fe63b2869a9dff2ffc2bd8c0a8ea7197406f80e318323c3c62346198c32197c77f87529fef01440524ff58eca1b8a0c1c18302ca02e404d8ff38d4a1d8c34c4ff18112012c0524fef8bd229e27f6c06500ee3fae332804b02f93e3e2038f8e9fd30ffc2018c828d171c5405c868b0d5d3f9e35480b89fcb02e41ab86a91fc71d543884fe180be01846214fdf839a08d27eecc651fb715ec7ec4f8f811219747c74fd9862a0d727ebc03104693f567d98c1c9fa7100c6324f8581163e127e8c6bd02391bc607183f90de11a2634480b89f873f0c1fc8ba4979b01d40268bcc9f8f3f1c05c4fcf8eaa1af27e6cabf0be62aea7e5c06700e93f2635e87550d513f1e3558fc59e6e0472342c0b90d521a1435e81229f87099c7df8ba50de302e430486898d5a0a0c34486f09f83020c0428c029f7f038c06d8ba49f7b189c1524fbb8ec61ae27d0c05d1f413e0e7c186909f731d2c3664fb783be08d27dac18b02393ece0b88fa49f63084c6374fad811a3eb27d7c25f1f5b076411a4539877e19741eb83d11916320464b806107ea0c441b08fa919361034286850f0a713eae3b1870c9f530fd4030818f01721aa4342871106a93e9e3b286a69f4b19747d1c08b02b53e8607f8f9f81723e763548f9b8d0a1af408f4f99842631327cbc6bf0e961b7a7cac6b90ec61a427c9c7650d653e4604682309f1f0f441dc4f31811e3cc27c6c04b00e93e2e3b587449f0b19747c24f89871a3dda7c3c08b1f0b04140af4f838ec61a927c0c16317bd3dfe2008c8a9efb3de461d4f7b80ce3de60eb82049eef018c03d474f858e195a346c68d0e9d3dd6027838a9ee703b403a4f718cba3dbe045815e9edb0cdc27a84649ed7128432c41e383c2078c3174f69895619527b3c45d0e4e193c347c68f0ebd3d9626f81a90a313d8e14b82a49ea70a5c7a948a1836222827b0c28113653d7e22284a108cd3d762228f5b89ee119a7acc5170e461dac39c4f578c62193a7aac4eb0cd93d4e16382a48e4b1d743924f51821218ba362c68f0d891ca63bb87289e9f00c401985569e9b13d42ee834107c93d2e33b86549e93145c21ec75b0eba1cea219c433018210f27a3c5670cd611927a2c01d00660d2a7a1c06301de01d27a0c59d14f53cfe79f8d5306d6352279fc38106de351a79ec0bf0182143279dc0c10196070a79cc7131e6f1d2c35f4f35818a032401b4f338cbe1d043ae876c83bb076c0ee862e9e6310341de4f2f8c861952796c06301ea3cae1c780769e5303b40cc81c09e4f10440664f2589e20faa791c6410cb53c86076819903853c7e0768f1d80c601d278dc4f107dd072e05e80c7038d07160e580bf03893c662f0866c9e2f03cc78ac301051d14e61aa84250e1a120e3b1871c88fb120c30f847c8a6314e4298866c9e27149c28f866c9e232e8c25a8ba89e17023c18c8f0a9e1f066c2948f0d881214321c5c06301e20e2c03b4f0b879a101c1da4f0983f207c401b4f078c7a12643274f0589f219b2781c4d707421734780c4b90cbe1ca477fc7770ecd3bf62e683a10b89090e12186eb8cbe1bac3a8876e9df713c43364ef98eae3bde3bb8774925718c431e864e923f24ac16b82df123d24ae49582db1469112e224844b006d107620e842115fd) (q (ReplayFast.packedGroup 6 0x197403689c8a0a30be42f5827520a241bc848c0bf04260a3c636507983a20b4c11b8228a0df066c05f8213051e3072829cc1303362fea828c11b0c36189427d848480db03fc04184fb0236060430d862509fe13f434289cb08fe128c453806d13853bfe17590788bd7032c2f59050940f19744ee82ed145517ae13a8c19033619cc6254275a0de414c08d86270c360b0c13a908f0196188c2f5864f0bfe305477f858b0dbf17a450d45eb830204bc06c826f041e068c065805b0cba198404180ff0eea2fb435f86bd0e961d5436f86ab0df20c3405c82f70bfe0b4c0a29097140e17ac504506fa0a6423c13a812f17fe03fc5e78beca0bb0b4c17b5053a11e0ab45ff9053179f058c5e75053a0a62edc8478bff025e0604061805b1f360b4c61e823520ae07648188c3ea0a7423c5ff808304ea04bc06c81810186016c0b281b31f361b64169874b187a1a7c1188237007602627cdc0ff01061ae40a546cb82c206cc7cd86d68d733e6c365427585d60be409780d9211e060405f805b21221b7c5ff80830eea1ae435f87630e961a643559053017209d4615803f043230fc143905d046e42645db4275a11e2ffc04182f901b202fc13a8c3f0fe20a1c5db82370076426236fd08f017e084c36f828f18091b7e0c08213025e036402d80830eea1afc3a586ab0dbe41bc1079094a13715c4301509982ca026284bcc5f147e30ea84ac1810196419c0e88269017208047e985712127180c6375091834619940bc908f833e42367c29036a11700f45e7508980b601041bf8072a10f09cc62f4c2d94b230b4842c0c71ef13df615580c71ef9420e10e8c32a1030d9c1ab507f8ae2081a83ec511085141ee2028f7ea0f3197417489c8a0ef016c0978120a0eb19cc62f50738e961bea60bcc1b147e305a838c0bf01b2034460b8bb3049e0a2a837c0bf051d41b617c8237050d41ae1fe80b8a0d30ab45f54291819e03640688bfb17620c041484fa793ca28ca39ac01701723e9c34046ad8d5a08a4374c7350dd1419e6178fad189d1bf60e886fd05ee0b4c33985ff18291bf637c86fd0eaa1cd436e86ad040202e42b884050c023dfa831d063182928fe0ec8a3ea0cb0ef461a506385a6317a830c3bd18cd417e37f8714a0bb415c1358c3ca0af02241258230a0a70fc480390518bfe31327f9cff3017140fe3b28ff78d4e02e254fc0b90852120c3524693807a016c06c816300e61a4c0884a8b85a6313a52cc08d1f6d244648882fe947f0234124823293130b4c0a548af81b2034460e8c170fe22eca3bac0ff02391d6e16982288d1f0214114464f83fa1fbc327868f147d1c0e52c80b88d1f3e1404586270c36198c0cb8fb3057a0b0c7db8f1704b5056e04586650cba0a1c05f80e902fe056a327d0570fde07f43138ff70d1e07ec32782a50eea0b1c56082e915011a3e7c286270c36075c161464f947e1fbc31c8f8503fa188c33181a30eea159c34787030eba1d6c327468f8d1e2622327c6390c62193c457813702662f1a347c3230c621974457807120222aac545833b153e124c22084d50c9e1a3c22d501185ba09dc17f4ff78116199432e801d00a205740af819702fd3e0e331823504b928fe0fe8775147d2fb602d80d9030a06cc08e8fcf0dad29b6045865d02b619940bf80911f0a40fc5e3813517c528fe3f788af1f0a28fc7c28a6c979328fc536cbe302562f2a51fc135025e2f1a3f7c7ef17912306079828e8d471bfc35146a18dd21cd435048b981d20a423f8c08901d2093c7fb47ef980e22e45fe87ef11822e4403187f1009a402c78f902f12520ba448e48c191722ff43f781fd118222ba507c21717fd2446822870291831994095813517c22fec0cc82b117fe084c60280f3038205f4148c24f052122e631381e9054d22be45c82e911811fc6031866502fa3fac80547ef83fa1dd631382c5054907f60fe82ed0cc2279482587f103460c343ba866502f2244481780e9179207f451f9011026a2e423bac66113ca412c3f881a3061a07f4332865d01161fbc3ba819f02b605fc04880e9115e28fc808903f171922be0fe87f114da1fba3bac1fd0fe21fbc176877517ba04a445747758cba281c0d1867309fa283c3ba8bdf14db04a451f47ef85da19745038f8503461fbc0cf8bf70ce613f45368bf88fdf3e143f746878dd2005c39a86868fdf2f1c045866113ca412c0d1830d0fde199432e815b1ee205fc00e80e9147e01d48294b758cbe1d643b587688fe31fc417681fc8fe31fc45ba4bd581723e0c03947f18fe207f43f789e520962fb45e481971ee200c45ea830117a6084c1028bce97db07f451f87f10fde2794825812b17da0c04828821f180941467c281971ee22fac0188213040a2f9a3f8d05103fa0bc417787f30cba281c3f889e520962e447c281971ee23ecc5c7815b01f22e2c0df8a0f09fa2e745d483010a1a2e6c1f880d50d0941460fe80ed20231fbc3138075009a0a9a5bac7f303fa1fbc4f2904b0cca1974330830d17f62f2c7c28be316ea2e4c0778c1180ea2fd600e804b02fe05725bac12b115d29b63ba8a0e94b31d2c35547ef85da1fba51fc2ed115d07f680881fd17c2279482586650c4a2f245fa8c13147e29b423a84671822296424688b8947f2dd451f8a5896eb1994828817916e941460df8b7596ea22e25fac1fd1792) (ReplayFast.packedGroup 6 0x3fc09786b893132fbc62a80ff131141be3aa8682829305840d98149184205945de87f1210530e60d99027191206cc3398c8a978f17a453241b380da409c8478a591f8230e40c0805b1efe02e45e381b31efb06640cd903697bb2aac62f4bc79872409c036908f0196031c061865d204a0ef47be8319181106ce847806d14b23f0461c818100b6409c7bf80b90d521d5435e86a50ec61b4c5e38bdd18be06cc60d4bdd978e423c0368a591f8230e40c0805b204e3dfc05c86a70eca1b8c3648149017e0b4c0a58011045208dc1454bd7877e0ee25e3d08f00da29647e08c390302016c8138f7f01721a9c3b286e30d92052405f80c7018605845e3902f17960b4c8328151002203f41148bd7046e014c0524bcba0de306a5e3c06d14b2423c7e090271efe30e40c0805b01721aa43aa81430d7a2f740d08bc717c62f2c08fc12b023d2f1e0b18bc720e3016c097811e97bb409c0a2907102c62f7c3398bdca0e301b452c90271efe30e40a4908f1f82060406580bf018e030c32e8c291836309c83286fd183e0c641de41b383662aaa837c16317a141b605f828aa0cf082c14382ab05f20bda832c05b01721aac3a586fb0d521d5438886a70eca1b8c1b3831106ae15c4103820b039a0aac114906d05ed41860ea81d30bb61862812c06d14b2423c7e8c64f1f3740f460a43ad8b7a0eb20d9d08f00da2964601818100b606845f4812f0eea3e6c17181b29eff09ac8434f7d8d521d54388830f006a016c1b3907f06ad31de15582049873409c0368a59211e060402d840308020fd47f48c1518be326c64b8f8f033606845e282d318522fe40b2812f1f3530b61de8c568be3144454f41498292032c2f88fd30bfe31ba48bc165122d17c60a485f118c92f2617086188df309ac1698013002a05441d2822e8be3423c0368a591f820524627826b0302016c05c86a90eaa1c4406580c30cba0dcc2f88357061e0c5483045f1819615c42b99092852319cc6364149819617fc2f8806d14b209940a4908f1f82060402d866117920a4405c8c2d0d522fec60d830d0eaa0b4c51987110b7a1be2616c19b029201b452c82650be22f248478fc10302016c05c86ab0e961bec339905318ba0b4c17b82ab210a086461c4bc9a11e01b452c8fc10302016c61490630336326c7bf80b90d561d2c37d82f704323df22f8c06d14b209940a4908f1f82060406580c300b619742f88c151852418c0cc819b17f2326c07f8f7f01721a9c35487650eaa1b243888151096a324c1de8c8b061e0c641aa8367190117c602d908f00da052452c82651f8206042f88bc90b7a0a4405c86a90eaa1c4437cc2910196030c02d865d0ce617cc37c819b18460ef4610830f06320d5c1b38c1e8df3032c061805b0cba32441de8c89061e0c6481242918522101437c45f19f821fbc2f88bc99836066c555c67318b917c60c082d30ce617c437187650d4e02e414886f98806066c64445f184ee08b20a4c149050201b406585ff0cc2068c186814904f62964132908f0cc617c460a8c5f186209640eb806d14b2423c8318c150302031c02d820518ee0aac15882f717f21be409780ff0eaa3f422f8c06d0196031c061865d043217c41028c2d209600d40eb85bd20c917c6847806d14b23f040c0805b0be202e4355874b0df61a943b186d30346197415582f70bd21fbc55582d3028a31440d982b11791052633081a300da032c2ff830d14b2423c32e906704ee2ab451a8abf0446317c6018673029205141768c5d03422fa45f6c12f17d9419e0368a59019617fc132866103460c34847818100b60bf47e08689146a2afc2fa90629fd33fa464583fb1925414635280b898630bf4169896e80db032c2ff806c8e570b4c52f406d80da09d6139826f189901b6395806d033209d40618c31189a30a464d905118be08d40ec820f187541468478c150106060402d8f7f01721a9c3b286c90196030c32e82d31f02052c0a78013000612d464983b9077a322c1df8319030632045e283671f1e3ea464b4c318e5609d484786731896304c6188c5d05a641442018c88a0a330c462e81d1211e304c04181810196030c02d865d01721a9c35487650eaa1b8c388822f0b7a32441de8c89061e0c642bd9025a10231fa618c0c3046a305e0ec820f1871301e107906697c32ffc1098c048fa728fc1078bfc8dfb197437e472b80da066413a908f0cba036406d80d101ba2fec6138c29183a2ecc61290571f1e306c37ecc2305a616f425a8a6280db01b4065872b00da09d43398bf684eb01b484786270c3606841618be117ce084c1078beb17ca28fc5f482d3204e2fe413a81ff0be6274213ac06d03422f9c1098beb204e423c5f0820f17ca28fc5f482d304ea17ae311861b0b1629e213ac1a100da2f9c1098beb204e2fe48478be1041e2f9451f8be905a609d42f48a7a84eb188c30d858a80db189c30d811b04ea17ac82882c300d90a462018c20837708dc118406d855a09bc84781810196016c109820f00da2fec8298c07180a2ff41808a3f05221f4c37e8c0280db083c10982ad04de0604065805b010601b460e9071182e074416982f70df21bec3aa874b0dba4094100909b185101b61078213055a09bc0cd806d212231d41808c6c80db01b4169906718620c04503814509fa240c0dd89de9863314451f8c3080db))) (q (q (ReplayFast.packedGroup 6 0xef401a82350cba103404783bd061e016c62a8c170e221d5435480b9204a3dfa0a1c0ab206a3fa47d88273031a02ac041805b01721aa43aa87110286296462b8c55219f296418a90cf182f01b402d865d0a1a0d541b8836d182d433e18a8a5900b6102462c90cb86da0d520a1cfb104e606348668143212609cc0c68bb5985a020c1cf8bb5187d31266248521188d2ed6046823503b240c21cfc31500b602e435487550e22432a0a1c08d0106016c05c8a3f20ae08c411a8237039a050c64186a70eca1a0435287630d32020c02d8c33177a00fc1cf41438106016c05c86a70eca1a0435287630d322ed401f820f188a2edc18a8142976b1a9c3b286810d4a1d8c34c808300b630d45da83150076050e0a18098a19b09cc041818d00b602e435487550e22315c61e8c5500b63f6a865c57b06b93ec6055903518be02347db8c4d212e3ec2864c4090a42143284bcc5f011a3edc626820f212d431e8638c8307e61acc64250c787f60fd463fc6b31919316e132826f187d305e62c852118b52f5e07f80b1855a1a12055c0ab01622f5c60b86878d0e020c0c682d318fd1a1e06880dd0d0d31fe63f821f18d9430e30485f314fd31fe63f8c9b1912100c136805b01721a943b186a90eaa1c4486180670d4e1d94371871d00da3df464a90c7215615c410381cd0be608ba863c26d011e19741878015077608bc1df85e9084d430e64d8c890806016c625857b06b5305e0588bd7182e317263fc65d19120d9c1b68c7f1e16325260bc08f182d2f5e0588bd701b2036c61390c318d943162b98a78a1873c5c63a50c18bde29fa85ecc4b1936188c30d8c89216f162c830c57b14f12f5e0588c91015602c464d83ff0106016c0c6827301721a9c3b286c90dc61c645eb8a5918ba16f41699061045e00440a54bd7815602c464d83ff0106063402d827301721a9c3b286e318962f5c62e85bd05a607441174bd78162312c0558c9b07fe020c0c6805b04e602e45eb821318d942c62dd861897af023435387650d021a943b186990162020c02d9057046208d45e18237039a00ec1cfd0b501320e7c0a1c143002d02c605590b10162063c04190bd04d64304339907b04d6016c05c86a90eaa1c4435287630e3a1a646458c6f216e023c32e8313192e08f42038bd721694306339806d1efa41ec02d80b90d521d5438886a50ec61c7464590b7192d42fe060828ea17b034406e8673062542ee1b383549efb023c32e8f7ca1730c6407483ee9efb101c07b8f7d077942de02d836d011e197427e8355084a0c3c1df83baa1673ec462640b1a16202ac05890b314b241d2058c08f00da033c06d80d101ba02c411a8027019a101c6349057178142ce0558275216241ec0c7808300b602e435287630d3219cc85950b580760272859c08f010601b432e8c5f046208d411b803503b20eec61d83bf0a7200fc04e8bc498e30c0463850b1815612d4857c673192502ae81286b3015542b66368213189502ae05585fea1530fcc02d8315215142ae02d90a986da0d5a055c0ab192232540558c8906da0c5406283f301ba020c02d818d182e317413590a781721aa43aa871106ae42962b885faa147036c0688bbaa143313c1098c3ca13f08ec30c509d8e3a109a84dcc47042631a2849cc4304263192616cc67183f084c62240ab8d66409460f826b212612d40c78c2d0106016c61c8c8d01fe03741fb80b90d4a1a9c35487630eca1d5438e86c90dc61c440a585ff191a0fdc06e80c501920304641836d20fe02ac1144c1f896a19744578c1f011e103c01483bca1271acc8495099977e096c84ac23d1861424e0328c2d183e09ac81285ff010612d464680dd031e016c1fb80b90d521d5438886a70eca1b8c36486a50ec61c7403280c50182320c1b6907f045202ac0a5908f80260d5283fc05b039a00540e8835720fe3112055c1610cca198c11b908f014a02ac02983e4a11f32341fb8bbf012e13f42124c1f896a22bc8478c1f18a930b661690929efb00a40664c2d896a19741698f7d004e008c01480c9046a30b2849c2d318ba023460bcfb7046a305c6255025881e17fa7bec4b505a63df462a808d1f6e08d40ec9025211f023411a80350cba103c1de5025829231127bec2d31ef93ea607380cc9efb1acc60fc4b500da199432e8663115e023c20783b9077a00d4187831907de024460f8f7d046a02c27bec08301ba0db47d44c1f84ca033411a80e9189d22be62b808d1f6e08d462281d90293083c61a406d8196423c0a480d101ba01b45d88c0f1f1e17fc81246fd8bfe322a036cf7d00d91a1e5e18f8f19290c4e5e28f8f192d06ce8408c92816331745dc8c59096a3e3c62b406d829203640688bb301ba30947c78c2300da296460d9027185216f432e80b105a60c4c5318c1f073e0f7452540b1829203640688bb301ba30947c78c2300da296460d9027185216f406d80b1211e3f0433286fd05a6309c0d08be301fe06cc0bc88ae8367016c01f81cf0d0e08ba0a4d08f03660524605509185a60542843cc8b18423fa41fc8165200142167c08c28a1071abc05c4149836605240cd9027131142063398c90a0c3136416985bd096a12dc37c822d045e0ea45c3866f05c2418261ccbf7096a2fc24c4cc8b0d7319cc6444149987205240d081b3211e01b452c8fc10302016c6108bef1312) (ReplayFast.packedGroup 6 0x50c041805b081e102c6468c47190a0c5413780b90d521d5438890a506b91bf638787650e31050e0a1814d87e20fd437e4143829a050c2ff82750cba01b42ff8083031a016c05c86a90eaa1c440a486a70eca1c6437186c90d4a1d8c38e850d0a1e310c6458bd717de11d46438383084a0efc4578c8320f3023c1dc48af80de020c45783c5075a2ef482b8c548293016c1b686a2828706340a6808300b61044206827501721aa43aa87110292310c0a18c448293020c0c6805b01721a9c3b287190dc61a943b18699081a0314037814906da323c641907907560e9c2de800721ad0526041818d00b602e435387650e321b8c3648411081a01bc0a48c8320f222bc1d341498106063402d80b90d521d5438886a70eca1b24037814905a6423e84781508293020c0c6805b01721aa43aa8711212e43342bd8a3f2152052286cc3f71911053686c814d0bfe262286cc14d00b601bc86c8988a1bb312c86dc673189943660c683f1018a020c2078c83188609bc05c86a50d4e1d8c3b286990d921b8c38c9079074e001c37c90d798aa415c1188bbd046e027283cc26f0182031404183bf07820f1463c8bbd20ae014c62a9079015122be0c680830df231541078a3f186505360a685ff04ea0db41fa808300b6063405c86a90eaa1c44351472b987a415c5db4715882a1984332854100de197464d8c29212e144439546a386aa0d6c1878315216e3fec649414d87ea1054041805b031a1a8c13a841301721aa43aa87110d4e1d9436486a50ec61c74348818d018203141b683f500de020c036805b0cba0d541ad830f000e004c1dd807302a205341df82d302c2109484b850f035215ec0e18c188d47103c0c680c506da0fd4041805b21ae02e4135826f115e30f418a905704620d545db82370e2a0f1435190b4a1af016c35386a90eca1d54364871121aa0d525e5c18d018a020c01880f9046a05440a682d3179543560c6806f0106004c18a815105a622ba869c0b90d4a1aa43b187550d221c44039800706a9430e2bd8b7aa18303a463d4c4988061974036850d00b631241878315216e3fec5bc835aa16f197483fc08f07793126201865d00da143402d835506ba0dc42bd8c48a00317bc5bd4c7f8426310a63ec6a90eaa1c440a1c36d00b6050a5dacc2317da2fc20a1c31506a902ae5da826704e230fa037c0ab0cba050c06c80dd00de32147878c20982f0ab4525c5bd13a10c4e2048c8480df02ac0a180d901a2037460b808901b6245c2bc82d3019e01b4034865d0c46186c037850d18f617fc52583130b163e3c1dc8c25188e0f5c292857b102e0e4c51e4c7b80ce0332037c0ab081a01ba60bc65d17823c3c5d94a4b8cba188c30d85ff0b160e747878c23185230642de9060873b323464b85bd0739245e32e8c1d1e1e31a22bcc65d0a723c3c60d9057176514e65e0905718b102ce62f9057178901be0a180dd01a2036c05980ab00b610247d88c8d18d22f0418a905718b20b4c2de81d30eca1c3c03790c106ad074e36486e30e32074a1cec6230c3642dc6234143815601b432e814305a60e74206850d0af214e440a86fd0bfe41fc2fa8c8a8dfb0fe437e45398af202ac1ce814305a609ac20183f50a7210342ff481786e20d9c63e4539811e1974055840d077a0c64036850d0772020c09f8665190214e41898c9706ce3c3c2178c2902f6245a2bcc65d015601b41ce840d0a1a143c04783bd06320c3c1dc83bf028609ac0c6808300b602e435286a90ec61d5434c871d0e2215e463c8041102a319440b9001047a027240bc37908492056047865d077a0c6401483b90cc63df406680e91e3515e602d8c1706aa0dc41b38c7d0a4231ea1cec57918fe320c05581430af2197403683f10a1a0b4c1ff83f3073a0e8c5258815102e17fc64b8431019941fe32e8661190a31947878c21061a3c0e17e8a3298ff0fec1fa8c7f1fd115e60a1826b031a020c02d80b90d4e1d9436486e30e3215e478181d319053c0e2bc80ab191e1bf25ebc18d01062f5a780c2ad0f9d323e2088c8a8af3050c1358083031a016c05c86a90eaa1c4435387650e321b8c36482d3015613ec036865d21a6074c5c185790a1a2de42db835496f30dc41b68c8f0a4232322dbc6e30d92020c0098015062e052c117822909b20b842db8f008af3050c1358083031a016c05c86a70eca1b24371871921a6074c5c1857900ce1aa43aa87110d4a1d8c38e82d3015613ec2048c8d06da41fc1178229046e075463390c3047618241ab8427062e3c0a0eac0c10515074e169826b031a020c25b84b30df216f41d4822f102e08b41df85db0022073c0ea81d3046e19bc0a5816105c2025c30c8b7316f201440564579a1a617940a1826b0106063402d80b90d4e1d9438c86e30d920b4c311861b0b1615e47f7cffb16f73fbc53d45798bca186c311858b05a609ac0c68083096e12cc37c85bd075208bc53c822d0bb600440e881d503a615e40a58b7b17911d163a2876b0ef219d2869c0ab21a640d464950d3828609ac041818d00b602e435487550e221a9c3b286e30d9202ac37c8c17219543461b88c98a19701b402d865d1f6214341aa835d06e215c43018c970a4232627d8c4090822325a60bc05b2195050e0c680ab010619740a1808f081a0ef401a8c17046a3154201902518bd305e32e840d011e)) (q (ReplayFast.packedGroup 6 0x2ac634806d0cba0f0c52c8c4f075a20541b88687219231aa1e1cc6f18d20a442048c48829b050c05586b318d102ae0a680aa82930b4c15689c8815702ac037865d078617c452c81490c1229941698c54829305242f88a591efe020c02d83c3031a02e435387650dc61b2409f8c5f20c62d0a1e1c143015631920a4c0ab00de020c02d865d029217c452c85ff04ca1044207818d1702320c6448c5501720b4c3538a630eca16e42df86710d921b8c38c86f902a20e9c008810302020f0c84f82288be302ac63f814982863192055c18d0be2052452c8f7f0106016c05c86a70eca1b8c36486a50ec61c7403781430e2a02ac1b6806d168e197462f8609085219cc287850d18b905262f880ab0106016c13a8149031a02e20a4c6a90eaa1c440a44291852231ba2f8c0ab0bfd0eb6041805b028609ac05c86a90eaa1c4435387650d9208840378a8b211d02ae0c6806f028602ac52c83ad0e2a3dfc041805b01721a9c35487650eaa1b2437187110be22d1e1698b4380de020c32e815114ca004413d82288e2b19745458bc718dd17c632e8c4f18be18245a386730be63174854840d18ad0eb60c6840f0106016c2f8840f015629640a1808300b6313c13283ac815706340a1871504ea02ac110808300b602e430d86230b1601bc5a18b890426312c626840d05a631f47f74b898c36188c2c5865d187e2a2c637857b14c12d0e0a188150426436a40ac67318dd02ae0a180c50e2a428411a80350106016c05c86a50ec61c7440a8b4301563e625a1c36d0cba0eec1df84270c1242ca38ac14308221c540c790ac902b301c61f4715881e050c041805b18b60eb22f8c26b075b2d0c05c414380da050c1f883ad0be217fc83d86a3925e32222f8c3ad07e20fec20085f11efa17fc7f445f18cba325464688150a190eb61f8865d07ea0fcc86c850d102a320a0a1c18d075a17c40a18a5900ce01bc03683130bfe421c83a865d17110c4e18986b91916102c64243ad8be2050c52c806f010601b402d865d0d4617fc7bf80b90d4e1aa43b287550e321c445de87150d0e143440a8c7916f20c541d690ca977b050c2f886a30bfe019c037806d0cba30cc5c4c2d3101219cc06680f7192d1a8e2f8814314b2020c02d86a3170a3dfc05c86a70eca1c642f88b85028629640378083190e1a1c204840d1f620eb46464b858822102c64a46a38be2050c52c806f00b62e147bf808300b602e435387650e321b8c36480c10be2050c033806f0cba30cc1698a6320ca05440a786730ce232040098011020604045c48c971e1608a485782e10b9e16fc35183a6970b020c32e840f081632345c28c59062a09ac16980b914c61a9c2dc85bf0ce21d9436486e30e3205445e4814e8be306345de814318a217c42ff908794b201bc036865d19121434645881518aa0b4c53190678b7a320a628cbbd02862964041805b06da17c42ff8f7f01721c5635487550e221a9c3b287190d92050c52c806f010601b402d865d0d0e143440a835518f2004c848468780de020c64d8c5d0d0e0eb464845f18be22ef40a18a5900ce01bc09f806d0cba1c5407980cd101219cc831471589f619cc38a45f1977a17fa177c4fb05de17c21d6c31507592ef60a18a59177a3144037865d191631541698bc7978e298a628c18d028629645de8f7f0106016c05c86ab0e961bec35487550e221a9c3b286e30d923144060806700de321c16981510026004485582290ae208dc8334c8794b231742068c798d521d543888a59219e315a628cbbd0106016c05c86a70eca1b240378c3305a605443398fde986719cc84b4bbd82862964037808300b61974208840f031a2ef45c08c551912320c169826b14c602e42dc85bf0ce21a9c3b286c90dc61c640a781510df22f261d384e50022040c0808bc904512ef6041805b186602e4135814314b22ef462842ef882a199433081a30a2215041774c33881e2d0a5dec40f082203040a18a590106016c5de8b4301723c541358c1a977b10540a18a5900de020c02d86650cc2068c2a08b4301720bbc288826b18b90bbe32e82ef14bd2d0e85286a90eaa1c4435387650d92435485548af8cba2d0a351c4e50c31050e0a186a307e222bc2ff8bbd125f19741f8806d0a1a01bc09f86651fd2321404783b91f1e3c2c7878521085e05ec63c9087190e0df44974bbd80da100c7f48f7d192d22be814907b1936100c4c446a3831a050c041805b115e43742ff827501721aa43aa87110d46312462188af028643740c6808300b601b42ff827501721aa43aa87110d46312435287630da61974286850f190a3c3c2908c21190e04e40da820f02c2059461987f117791a8e32e806d0a1a016c64b8c8b0a42434435150dd80de1974311861b081210447d88313188e162c5a148af915e17fc86e818d0106016c45785ff04ea02e4037865d0c46186c2c5898921be2d0e2bd8b430bd22d1286fc6a70eca1b240c6806f0106425c16981511fbf03f45ef48af828622bc13a8fdf1311435e64a8673192d3f7e311861b0b1643740c6808300b602e435487550dba0314037865d21ae15ec53082d305da19cc62e8fdf0401435e0c6808300b602e435387650e321b8c364806f0cba326c5c48c97212e101c85782d303a21be4531814f02a208a4866c3a70b7216fc33884e5020604045e448af831a) (ReplayFast.packedGroup 6 0x16c503c11f17a126265a38bf88a73016c62b8bf117b602140958f9e873f319c62785bd18dd0bc6037814d00d609d41788f85073e02cc3e983c317010e7e0a6806f04ea0bc432e808b00da057c07c80310c4e186c7c282c30be23fa431285391312143424085250946148453688ab06da2de464b8c47010e0e7a4c4c06f04ea053484682f08a7308d429c42f18c36188c2c58fe900d630546068bff0af626241788b7a9313021c0358c0501b60e7a3e9c06b00da197430d86250322061c0598be30a1a149424045f180da036406d8fd5214501be03785fe815701ac5f0406f829a01ac036805b0cba031406483f1081610444c480b301563e140af803101f208d438a806f18ca320c5f78bd9010e04ac05c86a90eaa1af4109811d18ee310a037c14d018a197403680ab02be00c411a87151f0a01ac20880b3081603242f882070ae201ba38ac26b04ca313a037c06f043e31a22f8c14d0816426c5038c2c815701ac20880b3081626241f88c05181a303c60582650155053638a806d0cca1974331814d0fa629642f88bc114ca105404783b9077a42e463d48b3842e313235fc65d011601b40af80f91f0a01ac327805b010e0ffc2de8c3d17a22fa409582ad023a1afc3a586ab017203640688c1b1f662ee23e9c14d00d601b432e87d3011e0ef40198f71141d1f4e0a6806d0e2a17c43e948ab91560bb445945f18cca19742f84a6580d63f420a6c71500d605345c080b314ca29647bf80c90e2a29645e08f850cba0314036815f006203e47d2816107e2189c30d820505560af45da8f7d13122fcc62c80850d092ed6060806b0c9e3c5c14782f9178e2f242de8bb497932fe45f68c28978f2fa45f68c1a978301ac327806d181e30547be903c94cb05345328b81818a01ac327806d0cba10247d8840d181e32340af85bd006208d462c4a658e2a05340368a651efa435a532c06b01661c5413a80c50c9e01b432e87d31f0a057c01880f9046a14e406c80d117ba2e042de8c231f662efa3e9c06b0c9e30545ff87d32079053638a8a65029a2f1c5e08f8514b23dfc03580b301ba0fc402d8bdd010a02e435287630d221ae406e805b17f22f7c01e812b070a01ca5e3c06b14ca0534059871504ea2f1a0a6c0c500d6193c647840d20ce05325e3c0dd07e20314036805b0cba2f047c2815f006203e411a8c5518862fbc5ec8085055a04ac7e3453987e201ac327805b0a72021405c86a90eaa1af45e385bd188a2fc45c48bda978f016c5fc8bdf1712313229cc3f1018a016c0348539187a2fa404382ad01723f2480e4bc180d6302a532c0c9018a1c54035864f00da19745328f8502be00c411a8f7f0786081c2b88bc1081a2ef4037c36d01ba0fc4062805b00de14e45f88bdb010a00f40958bd49783189c30d871514ca3e141e180c90cba0314036815f0062081c10282bd0ae208d47bf836d01ba0fc4035805b01662f7404280b90d4a1aa43b187550d221c441ab80071e2e29b403943c3818a1974036815f006208d407c8f8500d6193c846840d07862ef60c88bf917e22d1e2de8be887873dfc06e83f100d6193c02d8b471686021405c86a90eaa1af41e1805b0af62fe45ef8b89855a406a5a3c0dd07e2031402d806f1926311429c8bf1168e2f6a5c0cc291f662f125a3c08503a20ab40958fc49687317c2bd8c3c94cb01ac3278c1514ca29645a14a6580d630543278bff14ca2d0e81e840d208d299603587d2922f01ac82447158bfe1acc035861b0c4a104448b871514ca303a48bc06b082202cc1f880c9018a1acc4c4806d00b619740a68c0b010a09ac7c2815f01722fbc07c86a917b21d5409586bd023a245c1568c428e2b01ac208840f0c36189438a8c0d14cb3e1424247158e2a2964035841101660fc406480c50d662624036805b0cba29947c2815f006203e41038571215201bc389826b0e962fa45e886bf023d299638a8a5900d6104405983f10d662624601826b01551c5603584110166103c1f880c50d662624036865d140e311429c8c0d04de021438a4a0780d6104405983f1018a01b432e8a0702be00c411a8a65155709ac1378c3c94cb1acc4c480aa940f01ac20880b307e21acc4c48bff04de02aa2f8c08b1f4a057c01285f101992626035806d01b2034406e8c2517823ecc607491780d601b402d865d18163e140af8bef006203e45ec812b115f31dc08e47159f0a057c5f880f9016117c607480f302fd15e67d58690829b01ac036865d1816053462a453980d601b432e8c0d18ae05367eb815e816706440ca8bf71f0a304a055d0a500df016c043868b215101ae03580ab01b603740a680d900de245c148406f8156034406e814d01b202cc2bc806f14b22aaa037c0ab01a21cac06c80dd0af20534059806f029a188c30d858b115e26220a6c6b30156037406880db18d214e4035c2d3015601bc32e806b1169050e78b8c72815705340a1806f0cba198405585f120f61a1c38a82d314c617d464d8f0f061a30a4497c2fd1455205611e89748d473bfc50340ab829a02ac0a185f120f61a1c38e84030d451c7662f808d1f6e3e6238ac14d20f602ac64b8c95080624ba343cfd318dd17c6814814c8b7317cc1ae414d843e05321e1d00d18990eb61df8436829b050c6328143031a020c02d814d18de09cc05c86a90eaa1c4435387650e32)))) (q (q (q (ReplayFast.packedGroup 6 0x4182189c2d30cba0c4c53189c90b7a120c626431385a63fa47f082bb0906313462383131831120e1568bef17f226242bd85ea8577186c311858b13a2273c2de8c4d0aee322a13ac06b172e2e3c60b8baa835704040d986270c3602bc1618c57187a2fa4156814998be2df432e86230c3631542c58b43139e281450c811f85a20b3c25b84b30cde16ec2da8618820302bc81c40b58c4e186c161806b0cba2e5c5c78f11029102be08f80af036602d408041439936199433082748203040403282bb028606ac794414380ca189c30d814288273fac03a42bb8c36188c2c582d30576311464190c319250aee169861b0c46162c332865d0cc2040c28684750a8a0aec2de8a790aea0ef62b98c428577186c311858b0cba31346458c9906de15dc5308a79147a0e842178a4882070b4c08185bd0ce642f2081c61b0c46162c6458c9b096a040a13ac5410576325a0d9cf9b0fdd02d6057811f016a040403281b30a0a09d205ac11f015e04041f880c100ca2aac7e0865d0c46186c0d984fb08123f842c584131706311464183bd19260b4c2bd80b914c21a9c35487650eaa16dc38880b506ad104e0578fc1023e06cc2048aab1fc20fc432e82d3073a104c53185bd1852038405c86a70eca1b24842814e873b0e74642441385a6186c311858b1fc20fc420985bd03a629e43b286a70172038460c857b1841104e1f88c2901c202e435387650d923e041e1cfdf02950c4e070903f03a50aee32e82d30ce6297c2888c288367104c20a81b30576326c16985bd21790aee30d86230b1612d418981038cba0b4c3398a610aee3132080c06b0c46186c5cb8ba317560b4c2de858b20c22e82057c5ff015e03cc032806b0c4e186c312841102022e4423d810302870c0415d8143024d040620880af01e601ac30d8625078604045d4847b02060c0463a43c381e601ac30d8625174611ec638810383923ca42518fec82033f841f880af023e01945558fc1096a04043b286a70e1e1cc405c81030a02143c13acf2103573fac7b94143803a3dca081c4b51fc20fc4359806b174a2e8418a81ab0a0104061f88411029a1c6437186c9096a03cc359865d05a61be40a1827514c605440a783a7046e173c33885bf020604040b084e505c20f147f88b730c31053638c86e30d9212d40358b9716e2074416986f9045e09d40a890cd029d02be3598aab029a303c5fd80e1015e17fa0a6c5ff0d66047c5558fc107e2104405783bd029a309c0708b84877b32340708c22829b0b4c7f086610cca150432e84b5029a297c3b2870f116a06bc6108c25062a06ae2118354829b1c6437186c9096a197416986f9029a08a452f822f02a2053c1d386710b9e16fc081810109ca0b840d58b770c310ee60358b9301c22e9208fc06515563f04035865d1732315c61e805f023e317c1ff83c307720ef462b43b981722f7478783b918b10f0e62b811f18be0ffc61e805f00d62e64077806515563f0460d83bd0172034c7c68bb8877b317c1ff8c3d00be1aa43aa871118aa0c545a1835c823f01942ff8c570d6631641f98c3d00be01ac5cc8aab1f82104408f80b90773035c5dc82f18096402a08fcc5718aa0c546018c5d096a0fcc0358b991f821a9c3b28719074e0f041e28c531772013c80540af9fc210441f886b31f8202e435386a90d561d943aa874b0d921b7437d80af023e42fa13ac229029b00440e88151188a12d4625411f88220304032806b023e0aac0a68b9100ea0074093414d818201940358127003a2f2c03a8f10823f0be47f0905d17fe07448528200816b0d7c03e40af8d561d2c39983f118ae300c62c8c5d183612d4055c5110a0101be3a586b680db016c05c805b0d521d5435e88ae80d70534035806d00b61974037808f0156296438a9025023e02bc05a81870166103428690b707721f4c1878319077e3e1423a8c05181630545fd88170a520d54607870d09060bc208fc65d011e01ac036811f1916302c0af8033077a103435c411f8cba023c0368275023e057c01983bd081a40da178c36d0c12109a08fc06b00b6047a13ac06b00b63e1408fcc051f82305406d840301721aa43aa871104ea42dc187831921763022055c14d21260534037811f0cba023c03680ab02be00cc1de83c3080e103486b4275881a245a08fc06b00da103c85b80331ee22f82037c06b0c9e01bc13a8a5914ca3e145de806f04ea2964532865d011601b40af80f9029a17c47c2806b0c9e3dfc178805b023e322c5f88bdb18ae04ac04285390bea02e229cc05b1f39047e037827514b2299432e808b00da057c07c814d0be23e14035864f073e3dfc02d8661010e262408f80b907fa0ffc1d183f317be326c64b812b1e1e0c3461482fd117d047e035864f14b2262402d86a90eaa1af408f85bd140d047e35487550d7a016c08f427585e205340558f8504ea06445f74275829a0bc413a8c1f18c909d60378275029a02ac29c82210d7e1a1c1ff871c8d7f410411b80870cba022c036815f01f23e940b085f11f0a016c05c86a50d521d8c3aa86990d7a1afc109908b01322edc12690308d7f016c5f58bd3171230fa29cc6bf11650bc6037814d00d6193c1788a5914ca3e142f88bbd1efe299432e808b00da057c07c8f851fd201ac327805b0a72021c05c86a90eaa1af44c48a0f0b7a047e08f8bde941f) (ReplayFast.packedGroup 6 0x316c0c680830cba198c12d88150d7e08f406a89750f8a25e425a83a3189602e40e886ac902b01ac32e8f11102a2e2a1c5c2d301ea1974787806b0cc618945cd8c6d00c612d440486b904b230bc4ba823f1776012c054807707163cb47b68bd318c631ac22c8a50915f19747878c5b031a01ac5cc8c4f187a317402f83fd096a1c740358b990cba3c3c62e80f501062ee406a80b90d561d2c39988af0386143c28048af9fd63c7a3fec0af0816011462d818d01061974330830d115e30f461f8c1905a60bf406f87fd146628ac1d184b50172312c352850d0ec6143c3698bcf036d22be3308045061a02bc2058c5b0cba1adc286850f030622bc16988b50e1a23c2480c42f00f123c6290806b0cba2e4c5d382fd146628ac1d08a2707ba10bc5cf8a2506c62e8245ac045015e1adc62d8661061a102c32e850d0a1e060c459c06b0e1a2e6a457c06b0e1a2e620c1c05f031a020c332866304b605ec38182d303a2060c3f788af176608f406a897904520e8c80a48af915e0b4c3f786650cc60bf46188a331ffa0e840268a2707160fb2457c06b172642545c5418385a6017c041806b0cba2e6c60e8bbb00c603c4069816511e2247448d823f07420e8c0c1804317991c0e0c680830cba313c5dc8c1b02ca035417e81b71252249436c83a30e05205e35580b88d6f1984022830d01661c340a7c6650cc6096c0bd814f05a61adc3f784b5184e42545e147ef8cba28ac4ba82fd047a2eca35bc65d183a2eec6368165096a246a0a7c65d189e2ee460d8c5d02ca0bf425a8924816701ac32e8b9917362e4c78882d3125d02be02280af029e30f416980b30e3a30fc61e8c470cca198c12d83eb176e0f1411e89708167053c61e82d3008a30fc05780630cca1974330830d01663064072804b05fa28ac25a86b71895053e02280af029e40d436f47d387e640122fcc5870bf11cc61d089708e570d7c03b46df8dbe1c760258f1e8e1b012c031900a8dbf199432e866304b60fac36f82d30d7e1c346348c95047a12d44ba46bf8cc6096c32e8bbb178612d435f89748e1b19741e28971148a08f425a8c6c8dbf198c12d865d189e2ee462e8c59096a0f144ca86bf9ffa1ae60268f1e829f0114057806318b6199432e8661061a02cc072804b029e1ade208850d0a8a0f962518076829f039402f818d0106120c16981d10ce21a9c3b286c90dc608a411b8ff107ca05840a7814b01fe30e2338c61918d2309464a80df20d518661f980b901c6038460e43e58096039404486650c36198c3128ff101523fb41f2838d08f5120e33086650a8219746278c1b18ba316417e84b50a222a92059c661008a0c34332865d0c4e186c33183eb02f602cc20883bd8a1a151423a82c3077902ce331825b0cca1974330854101660b4c24184b51236291452f8a2b12ea025c0d68bb2816719843328541189e2ee460d8c5d18b20f1417e8511152502be62d818d010601ac5cb8ba517322e6c02f80e307e60b4c0e880b90d4e1aac3b2874b0d921b8c37d8229046e08f411c8b8b172a022402880af01ce2e3405280fd02c2052a057c2d3031a01ac332865d0cc22e4c0a482fd0822143482e8545055a11d45c74045815e030c0c080b3181a2ffc043805f04de409c0d98c15147e415c118823507fe2ff45d88237003e011430c81ab01a619cc829461980d62e441e483c518120e2c60745eb809a3d0a2dbc5e913a5050e25a867302850ef6332866307d605ec2db82d3020617ac1568c4718320ef45db45eb97c62fcc1de8bae8b6f316460d8c3d17722fa41e28165055a241a241cbc3184e32541dec165078a24620a4c6610cca1504035865d1e222ea45d28b930a22297a081c65d13a227241d089c48167186c05780cb0bfe188c2c586270bd602bc06585ff0c36188c2c58fe10106030c332862701660b0c081819b0c3205241108a3f20ae08c411a817b046e07341de848318862f9c60c872b18560c5407f8165008a034c00b85b70131120e156821117c90ef624183bd0aea120e32e89cf140a051448741498c36188c2c581490906310c61e82d30b7a431230cc61b0c46162c332865d189a2fe464582ad0aee273c5029063028a415c0bd890e8bd731146498ffb0bd60b0c5f882ad0dbe28622f5c1a12101120e156848305a62fa20a4c14904eb0b4c5254103a06e02ce05780cb0bfe030c0d085bf020609d45ee40af816601ac5c880af011a09d62f58234816702bc0468235004e28fc82b8231046e02cc041818d04ea03bc15d42cf85a20b3c337861884eb3fa47f0806b174609d42df864f81ee17c620480cc8bd703bc20945bf80d62eac29cc673175102ce057808d046a01ac2ff80c10166104c5c840b3810602cc35980af011a08c411b9057147e3f8486385390bfe03040468413046916de837869c8a7301ac13a8ba28827009c15dc01f00e909d60358b97174a2e545c5826f008a0f1406b81ab9fe60272057c0af016606340d940b3831a40d4059410188260702057c61b0202188c2c581ab0366189c05782c305a609d46228bf119263fec15689ce84eb06ac08081b305a6189c30d80af05862aac7e0903704ea14e420482ba8a7303bc031865d0c3618942868481094601f2189c90105d6245215dc2d306260aec30d86230b16120c62685bd13ca31041808a3289070ab45f78bf91312)) (q (ReplayFast.packedGroup 6 0x8c45d140af946a0bb44f34077808a02bc0c181bb0336197478782bb04520b3c13a83ff18b60634041806b052204045cb8753188e018c0768609038207247f5850f00ee0d7c21487210dfe1abc3e982e910310406041818d008a316c05781830cba06ec78782bb033608a416782750522040402f83ff0cba3c3c0358fbf174a02e430486a90eaa1c4416880e700d619747878ba500be0ffc0cd8ba103920c542bd83570a4a0da45d342d180d62e94332866317160fac1e282e914990a46148839e82070ba408142cf808a02bc0c181bb057613fc32e8f0f033608a41ce810181da018c080422998b606340418c6f189a325c02f83f301c602e435387650d921b8c114806b05222eaa114c06b175603b40c6808318be418c0e88229046e08f45e28ff102c20f0a15dc65d1e1e063404182f9059e0b4413a839f00c60bc435c80ed00c6023433182ba873f02340358b9700be3f0c11b823303b2405a168cc5b059e198c32e8f0f05a20e7435c8259073e30f46158c4705a608e4304897a873f1974787839d0d72018c17c818d01060bc402f8ffd0d990e760358b99174a0b4c2de904e85a3188c30d839f151629fc2c59000852303b4031808d0d720a4403a42cf80d62eac1678c6e8377060c022806b03762e8c6228c6704631ae42fc41bb808a060c05781bb04620b4215dc25f057608ca1c5c06b0a710b3e35c839c84eb02340358b9b01da1ae413a8291803e012c7c1823284eb01ac78e8b9a837702bc0c181bb04631c742df41bb808a060c0dd80af0d5a2f720ddc06b1736313c1c586de830702bc0228c5b031a020c313861b0cc20c340c180c3046231146338c931846017c17e80df215e32440d082c317e2412c15689c105a617d42f48c5703761a22118c18301861984022830d015e0a440d0827504620b4412682cf1832404c60e42cf846e189c30d82c30d46316c0c68083059e0bf406f904b07460e742598be700ba0ef2259d04b00be0ef62f48688873b186462642cf8c4e186c1618c3f16fe31bc83482cf13ca0ba42db42cf8d4612cc25b82cf209509d6313861b058619841868c5b073a0ef460c8c1b18522f8c1568274877b1a8c0c6808305fa037c82583a31312017405c86ab0e961bec1de85bd17ae30f21dec18d189a317c156905c873b0e7c5458fa68523011405783bd052109e632e8a2b146612d42de8c9a8307198402280af18b60634041806b0cca19740c18ba3188a319c6498c2300be0bf406f839d011a42bc64882d10122012c07286db0a1a09e42a286870db21d2c355902301710e766338c2305fa324c330830d18ae0b4c519827f8bd228d20c1c661008a0c340578183073a0ef4168827f00d61c345c942cf8b7616d416789c084ff023462d818d010601ac332865d0cc20bf406f866f189a2e5c803804b01ca09fc28682790a8a1a1c36c874b0d563f8405c427f989a188c30d8409188e162c13f466f81be0bf4046818d0106199432e866100be19bc1ff80b90d4a1d8c36986b70096039436d850d0d0e09e42a246db80be02342048231046e0934366c6f1041a30da35bc18d0106037c02f83ff01721aa43aa871100d63f6c5d046878a1e03940258063036e058448080a68cdf0234118824d0c33083461d43bd808a02bc1de870d0b7d0ef6330830d0cca05ec1de8c290ce6309a1dec65d05fa0ef43398b87178605944928915023e24a21dec65d19362f1425a816512490e7662d8c3f183a1a1c63788b300be06340418bbb01a602e435487550e223f72168c08d0cc63ebc11841838cc2011418680af18b6063404186230c3613fc35b86bf00c6060c04480e5019a0fc42048fe10b160b44169839d0fa61a9c3b286c90dc60ef400881d102a2074c62643bd845e16f461482fd0c1628d2168cc5f1836316417e827f8c123f320c1c045015e198418684ff0cca198c12d817b05a209fc35b8661008a0c3462d865d077a1024286850f03050ef602280af0cc20c3427f866502f60b44169866304b61fbc35b865d0c4e186c1de81d100be0b4c62d818d01060fc433787650d4e18641ce466f85a6020c37181d3045208f45e242d18cc6096c62d865d18be2df461e8c1b1772017c17e81650e06249447989151252134c25b85cf05b20b4433790b08d7f01ac5d58b99172616f41698f0289ff316c32e839f187e313c545868718de204c5318a3305d6074c3b286db20423192057c663008a02bc0468231046a076412f8027003e1afc805808d046a076427f46bf80d6402c5cd45f9841a30d227fc06b202e2e5a1f2c06b0cca19743308b9b183a31b407284b5019a102c2a08c690a222a941748a5e815f409c057427f983242545db40af808a316c0c6808300d602bc5d18c4518ae017c0e882d304fe1c7462b8c670cba198c12d8bbf047a03544ba82290dc61d9435380b909fe32447878c8d07ea320a13fcc5705a601ac5d18c670cc20c3461182fd016a0394025814d0822188c30d85f884f3018c1f2414d8cba28ac0358ba300c619943308c9109fa28b41f2853e816b315c6338663213102be022865d015e1ff478788af07161ab438e82d30cba3c3c0228c5b031a020c0358b97016a3c445d4805f03a20ff40a687650d4e1bdc05c827904fe28aa13cc06505a6063404182f920ba0aac09380f902a21b343a586e704f208a2356c2d3008a) (ReplayFast.packedGroup 6 0xbbe04783ba8413019c104420780ce081a105c067041508d604682348467023411942d18cba1322167c65d09950aee32e84cc85231974263412780ca049a03ec06300f9029e04480a6814b0224052407980c601e20acc08b02b1055e045815682bb022c0ae427f8cba133a13cc06b175509d60358ba6846301ac5d2422980d62e820fec06b173d074e0358b9a839b01ac5cc41bb80d62e5a0dcc06b171d06ce0358b8c82bf01ac5c8415b87ba10da0a6c67d0cd9040e182866d0bba07ea080c67b1df502e62538f2e816b063402f82ad0ee901ee0cd8525038501de286844d099901d63b186c6808b01dc022808b00d6197403a819702be009400e8f731746021c0cb8fa502c23ecc7c2806b0cba2e6c5c7901917162e34132805d0322010c03d80990d361d9435387d301722e941fe8f0f175101ee0358237047a41045cc4075808a01ac05a807700f6296438a804500ea021c7c2806b17363ffc5c78b9300ba064417e8b8d01f604a4080819f17520ff47cf410180d63e145c7805d0d963e9203dc04500d601ec05ac075174501ee0228f850c4e186c161866100ee0c3403d80758206018c3328075201602fc05a407b8d4604fc0fe83a3010e316c7c2807b00d62e5c5cd8fff171e2e4c156819101721aa43aa86bd171a02ce07d8129023901de03b8067008a3e14045865d0c4e186c059819702be00c41028f17057902ce03b8a5900ce01147c2813f0c4e186c3308663029a0c2c15e815b03fa3de4102825d020202ca0a6c07700ce011409f814d03fa081400f80311ee202fc03a80b380ee2964022806b17462e6405985bd1755053603b814d01de01140818fca830700cc1a7414d80ee019c022806b174602cc5d5814d0a72053e045819f0c9d05360358a59173216f41ff826b1f0a2e3c02e8b93030e021c5d283b901721a9c3b286e30e320b140ad8237045600540e783a9172a0f1445c8b8a816701ac5c98187010e2964033808b0cba1acc11885710c06081c065803102bd01de022808b0cba01dc0cb815f006208d402280771f0a189c30d82c30cba022c0cb815f003a00947d9813f03fa3e1431380b3054905260358b9c816703cc18080750d4601ac3328663172e2e8c5c78b99055a0e842de80b317561acc1f541038116199432e8bf4816b05fc7d24077808a3e14313861b058601da059c10313b101de03b80ef00c6022c332865d182101ee02e805f17cd01de09f81fd1f0a022c0358b9717462e4c5c7826f030e0ab403b8bab0b7a2e6411a80311ee2067c29c4077810e017c03586b3174a0ee41f980b90d521d5436e90a5040207340e88235173101160228a5900ee06cc03d806b172240ec82c407b80ee30340228a590366302c18a83fb180609ac0358b911f82019c07786b3181e0dac03d80b517f501ee030818701c2429a03bc07700f6189c35c82a680f702cc169807b00ee011452c806b0cba198c5cd814f0292060c515827712ea2e7412c81d70299060e03590351e21052602286610612053400f8148829f01ac5cd8ba30cba2eac1c58f0f0739052652c814901ce02240358b9b00ce1974331814d03ae2e5412c8239014a25d40dc8f271e210536033861b0c4a0814158905a829301ac5cd8ba30cca1974331825b1716205411e8f0f12f225d41f58730816701dc0228a5900f6019c0358b9901da315c62786650cc61ae403a825900963fac0278bd117723ff462983ed02ce0f2447b407b80ee011452c80670cc603cc03d80b30292047e079828a80f703cc03d828e816b3e340798a590cc608a4059c067009a3dca03dc06b06022e7203bc66100ee0c340228a5900d601ec5d18c671846315c05a82fd05a6012c0728a33029a40d413f8c9280f7011403b8661061a02cc0a7807b023e0b4c0dd80670305050e0eb81fa823f19841868a590e2a317c52c8c4f18360bf43398c5d0812037c1ff80f1031a3f04033865d0c36189462a806101721a943b186d3023e022402586870a1a06847958480823f0ffc7e0818d189e306c06f806101721aa43aa8711062a0bf4332817b177205942dc892880f7011403b8661061a02cc52c814f023e0b4c0dd814300ce01d4332865d0cc202fc060850d0a8a128c03d411f8cba313c62f8b7d1836316417e8609157e2ab408f8a348287120c0a182d318da309c17e8278829f1acc0a741bb8cca1974331804b1fd6013c81783ed123624741d08918830703c403a414f808a01dc330830d0166063452c87151f82019c2ff80c50182032c208814f090606ec1f2804b0ce21a9c35487650eaa1b2437187110df217ec52c81bb031a019c2b8872b04ea0d5c6448c85184212d4071860b05dd02ce52c806b173602cc81a86be80ef01dc0358ba30306011203bc04514b23f0403b8183031a29647bf806b0cba2eac5cc8b9307fe16f41698a631026074c3b286a70172033c0698b8b00d629645cc82d30b7a29fc311866305161694127856914e501de81a807684eb0fec1f98c84846301ac5cc83b9174a2e8413583f300c20c541b58fe480ef011403b81830b7d08a612e828a80ef011452c86b3030601da0ddc6610cca15040308c551912321461082d30a22202a0c1c5eb01de29640338663051605267c6825c80ef01ac5cc82d302910116022807717fe08546024101803e402a03bc045030601dc6228c6700d6))) (q (q (ReplayFast.packedGroup 6 0x5045a18aab1ac632946cc8d791b46036c156812b125d2aae046808b02ce025c5558de7055a1f725a1c089011a36840b38dea9093088c2d7888a8f0b26241658a8b0f2a2d0c3c2884914962dc62d787be9093088c5b847b38f6605144244b71939221623c2c0bb0036022c3c282231e3a1e8c3dd886f0352381c6e6812b19bd1e16046808b1c1202340458e41149637440948784968719ec11b80bb05160c32525c08d14962d0c0b281671bad2d0e5258089011a358c0b18d8a9433023c022485994321eea3cac08901161e543ccc4f3037e05ea3cac08901161e643ca84f902f91e66016820505b218c42ed8b4314e613dc276879910b2122c5a3c3bd208a1d5242cc08f011a1fa44318a7f10dd1e6631887990fc221645ba8f06968702240458b468f2b0b64318808901161e543ee884b1e0e41145a183bd168f13440be4b438b9e214a55fc44108b929e6047808b09d229e2555cdbf05a636ea545ca61103d29fe11183a11c4a0ab47494a79888e0aea539c089011605f2531ca63055a36ec70381691aed29b612d85df14cb21fc2d2889294c702240458e3f1b9e05a46c146bf811a022c16a8c010d7d298617687fa94970224046808b1b0a39040b48dd08fab0bb417487d4949307d412e4a4585da1eb251ec2230ea31d442e14a3387861a343064a19828a219a507c62b054d1f1e507888b0baa1f1a507c5c90b9e1f22503c25105150ede0e883b693cb173c3f949d188760faa4e4c08f0116113415d49c190ba122c43749958fc2122c3f449898056030c09347258e4a0ef23b9c77308b525e60b38d9292e3077c103492fa112079e7ca811c83cb07940f3862e9253075c103491d81e60c0414349198af60d6a48bc0f30336033248ac5a70b422b7a487c5950b36163c56c490780ca11f2426c4f30ed9157e2a4855e906f241c41b83271099241e1948325107d24061e283c11ad11cfe318892b05ba2dd22bcc57906a91a862528f4a8d1f03d40738d6e828f12d41d34015847a0264350868e80130ffc2de826d01ae0f1404d86990dc217d41d483ab0012005439f8147045d23c62da84b291733c2c6b648b581f603fc6ad48b382123dba457c05d1f3d206602a8036902b154c409c6490c5d1dee201857306ad1cb629c877b0e5a133c2f485c11017184433a47fd893a128c1a5425384a603a4054425584aa0a9a3f7c4f9014605fa3e9c6790cd91f1622682d08cb30b2c1a8c6430cb10d261a4802106a11dde02983d70eeb0c641a5456d8c5615b23b9c4ff09651dc633b866c8edf13a422384668edb1114826476b83ea0a9a3b4c34108d517162e783e5099a17123b3c64b09091d9619d8763888a11a2236c33b08d914ee33d853a8ebb1114233475b8aa200da392c72508b91d5631c8f568e771ce439d8723208a11743098f568ea715442a780368ea313341f2474b8916116c191817f07de068c20a851c897b135425e474784fa09120ecc1d904651d0e8228f568e8319ec33644bd888212f239fc08707fe17e239ec0891f511cde02980a68e6741e483f83191e3506560c8818d032a382a2f8c19b01ea17c2398c05d0d0e3ce4091472f80860174069872b01663eec34c472b82d20262393c4f302fd1c86020836706ae15e62bc80728e3b1c64769837d1d991c661b383711d9d1c5e27384f102b2007405345098a1211341484715833a04140ab45438bc20fb229ec5430cd214f2388c10902ad1c2e0ce81268e130644156811c8e0f1134273850305211c0e0ab8fa302160a4237fc5330cd90e3e1c7807c8df703dc14546f98aae18ba37bc4f70cd91bd6183866c8de70c0c33646f18d921a72376c29705451b9e07b828e8dcb14a40e446e38342049a36fc01b1e391b763728fcf01691b6e24f84451ed91b6618883548dab06d404d8ff90da91b4618d834c8d9b138425b46cb88221802364cfcf201d1b1e1e5809a8d8703c478e46bf8de60f9235ec1dd03f51ade8078fbb0d611ad62fc909c8d5f013478e46ad8aee1aae18883568d533ccc2af46a781ea070a18dc31d063618ba352c4b30b6a145a351c0f508690ed609783b4858303fc09142b985721884160406d80ce01b20d5c08103551a6e042875a8d270fdc83e468984de2f5a343c3fd1fb11a0e07e8692816706140594681830a41c233fc3f5215519c604090b480e7016c039455f8c66157a0a5c08302950276040809c845702141154151810605421acc06106b10d5e03083568133020404c43a9810e0ea21aac06106a90d76030835c86b701841ad420180be0802091c05d0245048602e8120823b017408e43a7810e0e9a1d5c0870755026e040809a88bf18d422f445d8c6a1172117c085045d116e31a845a845b0214116466f8eba1b0a32fc75d0e81120e3b58482802f1d5400b46198eaa1ad22fcc76320a10ede3b183b68beb1d8c38b45bf8e121c1a2ddc7090de916e638486ec8b6f1c2436845b58e7e1cf229cc73f0e5d13fe39f8726899f1d443a344cd8eee1d0a265c6ff0e6d13263a5873287771d941dd44c78eca1c2a25bc7730cbd12ce3b8865e89071da432f43e58ece197a1e1c76f0cbd0ef63b6865e802f1a0c00b43bb8d02005a1dbc67f002d0ed607f805d1f690e8e3208f68873f13dc7af439d8c863daa1c5c08f076902b604480ac81530224054420580ce0812178c08f076d) (ReplayFast.packedGroup 6 0xe0c68748418192031c03288410a192796032844509011b9e3738ed690b327943c3428d851a241c421c0c9018e019428686431083113424048399a6a04c4668428d94f2129c1468842906f20dc41c8cbb00ca018c0948cd09073019441b806319d920de41b812f026a370a41bcddb025638423eec2011f2e048a237cf050f6d0a3606480c70a1a1974250847308de2dcc3ee86530f320b2c41b84eb051a19b241bc067005200641a58859148a39dc7398e63149215dc41c88410f8620da522c065025e291441e485980c62162146c0c900ce018c0148019004e17741a685ff0b12155c317828d10b333cc6a38d3f06ca20f2146c0bd0bc20a3403282a114c221625b9c0c7017a07243cc82cb1bea01940318d3316e304ac7134843894e210c5b847dd819202f421d87dc9087129c53c8063019202f45b9884308763552421c2cb16ee04bc4214b7780ca38dc70b837310792dd6032806319ba2dd467b4b73818e02f45b94b758252331a5b9c2cb03912dc63cc8ee296870bac4104aab8192019c3208a8b8bfe162253cca7914fe0e94531ca630f0d29fe0338065057129e653c82c70f0d29e61658a6385d61e323e8c7e703621f4241ec83d0f1e06c44104a61825e04d46e34a4986fe39ca522c3731c6527960ff87a0932b19b427b84f9069522260338373042e3aaa437c7c30f3d212e4258ce9042a33aa431c0bd051d21660338063109633a41088ce69097085c10f8e5c9087019c0318e65042e33da3fbc4ed0cd91fce65c82171bd11fa62ef81f50ada0a8a3f0c06700ca0a5c15f47dd80ca018c7138d33025e39ba3e1c0670f5b15342c34799819202f421d47958d2e1c4c1b68355000e01ca396c4ed02fd012e025872c8f13013c7c446cf819603040e4469f86320e2a261c4c31edd052e0f18204802b0b4c11e869f0296000c00880148d3f1b3c7dc86e90d3e1a6c002809884c312d40a8401584c20052160c18b05811dfe073817101491d1622783210c5d14260c88122876313ac1d885088e5b039403c46158c9618ba2f6c4f30a8117062e484fd0bda185430987450b8117b627e85c90e5a17b23bac54d0acd1db62b4856700aa1dd2394c64b08f51afe14d82a68bdb134c27e84b889ff1784051825a899b0cbc19f8036830700740c143e580a602b21d2c64306110d460a08351074a0c241f285af097b166444443e5910a167444943a586a20e94442859d0c86224a1d2c5af06a216c42cc8889108619e405c435186a20e9432083e50b5e29821f2c2ed0fed0e96017814106120e9444985a9143221ea1d2c5af02820c2401785a5143221fa1a8c141103616642d78811103e0c2e32083098cf2195a017c02f06121db440f402f85da00ba184c679028202ec1458308852b129c1a84293852635fc1e08d7a85270f141e48e2c812700b4102402f812605043fd8293005e1f9433c8141018602ec4e484ed03860c2a017c08901160a543d68799005d0e764788518805f0a543d687e10fd219e406280bb005e006c1a884a70fb229cc27c87dd086a0d2c20d83251db10a563f48679018602ec0458161028a0e743f08789038606a40878dcc8527024c3fd8679028202562528350812705044c4808f0f8613fc3ca82ed0f5a1fa442580930e0e1f92049c7e109c6279416c8631028a11041f28729099a12f425d83fd028a1f8427189e50efe0b64044807f011a022c3fb87f304460e946c28e090d7e024c04a81930c2e0a5414985c3077617b47fb484b94f21f940a2808d0116395411187f2823f047c18547c7885e15123ddc62b03f60a8a3cac795011e023453984f909da212c431886f04460e8476144ff8f861eec27f43eb89f20faa27fc14105da143c16c863113ca1eb43d989950fc2136c25984ff0b6a022404587c7034605da3e3c4db011e022428e8a7309f213b43ee87e50882216422d47bb82821f1c17687e114f21f940a281610a1e030c05d808b0f761e223e3c7c30916137c16c86310f8e16bc3fb47c792561d643e384828f870bb43e1485d8796117a42cc3cb078236ba3ddc1c30352390a0a0c98905962a2c0a087bb10b216bc3e4485990b216bc42e4a19811202344e0c5df14912176016820506021fdc044808b02ee1efc3d1ca4b05a61e8a42cc089011a096c2ef88498b5e2122429c4a908c921262d4887a8f77206c16585af15151ed6335825a82830b2c54581410ed91ece044808b0f3313dc0be47958112022c3cc47858c8e12023b6c5af103513a6277876c82830b2c54589890f2a05043c2808d005a081406180bb01121b7c3dd830103862aac27384f109d21ecc3da8097168632941098d988f6b023c04687ad14fe1ed23ddca4b14891b7e05d86de8f0b08dc05d828b0f091e8e044808b14c51e160a0866913120b2c54587950f0a0c32274c4d105b218c43f988590c7a13a427384eb1382214c2ed87438e860ef23c2c223018602ec3c2885909ce070a3c2c0c30176022404587bb0f46070c27784f110ba214c08780971ab505064c482cb1516286400d878506023c7c0a08849155700b4102808d01163924729821319c5050600d8f1f06021e540168205011a21240a08aab16e2341c10c8e8c96e3083c1068d18955700b4102808d1cf63a0c1098cfa82832124182866d00363c7c180802d040a08dc044808d03f6040c2b2818d16e2)) (q (ReplayFast.packedGroup 6 0x1a2206bc0631a8e05840338d0f04520d7c02c8171195a19b4040804301ae2e3c69d86c71e2e1a6469382630bf101ee03380631a1e019466a80c7017a009403d81c10386352c18085351a4e351c07183f70d12055c672411380c60d7c06380bd00520064243811308ae122422c8d3b069605cc1ef81cb09e2070a1efc06300ca33540968487018e00945c5879d19ca11f4281815883972e3c031822903950dd6295890682e70d7c08984570052006403184591a760d2c5c7806519aa04b407d84f902e605fc2438063045219b41828ba1018e02f40318d4b0a5607220b9c35f005200641a584f9171e019c0318d0f00ca3354114877707ba028c6a28d47010e0fcc5df8d2704c6038c4578185031633c43bf8ce48227018c0328cd5025a121c063802510ae044c656837519ca05640b9875d0f2d0dd6031806519aa04b442b8113195a121c11480bd00321adc05380a517160dd42f081cb80ca11f433683050a56072a1bac06307be0f8c6a383751a752e2e031806519aa04b467881630f051ade031806519aa04b42438f5d0f2d044e031806519aa03ec5c58ce503161adc0894b8b818e00947b74857890e01943b7847d09f6140c14686d590ae125443041138086059c08943d7805200642778b9a836705a436a404786be032405e8047087606cc1eb8a7980c61ff64f28d3b06ee351a023c3d703662ea40318047197e018c1b28cef0a6a27921e7c0631a621004064905f06ba15c42bd86011a71011e3fe83d703662ea45c5806314f22f040238d3a835714cc0d5404780c608a41af83771a8e14cc0238cad03570f84336404780c60ddc6a38533045206241af80d3008e19b406480bd00c601640138437077e17841e782331a8a347c1fe8269035608f41458d2687c3032405e83e1086d2f060d983d700c60d9465e4bbd80ce2eee323858694f314b453c49e586d6279253cc06314f2330a5dbc4fb00ca40da5bdc06500c60d9466947fd87ae06cc03380631a1e0d9468643d786fe0f5a37fc64709091a1e1c28ee487af06cc1b98067042e3a92138c5ad0f4906ce5d48bb703660dcc031835f0052006406480bd16f6330c3fe843483672e2c5db8ba917762ef40d9837303261004064806700c601646618cb707ae0f341ee85350aee330464e8cb50d0e034c7f18fe704e217fc66441b389e2018c0d9835f00ca1bfc6e34bbd97762edc1af837317792efe3798862977b018c06480bd0876330a5ddc36b176d0f5e0408087193a0f5c6604bb7976e37fc0318385197d2ee603286290c3a12125dbcba906be2e1c296806304521bfe5cb86fe976b14d43cc4bb3870a34c25d8c62d0c4212125d7c37106c634ba5d5c2131da11c66109871886df0dbc1bd8d3a97532e845c54ba7974e0dc41b68ee0974f3b741c18eda974b018c1b98f3e97470dfc1c38ee6974313ec4834b9f819202f45cf8436972f032405e8b96973f3c641454b9d8cf60db41b886e70a4e218c76a46e78dce3bd25cdc4f1069508361068d2697330194312861b09012e5e1ed8436972b03240148b93a16e01125c8cd4f079232c255fc4d5157d083e1078e8a971f00a400c834d0bba0d2a522c0671d5a29147554b8d870a0e1c7784b8b9716018c65f8b8d070a37fa5c6c063171632fc701835f170e1484700837d1bf2018c65f80651b8a148470081330a523774014801909d2140c1a58b8f07ba374c0bb8b8d1ad52e2e1b98b8a971f032406380bd004a05640ad8726971b05943c146a18c861a825c5c063198e0dbc0318cc5171a14845c54b8d80c62e1c5c5cb7b19852e263898fe31e6e3f9c005900e970f0d7c3cc4b858b66221a437c7a71eae166c31b87a10b4e21ba5c1c54d0ad121d62cd85a710e92e06314861d090127961b28d3e8b13191c4f245858b1218742c24b7f89ea1d725bbc0c7017a07225b9cb731c8a059c6c74b7382d2058c6c34423870a108a5a1c135025e37123b4c44509ea1da241ec6390ce91f9e262850c88470dac03180671a1e019466a84170846031c05e87e719e2070c0c882ad04de1a246728171195a32fc04080fb0d091f9e1b5806300ca335441e8129197d1bf62f080a307dd0e9e37e83a68fc3062c7d047d1818e009478281588f1b1e34650816719bd1e360b48163193d108621087e6851b210c3c6828d16e6129c3f087d11686031c05e81c9070a2ddc5bc812916f52df6031836b1a612dee0318b7a8fa3031c05e81c90fae1f441c28b7696f70dac65f4b7980ca018c1b58cd496ef018c1b58cf096e71e3414684a7107a1e3a53cca7906da0de46fc4a7980c632fc1b08cbc906f01940318836884310843fa42c98c8a0b241844a618bbe19b2421c64305960c223c6c84314c21e3403382171d6d29863c680631086355a41ec79d08421e923c6c78d0cb319e432c478d8f1a20f4109828d070610540318a6114f204cc1cc878e8fc3191416387e094f3031c05e81c900ca0a3c7074a618a2a04e43ce483d851a105406380bd00ca018c0e48a6119aa332c1b483991079298614680c7017a018c0e48a610f3a14544218cf694c3031c05e81c900c604b40988cb48f1b0a3406380bd00ce019403181c90f1a2984666813119d129860338065026604e4706478d817a0a3c06381c900ce1e343ce87a50a2a0a0472e4a4985020bfa390c3110e412916033806306d2) (ReplayFast.packedGroup 6 0x1b0426583cf07763d5c20085010eb21354220806a879f18dc31d87c30f410eee024804702521e9c243807b00ce3d5c3ab8ef70cea17942c285730f410d4e33a8ef91ead09a61b5807a84970c145bb420f819200a41ea82f081af23c428e40b3830a035a035c72308b501261af80b300f601241b6837106ce01ac77583d700ce3acc1068ba1041e15141258f171da9092e03382131d65083e03d8213173901ae059804900f62e84107851f0a4e0d9c1b8806b06be019c12580b300922e84107835f00d62e5c789426382d2058c6c4420f86be01ec1b8836700d63bb45cb83d70e82083a125cea7173e1c62107c07b06da0dc40338eb704261b9a059c35f019202f421d8ba500f5026e1af80c9018e0194014801908fa083c1a5876f0a19012603d8ba5008e0124096807b0166026a107c06508fa2dfc27d828d0daa122424788728167019423e84fb0a52083a04dc12d06c603ec1af806500c611f427d8b99041e149c2748503049633bc0c2900f0d761b047fc905f0166026a125c0290032056c5cb81730fa20d2a107c79d051a12543d3417380c61e340bb878281370d8c1af80c900ce018c686809b0f4215ec3008d428137032405e80630ae20d7421b8007062a0efc04d8d3d07a232aa059c06500ce0d4c3d08647090218a42c34049808e03ec03d835f00c605cc1078cf5030a02cc1fa835307f6354c3d0900f1aa2162435d83df0f2e3fe46a0832500921e4c04d83d1196502ce0b98063008e083c67a80671a2a01ec15680b281af037c45740b38efa061403180671a2a03ec1af80bd00b202cc35d82631f8e038406980df1aa632cc695815b1a820c4402480d71a42092c145426380ce018c1378d14841f0d7c031807b041e354c1b08d4104c60f5c1344263841a01ec10780631aa6011c07d817307ea2ddc03380631a2a01641808d2b04c6038c15681910efa3f1a1bec2ff0a3a16d4382417380c601ec0b983651a810dd62ee8f0482e7018c023812919ea019c68a8275041a0d7c06380bd005200640b98d5306ea070c0e48305055a26541af806700ca19ac5c784670842187c31682c286eb0d7c1eb8063008e04a467a826984d21d745c7426980c609d41ba866c82e7018c13a8b9702e508360238063041a09a41be812b025a34d21bec26900f601940318cd106e238a2134c047041a20dc031807b06be01941348cd106da2ed45b8426980c60834023812b06be20dc5da8d33041a011c0958b7c841b018c0e5820d16fa34ca106c0630396019c685807b041a2ebc6978d35062209a43608b870a420f3c69b426980f6018c10681cb06be2ebc69a8bb500c6072c023806519a203ec6768185201d08361af80c9017a10ec13483bf008e018c0e5835f02b632a4021806519a203ec1068ced030a1bc404d420d8a6a0832134c35f019202f40148019086a13a41a5415b819202f40ad4159805200641f1815883970dcc03d41138a6614b4336407b86fa01ec0e5811306be2e9c10687988397044c03d835f1e2e09a41be83bb1da60e0c0e58ed087770df41348113077601ea1efc02900320f34785876f06950eee1af81cb042629120e5cb9703950df61af807b02262ed41c2888884d3044c03d835f17462ed40da424d84fa0b7417f420f970e083629489068397032405e843b00c608a429841b586fe1a1a0b9c0c9017a14c421d411380f6044c03382171cc1044e08981cb00f6019c0b981b4839705cc0e5811300f6011c03380651d5638cc07d886305f20ab45f641cb822601ec023806702c205a40b98eab1b6e072c3f8820e8397019c0dacbab1d5505ce1c2807a82b3118c1a541138226061403281891c6e01ec023813500c608a41af8b871e26147c0ac83e102fe1e0a089c35f019202f421d807b008e05cc36b81b5026a019c03281131c3a03ec3644113822604d4031822906be032405e821303561e0c21b80bd0fde0f74145871c835714b40d541b580f6011c09a872702b21e0a0b9c50f00f6011c09a80d9036a05660638161004a011c03d811316e60564273816906be05cc5cb837f1b6505ce03182291e2619b429989068227058c0b080c7017a009400c80a709e20f741e881130e0e0562089c06304520d7c72c81ab06fa396a03dc0630452011c1af80651a62335407d81131a9201ec6788129030a403c7e786d702e6072c6a3852d049a034c106424d8a5a143c031806519aa06140948229036a05a4106c1ab1959072e287806300ca33540c280fb0252403c7e786d70d82132c11480c7017a009400c80e1036a05840b48163195a339405380a502b21c5c2f084b10cda148c6a583f70a0105ce031806519aa011c698807b19e2061407d8129201e3f3c36b835f0f32351c0708423036a05840b48cad00c6072c0b98d1e83970384031806519aa061407d8129201e3f3c36b80671a1e031c012808504d222bc20b81b502ae058c6724173817a0064052806700c6343c0b9824b041a340204dc169013505ce05e8019049a029206bc08503a20eea04dc0d3013501ee03181131a92019466a80fb06be035c03d87991a8d01ee5bb806300ca33540c880671a1e0c046938263055a01ec07181730d0a1a240408ce502e232b20b9c417083221c206bc0630226352429a806519aa14946a581931a8e0fdc29b807b09e6019c687849d01ae339478b8d2701c6))))) (q (q (q (ReplayFast.packedGroup 6 0x113c784497f850225fa4e8c701202126f62ce8b2c937709f416e8a328e6b0b740d88735096d26c632182c70cb5267620690789337113c31749998b5e2b2a029c0e700a605f24cac33f0ad525e62708afc929309ec1408982927f1034178493d8a9a056a49bc54d0ad518361e2860c922b06c417f47738ee6245249acf491ead039e0bc817d01ce02a248cc01f006a0d2a48ac91509ba134c573491595d2135c58848138a9a204a488c91111c1123e245848f09262322488c48d09222b4a487c4db09aa2cea486c4db09aa2a92470c8e1119e122446c48f18112023c05d80c513a11e3e023878e911316bc46645e789a62c622a5c54b0bce170a3a1c6310e8521d603180bd019210e41ca4873839205ea382d0790e0a1212437c17902fa039c0e4470b8e160fb241ec5e9107909861d082608fdf1fbc2e685cf0b92266a429c8530b9e17244df46c98bba1b22431c48310af1c0417f485396de17544de482189b6134c58a47ef8fde2c2c2ed89ba8fdf174c2ea89988bb317642ea85d1136117665b185d913751f9e09384848fa319242aa862e887b10f47ab47c3956a137c496479f8c622d1a3cec6470c5d1e663cc893b09ba255a3ccc4e509be2bfa3cac99d09a6267a3c9c79309a6136449f47939622137c49e478b8bb2120a3bec4e30ef91dfe26a84db166d1df626a84db12911dde220865e8ee7135427084db15e51d6e321862e878713841e1474b89b6243239cc56f0ad20d143ad47358b7e404232fc6350ee5105e32f84168e631cc439a893509ba24fa39ac4df09ca2ba2398c4e109b6138c49b472b928e1394578471d8642155a38cc391009e0e6238bcdb90c1636b22c5c6470b151c2e83f840707dd0d0e27a834308d51c1e02388208e0b032c09346fd92223d5a378c4f90eb21d7c39185b50e951b9e245848f15a11b56314861d08f51b2619c877481eb03d421d46c78a9a1ade32085808d371144317469388a204943b34687821e3d9a341c2e914ed19c62e884b68c7717245b345c196de17445b2401584ca00522d1c0dd0f291686076807c8b1f064c39844178b96105a2afc373174509862f485c0831f063c13045458806246229bc58f122914ce021872a8a5b09ac34d452b81c21a4a293c1350d051166277885283c3078422c41cb833e072a125c5370495148e27c86fc8a3f0414385451b81a219c2280c65d02ba00cc7d180cb20fe0112265c6311e0d09a60cf8268812b19dc04a44c3883e145a252c1bf0bd90916375824488df127c2324461a1a60004007857888b30abc104442383ae0822210c62d057d0d6618883588833103c30144178652157a1f0c3e1082e174c2e88b00882f0f845b185d716150f862e485cd0b962c0a131c26312f2391a1efc4ef08cd0f5e2d185970b5a2d821e8c5ef0bd22b721e7c6490a9a16021d6c5af0b322b821b8cf3f06e62e321b1c5b10b5e2b6a1aec58d0b46168457042b795b6243c56a42698216130a107c555006d08360ef8232839710343f341ab811e019415b82b503c618bc190803682b7191c2c0409b84ca038c3058a9e80f7020c07f818b0e6901263ce806509161e9c23e84fb0519011e06480bd00ca0d7c03d80490356026c1b8836d1c7610ec0d5804900f6011c1af806501360dc41b38e2f06da38ec0ad8d81039638540b481350e4e1e0a0e5c35f01360dc4032836d1c760d9c7178b9700c606e4298409b80ca018c1af8cdb06d20d8c66c8cd3172e026c483806500c606e478941ab80f60dcc0d541b389f205fa0d5c063009201940d5807b170e0dac66c41ab809201ec023835f039608341b3803d0a5a148429985350a1e019403181b9019202f433681ab172e384c7188d7b01b204d40c483ad036508360e5806500c601240dc807b02260d7c5cb8b7a83970194031804903962de466c406b852e0a9a024c1cb00d60124023807b00c60834094820f06ba14d4134435d80d629e2138c0c90bfd09a61b28cee841b01ac03d820d041f0d7c031879913c908360248271094a1e9a0b9c4d50882116a035c26906be0124106807b008e032405e806700c601ac0b9812b079e1284107835d19d233cc2bb888710ea0d04274843486bb0d7c0338063176a344c2bb8b84841f04ac1af80fb00c615c41e883d7172e083c6a783fb062a019c0318d1306ba1c4c0c882ad1e6e048a1e8c0c9017a018c1e8824b087633ca1ebc12b06be0f3c2318b950cd90f3e5ca8063005200641a6834b171e0f5c1e7854d17790f5e32984af07a314cc29b8cf2879f019c03183cf0aee344c5da8ce8879f216c087846e82e701240b984a1041a01240b9865100d609a4191848700ca1e5c252879d051a136c27d8485087e116c39187390a3905ce1af802900321e9c1e7834d07a21f0c0b943d18f4e191c0b943cf80d609a4024848700ca1184274879d10de1d7c2da851b09f6121432583bb8f0e0566176878a80d70124023835f025201ac2878159095e1e9c1dd87690b4e1e7a1ddc06b008e04a4024848702b221bc3af85b50f4e09a43c984dd0a2e13ec5dc8bbd02e7166c3d0415980d6143c023812903460d7c024820d00ca00a400c86510ca60a3427d8bb7094212141a58b8f089a1f443368159039605ca035c047025201243ce84a5008e04a43ce835f030a0c8c024848701f601ec01480190f4e13a41a68797201e) (q (ReplayFast.packedGroup 6 0x2042532cd070b7a345a445c02d0412023c66b8d1117aa0ab43f64867818a2a2a1d3c31507f60d941e483a706ad024e0498a648f77031406186a10a19024e3dd8641018a024c54547bb8c82031405d80890036023401682c9058e195c33385ff051e1adc12d87ba9037199c12d47c98f92222c111881a80ef2fbc03b888f011a347c0478d450b7a2fac6a64077811633940468d1f011e351411480c5018619045f886570cd219dc2ff80771a9a2f34167886697e30b1c01682051a1e022c672808d1a3e030c015812719aa0b4c7804bef90ee164c2cc887a84ff113413f48678b7a219a5f6cd4d0aea343a43bc8770b4a22125f5c0c50bfd1ce62ee873897d318841514be78bba159a491ca9b09be248a5f2c94709b6255a4a0c4df09b625025f1c25d01d2029a46ec1bf0a7d1cde1cb839917c60f7439b48d5963a126446a448b8916124c46e48df8916124c46f4be381d603941cc4b6596ca2cda260c31f098241fa5f0c29905452f7e2ef81f517052f762ef856888cb13d41a08464976f2edc01b49178822245a002ceab1d5e3a6c0028d9e836f14440db4bdb97260c640224bd98bba15ba518c4f708d511be222846e93c728c417689e297af061c070908297ab2f5475485731d612f562bb85751ddd2f4e5e98d6a82cb35c46ea81651bbd2f4e6ee81651ba52d865b0859d0b5216bc5af4b6197a62d9c2cc8b6097a7164c2d28b6c97a316ac5b34bcf8126033241cc839027204bc7144bcd9a9612d46a24bcb843e3b4a5e2c1e5046510de33683db01ee10da17bcd0f04de0ab417b4baf807601ca4d9cbc5175e32e21c7c0f1071d06860d08f0c90df077c102451790de06640bc4405880a0fe428b471b8926138c3a1442787e6109a374c4df07391b8632189b287ff154c2c343ab88a212021d4c2c51ec508b616286ec845719747aa41459e6211ea04ec055174501a60348b468013065c0ab40058b7a099c1ff83c5001208f40038005075208ac374871a80130f1411e85bd04ce038c1ff8009013a1a6437085f5045a05141d54bc987f60c541aa4bc78326048a5e2c135025e37025bac06516ea2f146f0812f1b952f1609581351c2d1f6e3218832898717843ed87f509ba130a5e1c7f5083e1f6a21ec4db091610f25d3c06700ca18ac30e82be90e3129c483486b80ce01940318ccd1c1a04d46de427184e221aa15cc2c5057121ae43580670b0921ae438859910d51e4e0f282348b470fd42d1468182521a023bec4ed174d150e05185428a93172c2a444a58cf61292299c77d0f25034e06985328f8b139c3e24b6389da2d8a0f7c5df03dd2e2602e8fc687d301745c443e787d219ac1f34681830a2e82020c379008201ca2bcc12f0b460db479b86810026000c2bc478b8c661e2a142c2850199135e26b83bc961b2f0c5b785d316192f0e2e485cd161d2f066fb8d35025638a25dfc23504b921ce045808910e50fb6044808f07d92dc62af8b711a812ede14e8ac8976b187c310810c9767153c19a8566802b035400a477789aa1dda5d7c1350252333a5d5c57f0c5d2ea60df8726914f0ba445348c9868e23220f7c55103de15a24cdc64b13352e5e0fc8b9695ff0a5c40a47c58a061f12224c335089211aa34dc6470d352bc657f8b2309ba2bc257fc4db09c22bfa439c0bb018621ca5d1c08f174508e611c8ebf1b5608fc7434239975208e41208da69753365c11e8e8492c30bac17489609303260426d89829523136c26e8a90974f05540be4b6382aa2d8a30ac44d0c292e960278f76886b02fc21a4b7985362de25d1c319006d2e7e5cf8ddf198a04bc6e44ba181f6403a5cfcb9f19b604d470a4b9f825204ac67a4b9d8b7a08aa4f2cb99159227925cdcf6f02f12e6614b861496e30d946a442d189da11540aa82d1127e0aea168c4ed16e20b4417881551e69054e0a982d0972f27a41524b7b8c920a74317491196f624424e1c2e913852e3e2df81b120212e3655182e914b92e2e1b58bb29593192c34d4a33941e15a24f4c299053600da464c335170d0a7614e829f006d231e46488c709322b22464c493091623221a9c63906a5244651b82ed13d1238648888e114662c8a5c3c6bf054e0a6401b4b858c96114414f862e96ff0aa4153829705990fae05183ea88c30184230417582ea19b25beca2905da276a5bdc2eb05d227523b8c4f30ee12d1e5a38e99042e348a2a1c4f90a852de67b7817696ef0eb456f859d15c92dc627682908fd71fac2ce87f896cb041c2404b6388aa0b425a3c215043e342a59dc4f30e811cce00c802900c60d3c1cb43af9e4a1ccc1d78f30966f1204371847a8e330e6438c8f1c8b2316445b6443189460e42194c32908611f1e25187c6962f190458ac677095a19524cec99d09aa135c578499d9632138457b4431864e2b1a215c43108560332382c99d0e092c4e323862f041f154c10747d18fa200da198c33108d52c4601a81fa9617127c3ae4b0180aa1af257ec5a516952bce226862e95d3113c40a44178c66105a573c2cd05492b861638f2295bb04fc0bc480b9016170a56ac5a51559035e20f80d69367129c32d491585ba24522ecc5d90b92173c2e589b29597136c3ca45498a92170a54fc4db09a62c5a53cc4db09a62c4a522c0ed02fd105e20b83bc864b0c947758ee9078a36d2519c497159910d6065843493cb) (ReplayFast.packedGroup 6 0x1b46ba821d1abe359c0eb8f7b12520acc15782ab0ae215f46b5862f06e603fc6b9819f1ab622d41da892f0d823cdc6b4905f0d2e1e8c0398455000e19fc1ab8d6f07f622e22aecc9d0993087c6b2406d993a03640368d5b033e125207fc0d9030202fc1b9840108c209941358d651ac60924145406d899232746b5840300da075c0c3406d81fe020c0c0806c8993327413682671ac6359451f8186898f0aac102438f9ade03dc195c2191ac9061e10e8d5e8243077c4378283007102ae13282731aca35d407b840b18f500e607782071e3a35643ec8d5d030e008401c804d009e15740908d691ade0ddc3ec8d5d01de35ac1fa83110ef61c3c38984c709920cac1df83c9127e0bbc6b984b1015504860278d690ae21f646ae82ab071e35c41bd81311ad6048479c83588fcb08746af8d670fbb0ac47bd47d981da359c35c8d5f04363c546b2449b89363592108c2111abd080610a8d648023064402e82ad001a3f9c342901f00220802006c00b001a1f723e7c0f70f9235ba3e5c0f71ade1f246b580f31aba03bc64e80f71ade033c2bc47c987ea35aa3dfc21f19391eee03180ef01991ee60b081568f6302141358fe68f470c6c40c479d9ace0ac46ac477b86ae15c42bb8d610827104c10340e381c60d8438f860b084d1d3e1b08d69009e0d7c7bb46ef8d8e357a36fc0ef0d8f086c6b246b5918219ce1808d6685070ac46b3420d8ce61c7a030c2670c12038c1fa806106d6087c10d8c9d1abe1ae46ae8187041a1dec187800f062a026c35a8d6d0a220efc49f8d72841b1b1c36f821b1abe087c64e86b91aba08546b081870c12038c1338283046e0fd40308fe31fce02141068d628dbf087c10d8c9d1abe1ae417e8d5c8d8f15cc1b583f50dde19ce7f1835a893708442f58d5e892b19cc6b9409f813e05fa247c8e1118e123c24d849511a5195e2ba89e105da28ba2bac2eb05d2273228ac9e305d60ba44e744bf92c2258c176896e897b39c467681331c2112d64ef82ed145912a606c900887a70f4c379415389da054a237c9011bf90f262378e05079235ba237c3cb078235b2214c3110ef504860c2812086d30fd428a83690851031604280c488db01541a744278782109a1bec2df09be0df2009c8af07d2004c1aa43df87be085c1088cfe87bf39fc10e8d0a86170c2c653821519450c2e10b821f1b350b9e0cf84bf1f450b9645388a884ff084410b8d04847f0ba40e3c2eb139501fe3f9807f042a32da01dc23f0076071c11f803b19f9098e17589c2847f086c10e82111a11071e10a8cf8836b03bc03e40d789fa1214226883a811711143ce401b89ba035a002c01b036a001450c85af011506d60da81c70009022e044808b02ee1efc3e48a4a82cb098c0b24227867611ba112c4ef095211b203dc4a907bd006e00d80c30176072403d81c080370d4411282c50176006c78e828b000a02342d787c91a36087c75c4225800a286442441c78b5e21ea0dac5a9000906563348872818b09ac5c4407f842e087c6f4407785960c2a034c23f047a3792017c5e11e0900b6310862b0b01008e1b981b4800b00140178077004600b432280bb01120234163828f1036195a016c02300ee031405d801b005a0a1c14b82c7054601a40fd82070bfe0f3a03dc4f314e5008e03b80c30046031405d8bcf00f6190c03f88670fda0bac415407f8f7626240618023018a02ec5e7808f011615c42cf807f057619a427384ed038e02e43ec88030f461ec203fc44d0f7501ee047808b04fe01dc01180c3018a02ec5e7821700f6023c046808b00fe392474984b51012209417187e480ff01dc01180c3018a02ec5e7821700f62624045819500b6023c044807f044a393c7268d8307fa0dcc068826b0d162f22112c0770f9d01ee046808b1d2a1f3c728407785920d4201dc217043e087473e402f903e001410b888f005e0ea402d80c50186008c05d808f011202340458bcf131205047508d9d1c963a7c7478e1901a200ec1fd8315044e089403d402f906a223c002821f042e016c05d808f011201fc046802d103e00bc14387cb04463a3475e8ebb1b42081c1b983fb062a034417382e50ae23f92017c0bb051e02240468a6c800b1b1c3dc802f00ee12f432280050cee1d3a002c6df0c8a0b2406285fd000a0fb4334874e87db17741f64005805a081c06280bb08720014442882b10da2144140841f1a51001600287fb1a2d0fb6478833907d90016046880d011e2f54044808b0aea15cc0028e4c901b20342ba85731d21203676485771d2d1fee2bb8d4c8f731b1c01780bb051e0b2425e46c7805e01dc5f583ce8c0717fc2c2402f805e180c50c8076897b12f4449460381760d44143409396e62f4a017c077005e024c3fd883505c6207a049c0770dbe00bc01686030d8e082441587ff101a15dc049460380ee1b7c3638811018a180c01682090f722fb2408c2eb0fd91b1e06285ff0d8d2036046808b1a3e0b4c67247b98aee222a3d8c7b90b3e1ec2017c089011a00bc2ef825a8abb357c2ae8d6880ef1b7c03b4093811a022c68382d319c101de049887700ee164c43f880d05920ba44134077812601dc445857710222202445c0c50c02222a3e7c2d30ffe0bac3e7488b805a08240478d11011a299468b8573110120464c4802d041203140468603111629942bb87ed05da))) (q (q (ReplayFast.packedGroup 6 0x345d680ef01e235946b783f506d604746b0857f0436357c6b3804d1ef6075c157803709821e8c187831f1ad20d5c6b68fe301c5047606080050c9d03fe00280ff1ac20474060864e823b35ac07f8d610aee0804066cd6b00ae35d400287d91aba018c0368011023a35bc0668d6d03020fd41b58411062a35cc1ab85111fc61c7c2128901009f013c78e40ff840e24a400f8d5f0dbe3c72030c9291abd015e02b85731ad5015e02b8d61042a126a02bc06112e224a402b40618bca0014031800d0b0a018402681d7006e154c0ad40618bca16146af805702421b1a02bc0571ade3dd46af8d6b080635a41b2831106ae1c3c7fa80f1000a01b46b186ef039e31ec2038d6d051608dc13640579ad601846b281b5031635c46b580611aca0dac30281810fb235741c68d6901fe06ac7f18d730e3e015c098418b9ad60dac302818108061f646ae820d06d104c62138d6c823b103c3dd40ff87ea0d8435540df825e1e72059c20b01e6357407b8d6f0007359c15582b100063562058c03f0ef6357410c80f31ac900e60c08d6f00da03646ae80cf00721b94801847c8073037c6b280d90ce63572008c0f720650036036802b004a00cc6b5818b1ab600341f8840107f60fd46b98d6d1ade13141c5842b039500360c58d5b031e356408e80f9004a00ac036800d1ae600446ba83930822033401c8d6f0d1e053c0788d5d1aca327409780b2807300446ba80391ac200346b98025005602c46ae87d9122e1ad2058c393001a35cc05880391ac235ac0c78d5900ba047407c801d030a15e44578fe7193a04c47f180fe802300346b9818f1ab200e46b080b1023a35ac2bd8010807300346b9818b1ab6042c084818f1ab2047407c8031175a02c401c8d7509820e4c10482ab03221a1201cc3f71ad6063c6ac80f9006200e464e836d0cfe15c41ad87131e6e08141558508807335ac0c78031040a00e40308d6487ef00346b980b1031e3564012802b00da35bc2f884091aba03340c280f1193a04bc0068d730316356c6b5818f1ab2047407c88af08c2021c1b38d6d1ad2131478540b1804a00ac03680cf030203342048d6e801b00346b0803101620fdc2958571040d0fde07c818f1ab202c40c9811d07261a12058c00d1ac20aac0c784fb0316356c08580310dfe0822006c18f1ab20ab46b580b11aea15ec0c78d590326047407c852b001a1a12058c18f1ab2064c08e80f9092a02c41c9c031010a0e4a07fcd7101fe3dda0c5c18b07ee35920c5c4c71aea063c6ac80831ad60474012802b00da12540c580cd0f7603cc07b8c9d1aba35bc09783f50fc1062e2638d75031e35640c580831ad6017408e83f1081e102c8418d6d1ade417c18a852506a90fde06f83f71ac2063c6ac86891ad60094015806d07e20fd40668d6f01e216f2263cd6b07ee35842bd818f1ab2131c156852a898f063c6ac83f71ac20ab42638d6a8a5735ac0c78d5901f20094015806d019e06040668d6f0812101c6b9858f1ad90fde09f83f7031e00c4104829f08a20432263c403031e3564041818b01f2047434243f79ad60094015806d07ee0fc41fa855d01990fde0c7813f098e12546ac818b0106017408e88171e6e0fdc16044c7976a00b42c0862902190fde01884c6845f085c64e418f820a356c07c8031045e0fdc7dc852b0822103c6b98d6d031e0b4c1c9452b8a563584015864f80da085410b8d650f7632721fbc22f092a04146ad818d0a56358402f8083023a205c3e4822f020a356c0c68083023a14ac6b0805f092a205c015802500da0fc406683f71ae635bc32780f10d6b35942dec21319390fde1fb855c892b0094015806d019e0604066840b1add08be012802b00da35d411780cf030203346b7840909290e4e11a8d62845f35d40828d5b031a14ac6b0805f0106047407c8033006208d46b181d105a61ad411785bd1ada0e4c40b8fb902a212c479884948d6b020c08e8ff507263fda295c2830a5515766b780f701e2157233fc031040d14ae01882048a4b0db43a78c9c823b00c411a811c898315f45d54393880635aa08ec26b1ac5000e0c8812f0006001c3488fbb20ed001e0c0838500e5000e0c88007000600fc08e8d5f0d8224a482f85710cfe35aa0d5cd6b0ae635ac18883f506be0d5c7f1871f0c0a14aa02bc08f00da10343dd808f081a1ad46ba85251aba35ac6b4841500da2eb464e83930d9615c42bd8d61125231ec02b820b040e00c43e584c103563562365c3f503021fb2292c41500da1f6407983930a4a19cc0e446b5881a35ac6b4841500da1eec1c986cb0d6a3572365c06d081a1eec64e83f503021b2c2b887ed8e4204bc23a8d588ef7036409c807284db09b45ce43e987d20d520c0c0dd01c20602356c3610db103fe1af838d0d5a35a2036c06d1ac21dec07f47e5842a35823bdc06d0827085c6b040df81be036c0c0cd5d0fb23272036c06d1ab202fc0c08c9d1e3a007c0c3c2830409060603687e51ab101b620982ab03023274036812f00e235740c38197033624a445a8d730ae235ac5e384010d5f1b0482f835a882702fc102801f03ae3c740c38c9c8303060405f8203023600e46b2821184361abc6af4181817e104a036cc9d017e087410f8d5f1ace35947bd82b11ab201b478a8d5c81ff327405f8f1d009a0842036cc9d01b2060406380c3175a) (ReplayFast.packedGroup 6 0x2d476580f3000e3a8c06687090d763e4c06d8110819b17ac06640b583b236c46fa806f00b63b1405a80db82ce395c0048109054902d611e80d51bea010c71380fb0133026434e861902221ae406640a580b6014405a80a480df37d47138e6f00b63d8c154806f1b621fc476580d18e1a036c699406f8252010c0b480d080b737d40b08f6300de0aa473780e91c4e04a402d8db10086034202dc70d00b503a602d806f0e1a051c0bb405b855201bc7378f6302c237d4699803d026a034402d8e2681a303ec08886b11f761c24068406f833a01ba05acc7301d203947658d331ec60a9431686210296084c751406f9a6601bc7b1805b8a3e016a037cdf51a6600f41548f6302c2389c06680fb00de044472b86b11f763dec05a8ea280df37d401e816101f60444037869702e236c40b18378833b1ae415440db842603467bd8ea280b70a9414d8f631bea0f5c7b1898900ca37d472b80fd010600f402d82a505360aa40ed816102221ac40ce80cf01a2036c6d88ecb00a2093c0038a3f006e3a8c762830f076d06766fa803d02c2395c07e811100de1a5c039816386e63b6a0a3c72d03390456154835f03e604547bb8d32822b011c15282a903e63d8c4c489e9061e0a6c1af83c703da045422b81f51bea00f476d83671db22e8c1a48edf077e00e438a8e57023237d407e81630dc6044477186b10bea051a1e3cdf503020f1c69943d7826a046208ac35f1bea3ddc6998115078f04d40668119824e0664737411586be3ddc699803d078e046408a816101f603f471387151cad0f1e11b835f1eee34cc01e86190d3a0f5c73783c71b62034404c816102ce002472b43c786be3ddc1e38d3287af186434e823706be3ddc69980d31b620f1e127821f1d9503de07b843a833f067c2068f71006642da1e2c6210c56160a1dac40f0d3d0e4e0448256821b0494086431386260ba41768902871f043410742d19246138c26d892685770aec47285cb11d50aee2e885c911c5055e0ab82ba8337066c372418d80620b4200ac18d002909fe33d827e87170fd43564383809a050a198c4f506610df604490c086f303445d7436d8c8e0ffa1b4c49f0ec906760ce8f8686c3186c31185870bf50d762eb841686b717544dd42d1803a0b42024c48700910d5e32e8614865713c43e343158a1e2b2a188c61f0841078e25987770a72078c25c42e5835a0df215ec6430942195215bc3d90de50ad62a690350b010ace2208add0975047631a811c8507191c222847a84ff13cc46e426f8b3224c2123c24716da17cc5b742478bd217bc5b541538a16054a04bc2e1012e1394375824684db155411a412f9cbe38640978d0a84cb0b1c376422f852e279210cc4990ea9084619c8bd8825b1034096415782ae05740cf8290841b34fc1e28d3c84030a4c71541e78bd215220f1c3c1078e1a920a3c3fd028d05f6028817c83bf074436e852c839f088c03641cb852e2bfc3e841ab8cd623242b682a6831f27a45c9862e83172bdc2ed89a88007000c1eb818b0b4e166c5af418b87ae2d9c2ac83d70b21061e21484030d1506060268f76827309fc68b821d1d0104de507856a826715344ca4131855e080c5ed8ac90f4504b618c907e82430b7c16b891a823b138c087872481ff122c46a40df885e3c6a066ce271bea04ac69940b7978202dc6e1813719a102de099812d197502ce30f862d057902c641c84bc81571114232406d8b92152a02bc1f3054d01065f284e309be2c8a01fc90f0bce2c8a01cc5e107d5003617282eb05da22c2005c66902fd001e7bd83a9050d000e15b853706ba2b92000c001000609bc6b040038016357400080b7007202ec02b8c9d00da09940558d651ade000c003400b807203cc07f8d648003000402b8c9d09921f3c01c400180ae3274209800b1aca0004003c057193a3dec6af803f007201046ac80f31aba04bc07b8d6f0322033c02d886f1ac61ec434a80068017000402b8c9d0432084c0058d5f03ae3582005c057193a084c1028d60800300e405e8057193a00340668d61016602140438d631ada077c0008d69013a357c1c7800d010a358c0ef80871ada00e405e809d1abe015c64e80b106550006059800b00020aac0208d59032200e40678057193a03fc6b280f701e635bc6ae8379025e079c03940b3855601046ac81910072033c02b8c9d00b617e47f386d31f9e02cc05884c8816701046ac81910072015c64e800d00da35bc34780f71aba35941da82fd1ab61ee425440b18072015c64e80f301bd0106020811d1ac101066b580411f5600e409080f71ade015c64e836d07ea15145e4835b1aea35b42b88418808300e40908057193a2eb40668d610166191c0208d7108e2078c0c340418072015c64e8121019a358405986470d2203cc6ae80f71ade033c05e80bb001a2eb41c18139016201046af8d691ef6075c15a87a2824335943f2811d801a01b41418126807300e407fc0570f7d00e601c8d6481c721bc7bd825c81bf000c6ae4061845a082a01cc0390ae2018201cc057193a00e403384128073001402b8c9d001a01b45d68217043a35846af8d6718f63dec0eb82b305620fc415780390f4635a46b5872101be3c5c6ae406180ae327410b821d00c23582066c22f00af03fc2b8805701c603346b240e38422015e07f85711ad6015c6ba800500c6)) (q (ReplayFast.packedGroup 6 0x262068c0bd00ce018c14780d10262051c43c807f02ce16a44484167817a0a3c04c8047108a2e54063806700c61dc425681c10e6e1ef40b0c84b02d20c2a04cc1230132031c05e806700c609c40e481b11095051e0338063017a0a3c0fa803a826303440338063017a0a3c01d81f501320a040338063017a0a3c0918b95018e01944d98131109616bc0e481c10ee221f2068c09f008e199c33585df0bc2051c41f887901a216bc43e4147813204c4140814681a3034430f865108ce1cca0a3c5930b52220c55588908263018c05e828f00ce048c02380c700ca26cc42581c90b4a164c2d4884511062c5c44840d18052006458a865509560342091c09f0f1e048c09882cd02870a5c03380650c960b0a098c28d09f621c2091c6a1022b1e942d787a682230fd41aa41098c5a11aa06dc06517022ef204dc06700ca026c71040d58146178412f40d1869e21d2067cbbd018b03143d040cd972a018c014801907320e5c21785310aca0d3a04fca7f013e298a062c5950f4902ce033806506221d9a04fc0630166026404f80650162128c13881b119da019c10b812e8167031c05e81c9013e018c251890703360e6204fca7f013d0296023809905d2200204fc099008e0bac3eb400f81ba003a04dc57b1c69026638380651062027c138809b094e20cc05284fb09fa208c22684850c8e0262052c831013e026c2438707094e029204dc065120e2e04420809b0fb5027e41887070946027a052c8330c723d5c3ab8ef7107a20b204fc0651702026c350883281372ef404cc5951051021e31586210c4e18b40a5858681030ce45f3406f8aa2075c2b4405f80be16a41b185b315b1017e02f8bd115c9017e2d28362802700b40c0400f8026003c1f4405d9cea0f2c6ca405b8d5e403a016c1d7040e00b41d48f7a805b3dec06281d7013217ac016806f082a0a8435c804d03d2018c32482c71e3a1c3405d83910166017407984a30a9a09b40a1810900b6027c02f895f12ae107c49d405f95e2017c040892c810b09dc14089be81032a8c51b8a9715722b0416d835c80bf0b7c1748a4f14ba29dc1ae8a8080bb03140eb80990bd60a84026806308960444317826d021100b6016804d0246050c02dc5e10bd61c3402d402d809a048c0a18115018a075c150802d0236018c09885eb1ef63c7438680bb01a2017406980f280bb018c02681d7013200b406286b9054201bc2f58f7b0e1a3c7405d80bf0286034406d80cf0182192415582370c6215c41af80d5019a15f4136810907c2027c08887031f4613ec258814700ba021404080871b490176052816700ba0bf4094805f1b4101760c8805d1b1a058404d41678322029402e872f02c2026c7348e6b074e399a0b0c1910a1e1cc41ce868505f609cc1358ec0828f029402e8001010206440b081470a1e0bec17e87310739058602e81910136051e6f98def1bda09cc0c340cd8106033206dc0f901b504c604c806f082a121c1c84123809a3dec78e8119a0560f3a08ac115094601bc20a80990721045603780c503ae026415086b9005a01340318a591ef619242f58f1d0e1a02ec06080cf021205fc08880b303ae105452c811b02320b441558813039613041c8814301f2121c12d80d50ece171c05281148233189431480f2822b13ec3cf8353123e064413985e9105e1a12088c44b08d5042604c866b0f6a1dd41c140fd85da28d2037c04d1e3a03c406780bb1ef61924155870d0bd603140eb809905421ae42b8802d06be018c05980f30a9a15f4107814301fa03e40c281230d82417c0378dfd06b237fa037c237009a3c740788f7b05561c342f5811b0e5e01bc6d440fd80ba39cc6c88e791cee39b404082670322061a079c99b176d03360668f6e81071974317845508a600da016c0831ef600b4071c2c70dc100b6386804d1e3a17ac7bd80c112521924059802d01ab075c06a823505e21b240a185e104b5035618f8afe805b03547bd802d055e013478e892901e202ec386809903ae018c1f38045016a2ba401b810b1026038c58780e98b522c0a071c5af0b4a2c1206dcae9006d0356026902d00c6013478e80bb12523dec01682af01a619242c040d38c520e3a068c66300b50336019810b031d02d61498201016a35f2062cf631ef500b6026902d005902d61e58e38805b24a401682a4813300140268f1d1252020c7bd806301820e3404c40b38c4640b42c040a587ea0fe41f98eee813319243c28b81026202ca041cf7b0fba3d8a037c2ab046e0f3c03786070e2e1cbc71e406f87523d4c17e8069956e16a4561405f8322031202dca5904b5005e226847e802b1cac27184e1127500260348000800f37d402d80070e2a395c07e80831ec60aa415289890536002476587f1147e3dec6d88ec51d46074402f801520da049a00ac0430536019411b81f313d20c3c00b869d01a60462004c2a91bea016c00387151cae00240528db102ce00540ec8ec480130a9414d82a91ec6016c00387151cae37d40f98115024e02fc0cc8f1d1cde149c6994007800e00247658f6301a20aa2004c00700b61fc41544007855237d46d8804300de389c07d805b000e08dc152829b0012395c0b380b51d96035404c40b580de016c00382a50536002472b8f63046e389c128824901c6033476281df1d45001e6fa8db1008601bc71380fb00b6) (ReplayFast.packedGroup 6 0x15ba0ccc0730a9e03120c8c2750189063e2708742830f136c26e8aec830b3d3c5c2417789c22c6a0a9c44d02a503fe2ce80fe82cf18bc332846682b31974223862e82af06c437e402d805a0e520a7c4d509b6297a0a3c5a9028d025e2ed8096828f16bc0a383a9156d051e1748a74828713dc585413589ba136c575401b8ba6006a098c22b167d04be4a084e312a104a622780da8247124c46640178a06005a08ac67d1e0903ee33d904280cb019407d8ad88223275c13182ed1449042622280da8207241426f89ec81f701942e48ad68197030406581c0805300a45c883c1079632ba041c51f0a2d003e007808281a7003c06940f3801e03ca06ec00f041d036e0078b1281b3003c0d540d7801e1e8a04ec00f01390046007801081a3003c5bd40cf801e1d4a066c00f050903260078ba2818f003c5cb40c5801e08ba05ec00f13d102de00788c88167003c5c340a7801e0a72052c00f0e71027e00784cc8137003c39e4099801e053a039c00f1e1100de007803680cf003c225405985be069c17f403d95ca2b1c01e805915a501962e585d115c5018e16c874280b7197c309874280b3107c77540498bc2028c12e40479f5a096a01ecacd06522b6a014c20d1955003e04c800f0596003c04a8047001e0a3427d82710052019432180d6805302640078679052900662ee8100801f059c0528143001e134404f827100320eec24c82190ebe16d428c8f65007a13b4014403d83460324063850d16e9006604f827100ca13ec27e80190f3611340244019813e09c400782190ebe16d43ac8723093213ec2688065120e127c01e84eb089a13b424286470b3a006405e80a710b6213c3db81a9021e147442e8000807b13ec5dc8114804f04241534025854e18b4518400f801e027c24f80c9017a018c1cb8399066e10e2007c00f013e09c406380bd004a2ee40e180b3004e00f402c805b00ce033c3d3406780ce019403181a9025233340ff8bbd0f6d016e3d581a90f0d01665dc8059177a1faa02cc06700c633a403282ad199500f6013800f004a019448380b3090e027c138835f007a016406e805b0a2204d428987a70f061e5c3c38073034a24ac34887591f563eec3918ba1018a38da02dc00f004a02cc0138059017a027c06381c300ce085c732806700ca3834730819301f604ac8078f370b45016605e809f018e070c0338059042e39941af806700ca3834730819301f604ac200805b0b3a1e9a02cc03d120e121c5dc8065013e09c41af806701b204d43d387830f0e01cc26f81a50c7a1a4449a8fab1f762e8402c80db1c3a0e2420086d91c3501665de8858804f009401382a5054e02645ca80bd00ce018c03f8a070de5009e0328bb0804b02641d4809f0192031c286844d001e00940ab802700b2003c04f80bd018e070c04c8b950de620dc1dd4059818e003c04f8271017a019c03181c300520eec0d4884a80531eac17687ae804f026406380bd0cce009c14581c30619009e06480290bc20bc2007c00f0346027c13880a5004e1e5c02c84fb09fa1e6c226809a80b318e421e40278132019c0328027100a0bb415c87de804f027c13880a50932026400781a3172a019400c802709b6016431c8219087a1d7c27d84fd0b6a147405b87e3089a121431082a5054e0c143368bc30bc2040a05bc4fb0167026416280b280b3027c13880a5001e068c31e843d013e09c405284fb00ca13f41768807089a12143238058814b026440e80a5058a0bb43fc40a5972a019c03280a501a21fe2007c143019a003c0ac806500ce018c09782ad016d036e03380651c46144470f400f813e09c40a183bb001e036c03282190eb2415408887df02461f8c22684850c8e1faa091c4db09fa0aca088cbb902222dd408ac4fd00ce16745dd88648223019422684850c8e0bb402cc59d101d003e04f82710286003c24383bb09f6016406dc7f9014b0bb440e40598c7208641a980590ebe1f7c3e685b509b610f449a80a50b8e130c3a182d90f81029604c8b9500ca018c37987f50c1226ca02cc92b0ebe16d43ac87230c7a0d7c02c82ed06a60bcc17a88050f02136c21e8935080a06bc5eb881720be41cc05280c58716044418b845a814b026417c806700ca018c5a182f719a9026e0328049890a191c062400f813e241c42086470c6e13ec138835f00ce018c05287a70f2e1e1c3d0885909b601241a982f30bee0bd404d8ead1a2a003c49a40a5813e09c40918499091a218204fc099013e0b14052409f813e0332068c311174e2e62066c7f50b5e1fe204fc1150946034427d80990cf601940668131013e2e0428180db112221a4430863f0882051c195899d10aa19d43bc905509720e84446414780ce17942f7858b110d036e249885f0b2a036c42d413181a214a40318398819b034403180cd024701940318b9e81a3128c48340a58946029205bc21719a1029605280b70f4a165406d87a0816f019403180b6819b14a41cc40a580ca018c05b87a6813f13bc113858916c1026602380bd00ce018c00c802701a20a1c01d809903f604c4052809f028e089406640a580c602f4068828700ce01fc0918065109626cc094821510d5027e052809f01a2019c03180bd050e00ec013801903f602645ca80c7200614bc12583950aca19b20b3c047028f211c2d788448263034405e82870d42)))) (q (q (q (ReplayFast.packedGroup 6 0x3a406d82d90b5e3d02074c24b00d103961cb86c30721036e2d781da80d301a42d7823c80d316bc2d482ed14e9016e0f881c2805b16bc02d8069028600b2012c025146207e40b940a98a06083a016c069002e0014326802d04be2d8411e826b0c7a124c072825109b6132c05487430b8e17642d480a30de210fc2208b3f0cba1df4043805701b50396034826b0926016c25180a9085e06bc38c80e501da1c9a054c23d0c7a0f840c780e8805b016c07586c9015200b407f813117be1d0c00b86310c2218f450f896d13a6066c49e40a9802e03ac326808715ce01a40df805b01d602a4323811881d726f4115824f092618f409880eb03a21d0a075c22b049e18f4249805b002e001432681310e8613840eb833917ce08442ee86230a9e040409140a989e602a43a087750c360ad412440a9837e096c5ef86c90aca1c9c05480eb08610926252838904fd075e2ce8b0880d301a40eb836900b50806033849f067611a20ebc0690262016c31c81d7112e251412484930d9208043a141d78c7201a409881d704c61c6c4de426380d2092e00b819883af01a400b824f033306440c3c20503ae070a098c05b0262061c0cc81f5042104c63648bdf0fdd01a6135824b00d204c402d84ef161504c611e863d00b6094426f84990e861b6c1f0411b893e0a0a034c06904c6092c12f826b092608f431e810f0c9a2d84098892b0e7619ec3ac875f04a21c8c36281a91eca117409d84fb087e046c37f4131821e24ac34387590e46117c3a185c707c2156c09840698c721934034824b04be099c249826b8b522392133c4e30e863d5c15d875f021e069c362813d043e1bf2131c24b09c6097e2d48b2684b707e409942518b522d3a124c5af0491093e2ce88e8849716a44ac4227844e136c2718952844f2c7426f89428403080411342498b3a256a115c017045508f600b85a9142908be117894509be2c82117c4db09c62552115c59d1435089e57784e51289089624f8762843318b4310814b078906ae0f881aa82ef2ac426d8a9c826b04d40bb8af884270cf419680bc841f054c2268b630fcd080e3168b6483ff02f415241cd83fe27e426f890883870a6415341918c8e1eb2097c941025e2c6a02dc05b0321066e2f28a3c80b7193402d8bdf00bd05ce0f8806680b705cc02d864d00be13dc2a68017000a11143ae8a310f1202dc04381cd011505ce02d85b30c9a017c0b181730b5e2b14272893282e716cc02d81c302e618f4106819b0e85070e2d7899105c224ca0cdc0170c9a017c2a68487088a3d1c5d280870116198c0e68b8282e716cc10141638a9a066a011c0230ff9018e5c581631a65016e0ef8bdf00b616cc4cc405b83be15342d9806300b605cc249888882e7070c106801702e616bc4f88991158a138439f41738c9a005c00281c902470b34063405b8b66018c0ef8017126e2e0c2ee85af06460834091805a80c716bc00b85b313e2077c31e854d0246083c33d8991041a3d5c3ac872302e62b14270806282e717745f3822b064605cc567420f932208343738ad109b6018e0318a4080b7016c27089f5152a0b8c526405b80b6083c16b82dd12f5083e4c582d9146908361068ae30b9e2642101c017040508362e485d5131d080e2d789f08403138c270893883ff138c3a541df8c9a017a0ecc5df03ea15ba0e5c3150f2a13544d341c986662f9a0ccc59d03310146028817e833306640e541878b3a061c5b485cd1611066e1a08be6833317242ea89b4830f17242e98b06828f061c57d84e1163903fe07f8b2109ba2bba07fc4db12f100b646f8b210932235a00bc0ff09d2051c00b85df0bba171c0168005033208b42d7859d165a23a44db8b09157618e424982dd031d066633185610189005e016819101fe051c318864b094616bc2ce8b2d11d218e42498f570eb24114391819b03ea07c40fc89b7035604941d48b69002e2aec2e78199168a0b7426b8b088337128c2b4856f0c520c8c39481730a062d12016c1470c9a00b4331854d000a03140e4402d828e03fc0168147170600142a68bdf033603140e6c1d9039a16bc2d98ae31482088c4c84199867210bc1c8402d805a0f3c21685fe823324dc08c838902af2e0c3358667056a150208ccb830cd6199c15a853e81ff051c08c819106d204640a380ff03be07d42d7859d16aa26dc0ab82c50eaa23a455d8b8f0ec1055e0ef81470232055c009819883bf046411685af0b3a2aec1748a7a83b716744db4157823206440a3815706d203fa0abc119028e076c0ef81f50b5e16745aa89b70c7207fc16288e9157609dc16e815683ff051c0ccc19103f207c414b80050c960afc09281990cc606aa0efc14703b608b40ef81e1852e1daa0efc2890075076e08c89290dda04640f082a683a316bc2ce8b2d09b62d520e5cb690b9e26da0c8c5b30c9a0eb42ce8ade8233051c08c8191005b153432480050f5a080c016809f056a1a4a016c02d0ad506460a3854d0c9a0a5c1ab81910116198c2b38bb306820bbc02241918a9a0014257848f039206040c841c9845a2dfa0e1c5af151904660a381c90c9a070c36481190871072620583ce8387153421985dd17ce0f641a08f75095e123c13a83a9029906be25183988127024c1b9836b0f1a330a0d5c005013e033c2b341a580261eb20cec64b088a059a0cdc181174a) (ReplayFast.packedGroup 6 0x10e3c98256807708440014019855207cc0ff400380063ef41d480030032025401d804303ea017a021c003008600ec7bd8b468087000c00c867b023d00ee00182a30c4218b40a583de804b199432e8663008a2f6c127401980060e941d48025003200ec211800300be07d42578b7706e22d1c0ea80f680770094001818d05450096012800306a203a2012c3a900060e940018019004a2dda00cc0190006191c0c482a48033000c1a882a9054a0a6c00c805e804b10cc031401980e62ecc335844880070b1400180190cc61974012803b037e010c07d80450452016c2528231077211d42838505075e067c1fa81b906fa057c34481ba80b7199430d86250a423e3c242851f02f5010e32e861b0c4a0294022403b804a006400182cb007612bc3b4805e80773d742478274804b0064162865d0c4a186c049804480330b2c01d80250032017a012c03b000613e40a082cb058a03641ba8305004a0d041998345095e123c05e81b302f20a9c1ee851f03e22e7c021837104b900962ee84f9004a12bc0bc851f015900ee001803b06020c0c06c805b016e3d1405484f314c21bec25285070a062e6a054c00300760c0c06c805b016e0b2c25780a8816f02dc2b286f681530b2c0a0800301b2016c21982c51eba246408b82a103f206f202dc0030076036418082c501b61bec02d84a509e62cec2838ba902f2094c02880a8815b2e042b3403b80060b1406c80ad0252213459d8919040a159401d4129815a03640a082cb02520a840fc81f10ac603845bb802d0b62167c5b641298596000c06c80b7095e0582056c00301f6016a054c2a70c4202a4459405b800603640128141059612bc2198215054207e40f88043015a2dda001c2cb058a000c180830300b6189430d865d0cca011404980a500be04a409683cd0682150425741298c4609aa089c36503f9029659b80330289024e382803305dd016e001830102820b2c162809303b2044c09480d91e9a02942ee8019068a016c247829b0de612bc02183e306e205a40b2826f126504a61ea83d282270f6c15b409381b2036c04940f983ea18ac5ee409381f2076406c80030602050416583e502ae0a840fc81f10aca010c37984631e8a12bc08984e702ba2ddc04985b30251055e07c80d900060c040a082cb058a1bec01382a7038612bc310820502ae08ae2fd802d0455076606c81d90006036410a81f102820a840fc804305961bec1364215826e036207cc1410596036407c8161054207e40f881bd80860a0a0b4c51f05ce11f20b0c2c5022f04c415340f9822e036400180f90cd628cc0fa86fa822f045c056814101b204dc15081f103f2010c1658b76822f036409b81f50df6000a07cc23d0865000e16282850006074c7bd8215037501fe02a82508007000c14282a102820b2c16280d903f207c43b48019008612bc2478423007a2ddc1b98bca807b34ac10a8d148007000c27480d9007a198c311876d008900f614280d903e207e4001803d037a0a840a082cb008601fc141852f0e82159413640ad84ce0e1c1bd83811a7d01fe29a825f0aca2ddc5b8855f06dd00f614280d903ea0b2c15082c51ef607e40568117028207c40218b77005a04a40b0807e80070b2c00184af007a092c5bb403d8596000c257848f04ea0a141508141007a07e40f880438a9a038201ec2cb000612bc24784330079000e14282cb00860c1479d86a301f2000c5bb80230aca2f6c145866c800703e4165800281f30a14162804305420b2c79d8f7b06da2e4c045805e8087111414282a102820b2c06c81f903ea02b408b808b02d2158c19a862f00e603e45bb830d0cd21d7423b80428517118c1b84169888a11ac334830c8253167c4ae41178cc20c3201ec3490079038634d8129006d010e16282850846115c16582f9051611cc219804300fe0c2c425807102d2225c2d78898808701fc185884b02d2010c08b86b10c323eec36b868119ba038466c428b8ede0dc423e84351e190a1e1e4846f1bf50a1616281c3040a00ea141c37116ed0366165805e804f0364013403d84ce00f213fc00b0619077e46685af119d00f60ef84330079099e133837706fe354a139cae5158e107c569427189ee13e41a4426d80462dda135c6630acd099e77583851a81098e1658be90611097e29886a684bb232c2ce88ce84a32c441a6424f87de41e2125c43306e1027604e831903e20d32124c055055108f633d8301086e102429f4141858a0502115c247027108460c082a8841f088c4d2420389c613544a741db88362c3a003c433000d037640a80dd01a101263c9804883af259c26d896a81130234044825c80f701ec53c84d51669009e2248027068e02ca0e8c4e1132d072626e8a42836f07d450c87e905460cbc19f80bc835f0ccc05e40a5829e01cc05240e981d20a920cdc1a91305022e2a6808a831f06045bf418d8c42062625782028263188410140e181c204c2052c14f014902de05b80258f6600920b9c0330319053e2a781c8826306240db40c7818e0aa205bc7b3016d048e3238445093e2cda033c06708b1040650884db13f903a6316833101d103ae4fd84db141903a61a180bc80d3072c034877f0446053a034c069044629442698a5280f729e458d406990422c7a033c33d00ce01ea016c069005a036e2ef81f50ad218ac3b5402d805a)) (q (ReplayFast.packedGroup 6 0x107c0d488ee80a3004c0c880350091013e013804d1e3a02ec1978072809300b403c40418b32257a01fceb50aee3bca01cc599161d009e013804d006600ac0ff40278026064401a8039024a009a01cc013032200d401c82c5004f00b403c8599004d00e602680330056004c166864b014e0b0a01ac4a70172190c3308035003a11441d581070c5e0a9c2b180e4806b1a8432184a70172199c01a8039170208c402785668073129c10780b90cce00d401c804d1e3a02fc1638126807315bc2b4833f009e02ec0674035894e1a8432180b90cce198401a8397067e0ce41cc8409087202ec118809f019e11e40ee8568806b129c1cb832f0172199c10786d508fa15a4163898900e500660168246802300b40314009801200d40894009801200641748009006a03ca004c035002208dc1448009002200d40de8277046e01a40168099007d0026004808f025a13444e4802d0142169407f80c90b320122004c009008213444e4808f00721664028807b0192169402d407b802e0762020c01104ee010404782370cba00d41448223013219f41ba80a300f6076a051c5a5020102661638f911d71002626889c9011e00d4004802d0b4a07440bb82c7018d023e01a80b705d2047a01ac02d006901ee2d480d4806b210c57881db0006166401a86c90b4a03e202dcb4d09b62c92028cb5309b62caa024ca5709b629aa01ccb2f09b62d6200cc9c709b6272a008c0eb022a004400b803e802313444e48041022a006432e809900f6028c2f080db011e0044314862b0c3a01240ee823509fe016c37a803902aa014406e871c802302641d884d10082006403d80991392004406d80eb02a6033427f8a590b162d8208ac0eb022a16a410b82ed0141045603d80db01d6040601680f881ff050452a407b80f603ae00c83a50596006204cc019031a13443b9865d013219e45308117026902660168af080330064075809881f32ca426d8b5081d701040168af10bc200fc32e81148143297426d8a708133006403dc02d134a136c4d64019803226047a981d705c6026200cc07b09a2010405089c901b60064075857502ed03ae07585a500120b8c09640eb8082028426889c90032036c08085a501d503ce4ed84db13bd0066051877d0cba19141328297058e07b406b80190766150a05bca91037e2a4a050c0ff022e04d42ef80a10eea16640a340a1822e04d40f7865d09a201044e480f301f2027c050831d016d03e60b9804081e7045c07c813481430d2c05081f701e5047e094811f148d04a626d81c8822f169407f411385da0bac09440d5964e136c5a7407b8396045c06d85a500f5004600880d51f5a13fa04cc97309b625da020c041025e1694117404181321cc42ee84d102260104299865d0fa5044e2d7822e81330b4404c82eb0399026604c80170081026611780990b4a04ba04cc4d10a661cc41f6809901931774322865d0eea15340f28af2813308bc2cc8226807313e401c8099052101e653e803505d22af201ac035143a0bb453e4035848e08b4162803516d629f403c89b9044617ec763407983ea2d8201acfad045900060008144804b033c5f3402180f200840128033006a01140648113045101e60108025006a08e4311861b040a0d8413c858307a100960258079018203c401240c7829e031a11cca4105d2000c54641fd83fa2adc13d89848467000c166407d830201f2118c48108fa113479e421793fe136c50942158c6a0f0a108c8a5044622f2107c6430cb50826104889b050209dc451420984f609dc46140ed91fe0a04479407d8e1a01f410482a7017e03b42768b7884131c34522807c8407261445089aa83fb09dc7b040f38bbe2efa01bc0a7006e03cc280810c83e713f47ac8abe821b0a7c08640ab893a02aa0f2c333068a029a0edcb5d09b62cca0eccb3109b62d6a004cab309b62a82000c001001209046f541d19546136c55a418d831a07444cf406380c62d740ed8ae48153079405441bd921a06f2086c451021906fe2708a9a811b02341c941bd9532134c54d4011a04e0044812803883770a5c0434131852e04c20dcc629146106ce19d8936835f085c74e4189863605f20bdc31b031102160428ac3010a05ea0bec1dd0df1039e0be80e6833f2d5c2cc8b5c831b137426d8992815b3e2c24186350c1e2cc405685c2831311b4153417b84f626320b4ca830b4a29da069c62b01a50596104842317c105760ae892d05b628da0b0c5c10b9618ea0afc6330d51057616f82d71241055e20f82e4825726cc6ec8ceb0256383a0a2c0091bc503ee0d880fa8283136c534412d94de136c52d4129945a136c514411f89c2294a08bca9f1672135459040fb834e23f207bc23f096902d617482eb13a500a61438029025602d2077c8ed0bd223ba074c0e905da0bac51340e9938a0ba44ec40d9868a06ba05ec2d905ba28da05bc44f0eb502b6598820f14b9023e32e87f6801f008401a808f001e41e2054cbe304b102961018b1909b2251a049cb7d05d20bac4e34063883a09ca02dc669060e05ea013ca8305da288a001c00300b6009c33d807d01da03bc186405b800600ee3138181054d009e01d800303023ddc00f807d009603bc153862d0c42010c11980bf01da09fc388802101e203045d28141059603640138bd9091e12bc178823902ca23dc47a832511f1) (ReplayFast.packedGroup 6 0xae19380248027022c421808b00ce026400983a30cd22c2a009c04f005602dc051808b00ce026458b801300c2002403a82eb15a901d64b489dd140209dc3c581ad10ad01860598a028057022c04d807701460184033801f012e022c04d807700ce2c5c04683bf046e013c05b809d001217440158023154a01d445f40b78116026c03b80a3124a0bac485409b8116210c04cc0970132025c04d80970b1a028c1758a048147022c16386e100cd025e04580670026038c051408d8116019c009809712962bd404680a39406028c059c07705d62a9a046c843154e2cfc14080a30ae22b84046848702ad028e59f85991679025e04b85a50137164c5a240998b262aa204bc08b012e1694045806705d6038c504409780ee2b5203ac633096e16dc1de866f03521234087816b0dd2047409e813b02de064c221851b0d3a1a647e7807505820bb40a8408b805a004c035cafd1681019e01280130b5616c459f401380260094035806717be167c5a2406b80be004e03381f50025019e016806500ce26a44a78b4b06d209ec58c86350b3201e43648af7012e07a40094067806a01960018005004a16c4030ca0905d62ab202fc5b10049013e030804f00be00b45a04061805a2bf402fc05f129a013c02f85a51295017e421804f05be017656a8aa6809f0484027802d03ea017416d892504c6253a02eca2b04c6299a027c04f11f60b6c4ba404f85b20b8448d403d86d20012019c5970b5a01e2012c0250d4200140018033022100ae52485bf005500ce1758239007a026c11c896504fa27b40278099122a1c04012803305ba0094241863500c627aa027c20d007a2f7c032403d80060184544806105d627ba019c009073e040a012c02d000a27cc00182eb151d008e0118a850b622a82011c02d154600d454e85a51541005e033803c800b01ac0c08003002e08e42d2805d03ea0a2405181d303e207e400282971ec60b1c0598b76802f00940198017004602dc7b1402380461acc1e740339ec60b1c001818e804b00cc00b8649004a3d8c15887ac804b017c1638025009d015658082a6806701ac3258033052e24a416140339ec60b1c02f82970ac61604019815902c60ed4022808a8067158c2c08beb0ac616040f882970066035c02a8044806700cc05d8045081e2e4a05dc563018900de0168036816f0b1c02f40178b3e005a059c0e10a9a07ea058c2ed14ed027604e81a9034e2a9204ec8bf035a236a046cb3d162e2cd2033c21f035d00de04e803705d22312028c6350d9900de02888ef015223bc01b88d1016222942ed800300ce06cc46c88ed01de0232033c00301622294477827b006e23442ed87a903d207c405988d90c6a138403388ec8167096c10040b197be01e42cc88ee806f23bc001803711ce1b24054c59900f102362708635013a2294108827b05b2022612282150b8a1a343064067914a027410882d90485014647380378b4a23ba018c5c9090500ae3198670804f0ba40264017802e3d4c03c401f844a0cf424f801d088a050c00f802b0176030c78e812706a200dc05d80c3038200ac09382cd016200b43d4401f893e01440f6876f004e1114033801f02363cf438c401f80a20894196833b003e1114109803102f90146112833d065a007405980bb011a0d4414740378c861202018c64316c1009e24f8225067600743b784e900c62d8401381a10235007e24f861b088a189c00f401d888a192c14b8037093e007400fc62302cd007600e829703c200dc112864b088a077424f81890f0a049400280d6803b00dc24f86db03c20a5c3258445161600c4112819d1eb619ac332833d003a0224084801e806f0784028805e803f155c0be801f015100c61968224803b007401b8031021a192c2288501053e1af41534037824a04343258451090a0ea401b84a30062127c0c184a70a021784173814c806f04942288785021a14040c28031802600cc00e802b0062158c01b40a782c2036c429402180422e4a051c23904f625fa050c1f50545027e13d809f112a226c0d6889e813f03ec0cd88f2811f023c0b880ca813b027445b85a51175027645d809d0b6200d404c409d917616bc45e40999156077c11c8099113a09ec3c885990b4a0b24465805d0512153416386ed18c2031204cc23901321664465409b97be169402e409981322f7c02e40998b4a08e2020c6770081023e0cb809a80f706945c1406985ba17543a3405580aa0272031cf5f0cd20af202ec05d05d228ea030c599047101760018a8680b70cbc3ba404d809a016c4218a2c80b7071c02d801714e1016e0718a6f0b6228e2028c4a11361013e1638645052e2e940a482490da101360168a70808319e407b403f85d22b0a01cc97d05d22632013c6470246127c1d540258942083a00cc019005a2c8a00ccb2100322a6c03b8599163900661748a528027004c49b80050c8e04cc2a68191065e2e0c33180190c5a0a9a00cc0d10295004e00980350031004e00980250bf6009a012c02500260a240ea860100c204e2013c027043e086c68240279a5a08747444025806a004c0f78bdd0a9a081c1154013802600941c68131054d009609b8013809a3c7402780f107220144013804d1e3a02ec067804f0ace19ac0128013032203042fe80f10d721c3401a84a302fe00b4123803f048e00e40cf804100ba))) (q (q (ReplayFast.packedGroup 6 0x18d413b82ff00d21c0200ec6690cc2199c0258b830a9a020402d8073011a039a00bc0270096013c0268661002e03d4205801f0b09005e013804b009e168401d804d0cce005c020801c802f00ec03d8031002e01c47bd820500de340c04281eb00c1007669580df1da9005600a801c811b042c7a84041808202dc016401d803a34fc06e8ee4805700b40158064800b00144a44075800a01d203bc00500ed022e00280fc8023128400840418082004201ac0350021021600281fc81070014460407d800a080a03dc005041101e600280f680db0014074406b800a020a033c00506250196002865680c7001428a400d800a0032030c005097d016600287d480ab00140ca4053800a1b3a028c0b90021013e32a8010809b19dc008404b8c820042024c0050ffd008e002802280870014558403f800a071201ec00513cd00ee00282888073194c0084037894e0042019c6a1002100c605f804f003100b60028092804f3d4c00840258f16274200fc0110416052c31486b6803b03040658d46802b037c06880251a75000e008884300050016421801080073d8c00880030dc20002001c00d002a000c03881b705122d1c0b280870549000e00a80050fd206dc0508a1901b2000a002c289097e00146914003800603dc2198d33016603a200ac65700c21b84008400584f609dc0574003812a0042000c01100960014001818100fa00ec0da80070c860a9c3168043178a00340498313097e043c0004013802219640e28209013e09ec14080ed000e008c0878dde8023001c00983a90021004e0098049002a066401640138b32004a00ac5a50027004405682ed07520272008c03f0026004406180790b4a017c364802c8027004417582e9016202a400e8004802303340338011002a18d4009801f01aa026401887010502016200fc0c90027019c0538011002a035402885b705d2026c009822104460b4c01c803302da02442d289c10059004e10a84cf0bd218d40f3806d005a01245ef80bb010a01aa008c011002600e2008c011007d004e01b8023003e030c2708635007e009c05380bd0192014410a84830b76133c3bc80670bd2088c77e87510b8a202c30b839b09f6004c16a4037803e0ba401b80a309c202c201bc0cf00ce0b7401f801f0bd20ba411b803d0bc6199c3318027014e028c0588005052e18d4028803706b616fc2cc8735082a0934024804d0346192440981190bda09a4073403d85ba00fc13e8237003e033c01380a7000a0ba41448037014602c42d28051005a16642df8049049a28cc3248775012e01ec02981051365007e01f80cf00f20014364808a803b035c2cc86c90091004606d808a800f018c003802d003e0182003c063003e0074119801f00c613a43b48011000d007e24f875d0cca11143b18369003e018c00e8b610c8e048c58086be803b00f4325801d088a0a5c0028b0b044a199402a402789f2023405584f909e613dc062802701c20ba401180c300ca031a070c027018a13cc05584f709f202c402680a300cb18d40708064804f13cc05584fd004e031a062c4f301c613e405580c50162039405640c589e6038c27c80ab05ae030c06280e584c2019a071c0c705ae0132070c48d006d00fe01f80ac802704fc009402586d6009206fc385004903761b9802480e301c401240d186ee0092065c365004903061bf8024817f124401240b789120092009c2cf002502ae2768012814b1134009409783f206aa047c4d503e502263138218801f0c84007406b89c20222019c10f006d005600a84e9012d0056047802d00d6005401986c900bd023e2d2806b811e138c0604033812e02ac05285dd00660ce4217806a806700cc01240ab8156025e06580090db6000c00280d105d602dc26f80968167106c012405980b200da03cc5990091019e059807905d202fa016c02d00cd029e01680a6807f00b401f4039805a00e206bc02d02d10356016815c81a300b43e140a5805a029205ec02d017902160168084802b00b400a40cf805a2442066c02d1719032e0168798819300b451b40c7805a2ad2062c02d1585030e0168a96818300b44af40bf805a2b0205dc02d131902de0168a12816700b454040b1805a293a056c02d150502a601689d4814700b452e409d805a288a04dc02d125902660168920812f00b4489408f805a2cca046c02d1619022e01685a500cd01e60168a8105da0ea4510407780ee26dc140898680ef09dc13d8aba80eb25b4140896280d7037c27385030f8a128c29e853b011d01a62ec848280cf1a0c55c80b10752285a032c44109b6078a02ec1ed0385004e0328013094e1964033807500b9019e034806b00ce0bac501406b8026018c175806a80eb00d4009406b80ce004c03586a1140228245ef89690baa27dc00486350e6a22b2035c06705d628242cc8a0480d30bac03385a51411019e7a9801280c316ac012404f892e0092009c02d00d6004c5a58bdf0151004e02789a914ce2d241118b4b0bd20b64009818b15ee09ec030899d015a1714122874d0c1901861b4803d00062442027ca670c6a2c64176803d1415004e5a58afd1682004c19c805e80272d242f4801315fa2d0406d89a90baa177427c804f0a8e188c2a7854d03721c2c03c8b190122299c0e7863505b2088c3a487510b7200240348b3b155d013e57e8be71681) (ReplayFast.packedGroup 4 0x2682015c03700d61e12014c003006e377a010c01f006a017a00fc027002f02d401e401580b20122008c1b11419003e006802d091a01e2001c0270006005c29a80530c0608142ff855502b5000e00f8017006600fc00180370b4209c40074003804e000a007c3950029000e0c38003002e00e40288003002e00cc0298039004219b42e38003002e00cc02985a1001e3e440088009123a007c02585ff0112160c153854703d201fc0158061001a01940388d1d1a4a08ec0af400f802e00440018017006600fc0298039009600bc00781bb005209540ba40298006005c0198053010600fc0258027007200bc00781bb00ae3c7c00f817b0062017411a87b500d600a2018c04b05e2021c3a2400f8c4e003c022402f8a462f6c017402987ce0034014806c801f003c5c9401f8066014c2ff893c802f009c025804f009a005c02e8205010600fc02a801f00a6199c2ff80890b06015c15380d302e2011a00bc007002d007e026803f0cd201aa00bc01f0096013c00b804d007e015400e8027006200f6045803c80631694032401f8096013c00b804d007e015400e80270012068c00f8025134216944d1402585ba009417589fa803f012c0278017009a00fc01380090346007c16e8060803f012c027804d00aa007400f85d90c6a218c1758074803f)) (q (ReplayFast.packedGroup 3 0x18a001c0270096001a000c027003e000400180078b32018a000c01f0026004431a8019000e0a0401380010256147c0bc84f309f201e4007806d0362006c16e800900c1000638680010016014200cc027000a004408780668027002401d4011800e009c0164005803e0014004c0270b4a16640328bdf00c5001600f8033000e0024011802100be00ec0088005091a0214013858d0c1601dc047803700a2029400986690055004600380230b4a010c24680371be10026010805f004e00642d28635010a002403e89ab091a166401489ae8013001c00485d505ba0bac00888628033001c0048027004200640d885a5004a) (ReplayFast.packedGroup 1 0x1004e0032000c001000a00440878027002e019c00a805f006e000c0278027001216942cc8065003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27940 : (runProg 6 (evenMask 217) (s27940,get4 s27940 0) p27940).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h28 h31 h52 h63 h64 h74 h76 h84 h87 h90 h93 h94 h99 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u43 := (R u107 Z2189 107)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s27940 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4374 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z943,Z5481,Z943,Z943⟩,⟨(R u7 Z1995 7),Z6245,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R Z7154 u74 74) u99 99),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4696 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z1200 20),(R (R Z5582 u93 93) u117 117),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u107 (R Z2239 u99 99) 107),Z6628,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨Z3319,Z7500,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z404 1),(R Z4952 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1649,(R Z5739 u117 117),Z1649,Z1649⟩,⟨(R Z2423 u43 43),(R Z6799 u99 99),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3615⟩,⟨⟨Z705,Z5237,Z705,Z705⟩,⟨(R u52 Z1835 52),(R Z5926 u99 99),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6913,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,(R Z3919 u93 93)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4422,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R Z5504 u117 117),Z1023,Z1023⟩,⟨Z2047,(R Z6324 u99 99),Z2047,Z2047⟩,⟨(R u121 Z2957 121),Z7223,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z290,(R Z4778 u76 76),Z290,Z290⟩,⟨(R u90 Z1316 90),(R Z5614 u120 120),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u107 Z2271 107),Z6716,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3378,(R Z7591 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z518 u43 43),(R Z4977 u93 93),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u65 Z1704 65),(R Z5771 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2485,Z6825,Z2485,Z2485⟩,Z3696⟩,⟨⟨(R u71 Z749 71),Z5271,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1879,(R Z6004 u99 99),Z1879,Z1879⟩,⟨(R u52 Z2677 52),Z6971,(R u52 Z2677 52),(R u52 Z2677 52)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4494,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1088,(R (R Z5529 u93 93) u120 120),Z1088,Z1088⟩,⟨(R u57 Z2089 57),(R Z6412 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),Z7295,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4834 u76 76) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1392 u95 95),(R Z5648 u117 117),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2332,(R Z6742 u74 74),Z2332,Z2332⟩,⟨Z3430,Z7642,Z3430,Z3430⟩⟩,⟨⟨Z605,Z5015,Z605,Z605⟩,⟨Z1755,Z5826,Z1755,Z1755⟩,⟨Z2504,Z6859,Z2504,Z2504⟩,Z3778⟩,⟨⟨(R Z805 u76 76),(R Z5418 u93 93),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1925,Z6084,Z1925,Z1925⟩,⟨(R Z2740 u61 61),(R Z7042 u74 74),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z4194⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4582,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5561 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2164,(R Z6496 u28 28),Z2164,Z2164⟩,⟨(R u126 Z3195 126),(R Z7416 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4887 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 Z1520 62),Z5700,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2365 62),Z6766,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3517,(R Z7759 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z652,(R Z5208 u93 93),Z652,Z652⟩,⟨Z1819,Z5855,Z1819,Z1819⟩,⟨Z2593,(R Z6888 u74 74),Z2593,Z2593⟩,Z3864⟩,⟨⟨(R u65 Z851 65),Z5437,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1966,Z6172,Z1966,Z1966⟩,⟨(R u126 Z2818 126),(R Z7079 u74 74),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4392 u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z967 u84 84),(R Z5485 u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2012 71),Z6264,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2888,Z7176,Z2888,Z2888⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4704,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5593,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2253,(R Z6644 u99 99),Z2253,Z2253⟩,⟨Z3326,Z7521,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z430 65),Z4956,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z5744 u120 120),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R u107 Z2438 107),Z6807,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3620⟩,⟨⟨(R u7 Z714 7),(R Z5243 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1855,Z5950,Z1855,Z1855⟩,⟨(R (R Z2664 u99 99) u116 116),Z6928,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,(R Z3992 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4450,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1044,(R Z5511 u93 93),Z1044,Z1044⟩,⟨Z2055,Z6348,Z2055,Z2055⟩,⟨(R u121 Z2961 121),(R Z7253 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z296,(R Z4800 u76 76),Z296,Z296⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5627,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2279,(R Z6721 u28 28),Z2279,Z2279⟩,⟨Z3385,(R Z7612 u99 99),Z3385,Z3385⟩⟩,⟨⟨Z547,(R Z4987 u117 117),Z547,Z547⟩,⟨Z1729,Z5777,Z1729,Z1729⟩,⟨Z2489,Z6834,Z2489,Z2489⟩,Z3733⟩,⟨⟨Z771,Z5290,Z771,Z771⟩,⟨Z1894,Z6020,Z1894,Z1894⟩,⟨(R u52 (R u20 Z2681 20) 52),Z6987,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4524,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1103,(R Z5537 u93 93),Z1103,Z1103⟩,⟨(R u121 Z2117 121),Z6436,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3059 121),Z7320,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4842 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1427,Z5665,Z1427,Z1427⟩,⟨Z2344,(R Z6747 u74 74),Z2344,Z2344⟩,⟨Z3443,(R Z7672 u99 99),Z3443,Z3443⟩⟩,⟨⟨Z618,Z5029,Z618,Z618⟩,⟨Z1759,(R Z5833 u117 117),Z1759,Z1759⟩,⟨(R u57 Z2512 57),(R Z6865 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3809⟩,⟨⟨(R Z809 u76 76),(R Z5423 u93 93),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1931,(R Z6108 u74 74),Z1931,Z1931⟩,⟨(R u62 Z2774 62),(R Z7049 u74 74),(R u62 Z2774 62),(R u62 Z2774 62)⟩,(R Z4244 u120 120)⟩⟩,⟨⟨⟨Z141,Z4642,Z141,Z141⟩,⟨(R u7 Z1141 7),(R Z5566 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2186 u74 74) u122 122),Z6516,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u126 Z3202 126),(R Z7437 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4895 u76 76) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5710,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R u126 Z2380 126),Z6780,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3524,Z7804,Z3524,Z3524⟩⟩,⟨⟨Z663,Z5214,Z663,Z663⟩,⟨Z1823,(R (R Z5863 u117 117) u120 120),Z1823,Z1823⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6893 u74 74),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3874⟩,⟨⟨Z864,Z5441,Z864,Z864⟩,⟨Z1973,Z6188,Z1973,Z1973⟩,⟨(R u63 Z2827 63),(R Z7096 u74 74),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4404 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u52 (R u20 Z974 20) 52),(R Z5491 u120 120),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R u71 Z2023 71),Z6280,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2939 57),(R Z7192 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z247,(R Z4722 u120 120),Z247,Z247⟩,⟨(R (R Z1234 u84 84) u120 120),Z5598,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2257,Z6664,Z2257,Z2257⟩,⟨Z3351,(R Z7571 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R Z461 u26 26),(R Z4962 u117 117),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u1 Z1663 1),Z5761,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,Z6812,Z2463,Z2463⟩,Z3645⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z5255 u120 120),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R (R Z1865 u99 99) u116 116),Z5968,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u52 Z2669 52),Z6941,(R u52 Z2669 52),(R u52 Z2669 52)⟩,(R Z4004 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4458 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5516 u93 93),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2071,(R Z6364 u28 28),Z2071,Z2071⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7269,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4813 u76 76) u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1375,Z5632,Z1375,Z1375⟩,⟨Z2295,Z6726,Z2295,Z2295⟩,⟨Z3412,Z7622,Z3412,Z3412⟩⟩,⟨⟨Z553,Z4997,Z553,Z553⟩,⟨Z1743,(R Z5784 u117 117),Z1743,Z1743⟩,⟨Z2495,(R (R Z6841 u28 28) u99 99),Z2495,Z2495⟩,Z3752⟩,⟨⟨Z777,(R Z5299 u117 117),Z777,Z777⟩,⟨Z1899,Z6040,Z1899,Z1899⟩,⟨(R u52 (R u20 Z2685 20) 52),(R Z6996 u28 28),(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩,Z4076⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4536,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1115,(R Z5543 u93 93),Z1115,Z1115⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6456 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3107,Z7329,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z335 7),(R Z4857 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u31 Z1459 31),(R Z5690 u120 120),(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨Z2348,(R Z6754 u28 28),Z2348,Z2348⟩,⟨Z3458,(R Z7713 u99 99),Z3458,Z3458⟩⟩,⟨⟨Z625,Z5036,Z625,Z625⟩,⟨Z1764,Z5841,Z1764,Z1764⟩,⟨(R u121 Z2542 121),Z6870,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3830⟩,⟨⟨(R u1 Z823 1),(R (R Z5427 u93 93) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1954,(R Z6124 u74 74),Z1954,Z1954⟩,⟨(R u62 Z2783 62),(R Z7056 u74 74),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z4318⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4662 u120 120),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u7 Z1148 7),(R Z5570 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2219 107),(R Z6548 u28 28),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u63 (R u31 Z3230 31) 63),(R Z7449 u28 28),(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4923 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u63 (R u31 Z1569 31) 63),Z5715,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R u126 Z2388 126),(R Z6786 u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3550,(R Z7823 u99 99),Z3550,Z3550⟩⟩,⟨⟨Z680,(R Z5224 u93 93),Z680,Z680⟩,⟨Z1827,Z5874,Z1827,Z1827⟩,⟨Z2613,(R Z6897 u74 74),Z2613,Z2613⟩,Z3878⟩,⟨⟨(R u90 Z899 90),(R Z5451 u120 120),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1977,Z6212,Z1977,Z1977⟩,⟨(R u63 Z2833 63),(R Z7124 u74 74),(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R Z4355 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4409 u93 93) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z982 20),(R Z5499 u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2036,Z6300,Z2036,Z2036⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7217 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z268,(R Z4749 u76 76),Z268,Z268⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5609,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2261,Z6700,Z2261,Z2261⟩,⟨Z3372,(R Z7578 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z466 u26 26),(R Z4968 u93 93),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u65 Z1692 65),Z5766,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2477 u64 64),Z6818,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3663⟩,⟨⟨(R u71 Z736 71),(R Z5264 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1869 u99 99) u116 116),Z5984,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u52 (R u20 Z2673 20) 52),Z6959,(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨Z35,Z4474,Z35,Z35⟩,⟨Z1077,(R Z5525 u93 93),Z1077,Z1077⟩,⟨(R Z2080 u120 120),Z6392,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7278,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1388 u95 95),Z5641,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2316 u61 61),(R Z6737 u74 74),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3422,(R Z7633 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z564,(R Z5009 u120 120),Z564,Z564⟩,⟨Z1750,(R Z5820 u120 120),Z1750,Z1750⟩,⟨Z2500,(R Z6847 u28 28),Z2500,Z2500⟩,Z3759⟩,⟨⟨Z787,Z5305,Z787,Z787⟩,⟨(R Z1921 u117 117),Z6056,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2729,Z7030,Z2729,Z2729⟩,Z4104⟩⟩,⟨⟨⟨Z88,Z4564,Z88,Z88⟩,⟨(R Z1124 u94 94),(R (R Z5547 u93 93) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2151,Z6476,Z2151,Z2151⟩,⟨(R Z3120 u122 122),(R Z7370 u99 99),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4866 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u62 Z1509 62),(R Z5695 u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2358 62),Z6759,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3472,(R Z7743 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z647,(R Z5044 u120 120),Z647,Z647⟩,⟨(R Z1789 u43 43),(R (R Z5847 u117 117) u120 120),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2560,(R Z6884 u74 74),Z2560,Z2560⟩,Z3859⟩,⟨⟨(R u65 Z843 65),Z5432,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1961,(R (R Z6144 u74 74) u99 99),Z1961,Z1961⟩,⟨(R u62 Z2790 62),(R Z7071 u74 74),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4324⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4682 u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u20 Z1194 20),(R (R Z5577 u93 93) u117 117),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u107 Z2228 107),(R Z6604 u99 99),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3303 126),Z7482,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z387,Z4927,Z387,Z387⟩,⟨Z1606,Z5732,Z1606,Z1606⟩,⟨(R u126 Z2394 126),Z6793,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3609⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R (R Z5231 u93 93) u117 117),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1831,Z5898,Z1831,Z1831⟩,⟨Z2630,Z6905,Z2630,Z2630⟩,Z3882⟩,⟨⟨(R u90 Z910 90),Z5466,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1987 7),Z6232,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z7145 u74 74) u99 99),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z4362⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4376 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z958,Z5482,Z958,Z958⟩,⟨(R u7 Z1996 7),Z6248,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z7155 u74 74) u99 99),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4698 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1206,(R (R Z5584 u93 93) u120 120),Z1206,Z1206⟩,⟨(R u107 (R Z2240 u99 99) 107),(R Z6632 u99 99),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨Z3321,Z7501,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z405 1),Z4953,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1650,(R Z5740 u120 120),Z1650,Z1650⟩,⟨(R u107 Z2428 107),Z6802,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3616⟩,⟨⟨(R u7 Z707 7),Z5240,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1836,Z5930,Z1836,Z1836⟩,⟨(R Z2661 u116 116),Z6919,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4438,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1032,(R Z5506 u120 120),Z1032,Z1032⟩,⟨Z2048,Z6328,Z2048,Z2048⟩,⟨(R u121 Z2958 121),Z7224,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z293,(R (R Z4781 u76 76) u120 120),Z293,Z293⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5615,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u107 Z2273 107),Z6718,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3380,(R Z7592 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z519 u43 43),Z4981,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1712,Z5772,Z1712,Z1712⟩,⟨Z2486,(R Z6829 u28 28),Z2486,Z2486⟩,Z3708⟩,⟨⟨Z758,(R Z5274 u120 120),Z758,Z758⟩,⟨Z1885,Z6008,Z1885,Z1885⟩,⟨(R u52 Z2678 52),Z6974,(R u52 Z2678 52),(R u52 Z2678 52)⟩,(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4496,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1098,(R Z5532 u93 93),Z1098,Z1098⟩,⟨(R u57 Z2093 57),(R Z6424 u99 99),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7297 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4835 u76 76) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1393 u95 95),(R Z5650 u120 120),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2334,(R Z6743 u74 74),Z2334,Z2334⟩,⟨Z3434,(R Z7646 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z606,Z5016,Z606,Z606⟩,⟨Z1756,(R Z5828 u117 117),Z1756,Z1756⟩,⟨Z2505,Z6862,Z2505,Z2505⟩,Z3801⟩,⟨⟨(R Z806 u76 76),(R Z5419 u93 93),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1926,Z6092,Z1926,Z1926⟩,⟨(R Z2741 u61 61),(R (R Z7043 u28 28) u74 74),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z4196⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4624,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5562 u93 93) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2173,Z6504,Z2173,Z2173⟩,⟨(R u126 Z3197 126),Z7418,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4890 u76 76) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u31 Z1554 31),(R (R Z5702 u117 117) u120 120),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u62 Z2367 62),Z6767,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3519,(R Z7760 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z653,Z5209,Z653,Z653⟩,⟨Z1820,(R (R Z5857 u117 117) u120 120),Z1820,Z1820⟩,⟨Z2596,(R Z6889 u74 74),Z2596,Z2596⟩,Z3866⟩,⟨⟨(R u65 Z853 65),Z5438,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1968,Z6176,Z1968,Z1968⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7083 u74 74),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z4338⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4393 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z968 u84 84) u87 87),Z5486,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u71 Z2013 71),(R Z6268 u99 99),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u52 Z2897 52),Z7185,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4712 u117 117) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5594 u117 117),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2254,(R Z6652 u99 99),Z2254,Z2254⟩,⟨Z3328,(R Z7547 u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z431 65),Z4958,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1655 u94 94) u95 95),(R (R Z5747 u117 117) u120 120),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u107 Z2440 107),(R Z6808 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3633⟩,⟨⟨(R u7 Z716 7),(R Z5244 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1857,Z5956,Z1857,Z1857⟩,⟨(R Z2665 u99 99),Z6934,(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R (R Z3994 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4452,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1046,(R Z5513 u93 93),Z1046,Z1046⟩,⟨Z2058,Z6352,Z2058,Z2058⟩,⟨(R u121 Z2962 121),Z7266,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z297,(R Z4801 u76 76),Z297,Z297⟩,⟨Z1341,(R Z5628 u117 117),Z1341,Z1341⟩,⟨Z2282,Z6723,Z2282,Z2282⟩,⟨Z3386,(R Z7613 u99 99),Z3386,Z3386⟩⟩,⟨⟨Z548,(R Z4988 u120 120),Z548,Z548⟩,⟨Z1735,(R Z5779 u117 117),Z1735,Z1735⟩,⟨Z2490,Z6835,Z2490,Z2490⟩,Z3735⟩,⟨⟨Z773,Z5292,Z773,Z773⟩,⟨Z1895,Z6028,Z1895,Z1895⟩,⟨(R u52 (R u20 Z2682 20) 52),Z6988,(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4528,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,(R (R Z5538 u93 93) u117 117),Z1105,Z1105⟩,⟨(R u121 Z2119 121),Z6440,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7322 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4844 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 Z1433 90),(R Z5669 u120 120),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2345,Z6749,Z2345,Z2345⟩,⟨Z3445,(R Z7692 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z620,Z5030,Z620,Z620⟩,⟨Z1760,(R Z5835 u120 120),Z1760,Z1760⟩,⟨(R u57 Z2518 57),(R Z6866 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3823⟩,⟨⟨(R Z810 u76 76),(R Z5424 u93 93),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1937,(R Z6112 u74 74),Z1937,Z1937⟩,⟨(R u62 Z2777 62),(R Z7050 u74 74),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4248⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4654,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5567 u93 93),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R (R Z2187 u74 74) u122 122),Z6520,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u126 Z3207 126),Z7438,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4898 u76 76) u117 117) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5711,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R u126 Z2382 126),Z6782,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3531,Z7808,Z3531,Z3531⟩⟩,⟨⟨Z675,Z5215,Z675,Z675⟩,⟨(R u52 Z1824 52),(R Z5864 u117 117),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z6894 u74 74) u99 99),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3875⟩,⟨⟨(R u20 Z877 20),Z5444,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1974,Z6192,Z1974,Z1974⟩,⟨Z2828,(R Z7107 u74 74),Z2828,Z2828⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4405 u93 93) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z976 20),Z5492,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z2024 u99 99),Z6284,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z2940 57),Z7194,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z261,(R Z4724 u120 120),Z261,Z261⟩,⟨(R u57 Z1253 57),Z5601,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2258,Z6672,Z2258,Z2258⟩,⟨Z3352,Z7572,Z3352,Z3352⟩⟩,⟨⟨Z462,Z4964,Z462,Z462⟩,⟨(R u1 Z1666 1),Z5762,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2469,Z6813,Z2469,Z2469⟩,Z3647⟩,⟨⟨(R u7 Z723 7),Z5258,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1866 u99 99),Z5972,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u52 (R u20 Z2670 20) 52),Z6942,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩,(R Z4006 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4462,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5517 u93 93) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2077 u120 120),(R Z6376 u99 99),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7273 u99 99),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4814 u76 76) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1376,(R Z5635 u120 120),Z1376,Z1376⟩,⟨Z2304,Z6727,Z2304,Z2304⟩,⟨Z3413,Z7623,Z3413,Z3413⟩⟩,⟨⟨Z555,(R Z4999 u120 120),Z555,Z555⟩,⟨Z1744,(R Z5786 u120 120),Z1744,Z1744⟩,⟨Z2497,(R Z6843 u28 28),Z2497,Z2497⟩,Z3754⟩,⟨⟨Z779,(R Z5300 u120 120),Z779,Z779⟩,⟨Z1902,Z6044,Z1902,Z1902⟩,⟨(R u52 (R u20 Z2686 20) 52),(R Z7009 u99 99),(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4540 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1118,(R Z5544 u93 93),Z1118,Z1118⟩,⟨(R u121 Z2126 121),Z6464,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3116,Z7332,Z3116,Z3116⟩⟩,⟨⟨(R u7 Z336 7),(R Z4861 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u31 Z1461 31),Z5691,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u62 Z2351 62),Z6756,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3469,(R Z7714 u99 99),Z3469,Z3469⟩⟩,⟨⟨Z629,Z5037,Z629,Z629⟩,⟨Z1771,(R Z5843 u117 117),Z1771,Z1771⟩,⟨(R u121 Z2547 121),Z6874,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3833⟩,⟨⟨(R u1 Z828 1),(R (R Z5428 u93 93) u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1955,(R Z6128 u74 74),Z1955,Z1955⟩,⟨(R u62 Z2786 62),(R (R Z7061 u74 74) u99 99),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z4319⟩⟩,⟨⟨⟨Z163,Z4666,Z163,Z163⟩,⟨(R u31 (R u7 Z1149 7) 31),(R (R Z5573 u93 93) u117 117),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u107 Z2221 107),(R Z6552 u28 28),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u63 (R u31 Z3231 31) 63),Z7463,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R u71 Z368 71),Z4924,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z5725,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R u126 Z2390 126),Z6788,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3589,(R Z7826 u99 99),Z3589,Z3589⟩⟩,⟨⟨Z687,(R Z5225 u93 93),Z687,Z687⟩,⟨(R u52 Z1828 52),Z5878,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2619 52),(R Z6898 u74 74),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3879⟩,⟨⟨(R u90 Z907 90),Z5452,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u7 Z1981 7),Z6216,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2836 63),(R Z7127 u74 74),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4412 u93 93) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u52 (R u20 Z983 20) 52),(R Z5500 u120 120),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨Z2041,Z6304,Z2041,Z2041⟩,⟨(R u121 Z2954 121),Z7219,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z269,(R Z4771 u76 76),Z269,Z269⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5610,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2262,Z6708,Z2262,Z2262⟩,⟨Z3373,(R Z7581 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z493,(R Z4971 u93 93),Z493,Z493⟩,⟨(R u65 Z1694 65),Z5768,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2479 u64 64),(R Z6819 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3668⟩,⟨⟨(R u71 Z740 71),(R Z5265 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1871,Z5988,Z1871,Z1871⟩,⟨(R u52 Z2674 52),Z6960,(R u52 Z2674 52),(R u52 Z2674 52)⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4482,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1078,(R Z5526 u93 93),Z1078,Z1078⟩,⟨(R Z2081 u120 120),Z6400,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3020 57),Z7283,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4823 u76 76) u93 93) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1389 u95 95),(R Z5644 u120 120),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2318 u61 61),(R (R Z6738 u28 28) u74 74),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3424,(R Z7636 u99 99),Z3424,Z3424⟩⟩,⟨⟨(R Z569 u28 28),Z5010,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1752,Z5821,Z1752,Z1752⟩,⟨Z2501,(R Z6856 u99 99),Z2501,Z2501⟩,Z3760⟩,⟨⟨Z788,(R (R Z5307 u117 117) u120 120),Z788,Z788⟩,⟨(R Z1922 u117 117),Z6060,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2731,(R Z7037 u74 74),Z2731,Z2731⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4570,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z5548 u93 93) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2157,Z6480,Z2157,Z2157⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7379 u99 99),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4876 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u62 Z1510 62),Z5696,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2360 62),Z6760,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3500,(R (R Z7749 u28 28) u99 99),Z3500,Z3500⟩⟩,⟨⟨(R Z649 u93 93),(R Z5048 u120 120),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1790 u43 43),(R Z5848 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u52 Z2572 52),(R Z6885 u74 74),(R u52 Z2572 52),(R u52 Z2572 52)⟩,Z3860⟩,⟨⟨(R u65 Z845 65),Z5433,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1962,(R Z6148 u74 74),Z1962,Z1962⟩,⟨(R u62 Z2792 62),(R (R Z7072 u28 28) u74 74),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4326⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4684 u120 120),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u20 Z1195 20),(R (R Z5578 u93 93) u120 120),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u107 (R Z2236 u99 99) 107),Z6612,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨(R u126 Z3306 126),Z7489,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4929,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u31 Z1608 31),Z5733,(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨Z2401,Z6794,Z2401,Z2401⟩,Z3610⟩,⟨⟨(R Z702 u94 94),(R (R Z5232 u93 93) u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u52 Z1832 52),Z5902,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2632,Z6909,Z2632,Z2632⟩,Z3885⟩,⟨⟨(R Z913 u84 84),Z5467,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1990 7),Z6236,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z7146 u74 74),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,Z4364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4382 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z964 u84 84) u87 87),Z5483,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u7 Z1997 7),Z6252,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u52 Z2884 52),(R Z7158 u74 74),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4700 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1222,Z5588,Z1222,Z1222⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z6636 u99 99),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3322,Z7508,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z424 65),Z4954,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1651,Z5741,Z1651,Z1651⟩,⟨(R u107 Z2432 107),Z6805,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3618⟩,⟨⟨(R u7 Z710 7),Z5241,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u52 Z1837 52),Z5934,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6920,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4440,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1038,(R Z5509 u93 93),Z1038,Z1038⟩,⟨Z2052,Z6332,Z2052,Z2052⟩,⟨(R u121 Z2959 121),Z7232,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z294,(R Z4782 u76 76),Z294,Z294⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5625,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R u107 Z2274 107),Z6719,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3382,(R Z7605 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u107 Z535 107),Z4983,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1723,(R Z5775 u117 117),Z1723,Z1723⟩,⟨Z2487,Z6831,Z2487,Z2487⟩,Z3710⟩,⟨⟨Z762,Z5275,Z762,Z762⟩,⟨Z1888,Z6012,Z1888,Z1888⟩,⟨(R u52 (R u20 Z2679 20) 52),Z6976,(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩,(R (R Z4038 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4502 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1100,(R Z5534 u93 93),Z1100,Z1100⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6428,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3048 121),(R Z7300 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4836 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u90 Z1421 90),(R Z5660 u120 120),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2336,(R Z6744 u74 74),Z2336,Z2336⟩,⟨Z3437,(R Z7647 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z609,(R Z5018 u120 120),Z609,Z609⟩,⟨Z1757,(R Z5829 u120 120),Z1757,Z1757⟩,⟨Z2506,(R Z6863 u99 99),Z2506,Z2506⟩,Z3803⟩,⟨⟨(R Z807 u76 76),(R Z5420 u93 93),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1928,Z6100,Z1928,Z1928⟩,⟨(R Z2743 u61 61),(R (R Z7046 u74 74) u99 99),(R Z2743 u61 61),(R Z2743 u61 61)⟩,(R Z4197 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4630,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R (R Z5563 u93 93) u120 120),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R Z2183 u122 122),(R Z6508 u99 99),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u126 Z3198 126),Z7420,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4891 u76 76) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u31 Z1555 31),(R Z5705 u120 120),(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R u62 Z2368 62),(R Z6772 u99 99),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3521,(R Z7798 u99 99),Z3521,Z3521⟩⟩,⟨⟨Z654,Z5210,Z654,Z654⟩,⟨(R u52 Z1821 52),(R Z5858 u117 117),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2605,(R Z6890 u74 74),Z2605,Z2605⟩,Z3868⟩,⟨⟨(R u65 Z854 65),(R Z5439 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1971,Z6180,Z1971,Z1971⟩,⟨Z2825,(R Z7084 u74 74),Z2825,Z2825⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4400 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z971 20),Z5488,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2018 71),Z6272,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2902 u64 64),Z7189,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4714 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5595 u120 120),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2255,Z6656,Z2255,Z2255⟩,⟨Z3335,Z7567,Z3335,Z3335⟩⟩,⟨⟨(R Z436 u74 74),Z4959,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R (R Z1656 u94 94) u95 95),(R Z5748 u117 117),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R Z2451 u127 127),Z6810,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3642⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z5245,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1859,(R Z5960 u74 74),Z1859,Z1859⟩,⟨(R u52 Z2667 52),Z6935,(R u52 Z2667 52),(R u52 Z2667 52)⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4454 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1047,(R Z5514 u93 93),Z1047,Z1047⟩,⟨Z2061,Z6356,Z2061,Z2061⟩,⟨(R u121 Z2963 121),Z7267,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z298,(R Z4805 u76 76),Z298,Z298⟩,⟨(R u31 Z1358 31),(R Z5629 u120 120),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2285,(R Z6724 u99 99),Z2285,Z2285⟩,⟨Z3388,(R Z7614 u99 99),Z3388,Z3388⟩⟩,⟨⟨Z550,Z4989,Z550,Z550⟩,⟨Z1740,(R Z5780 u120 120),Z1740,Z1740⟩,⟨Z2491,Z6838,Z2491,Z2491⟩,Z3738⟩,⟨⟨Z774,Z5296,Z774,Z774⟩,⟨Z1897,(R Z6032 u74 74),Z1897,Z1897⟩,⟨(R u52 Z2683 52),Z6991,(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z4064⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4530,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,(R (R Z5539 u93 93) u120 120),Z1108,Z1108⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6448,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3071,(R Z7325 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4846 u76 76) u120 120),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5670,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2346,Z6751,Z2346,Z2346⟩,⟨Z3446,(R Z7705 u99 99),Z3446,Z3446⟩⟩,⟨⟨Z621,(R Z5033 u120 120),Z621,Z621⟩,⟨Z1762,(R Z5839 u117 117),Z1762,Z1762⟩,⟨(R u121 Z2535 121),(R Z6868 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3827⟩,⟨⟨Z811,(R Z5425 u93 93),Z811,Z811⟩,⟨Z1951,(R Z6116 u74 74),Z1951,Z1951⟩,⟨(R u62 Z2780 62),(R Z7053 u74 74),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4314 u93 93)⟩⟩,⟨⟨⟨Z159,Z4656,Z159,Z159⟩,⟨(R u7 Z1145 7),(R (R Z5568 u93 93) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2188 u74 74) u122 122),Z6524,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7439,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4899 u76 76) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z5712,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R u126 Z2384 126),(R Z6783 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3534,Z7812,Z3534,Z3534⟩⟩,⟨⟨Z677,(R Z5219 u120 120),Z677,Z677⟩,⟨Z1825,(R Z5866 u120 120),Z1825,Z1825⟩,⟨(R Z2611 u122 122),(R Z6895 u74 74),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3876⟩,⟨⟨(R u90 Z895 90),Z5447,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1975,(R Z6196 u28 28),Z1975,Z1975⟩,⟨Z2829,(R Z7120 u74 74),Z2829,Z2829⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4406 u93 93) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u52 (R u20 Z977 20) 52),(R Z5496 u120 120),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z2030,Z6292,Z2030,Z2030⟩,⟨(R u57 Z2945 57),Z7198,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z264,(R Z4734 u76 76),Z264,Z264⟩,⟨(R u57 Z1254 57),(R Z5605 u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2259,Z6680,Z2259,Z2259⟩,⟨Z3353,Z7575,Z3353,Z3353⟩⟩,⟨⟨(R Z464 u26 26),(R Z4966 u93 93),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u1 Z1672 1),(R Z5764 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2472,Z6814,Z2472,Z2472⟩,Z3651⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z5260,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R (R Z1867 u99 99) u116 116),Z5976,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u52 Z2671 52),Z6945,(R u52 Z2671 52),(R u52 Z2671 52)⟩,(R Z4008 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4464,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z5518 u93 93) u120 120),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2078,Z6380,Z2078,Z2078⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7274 u99 99),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4818 u76 76) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1381,Z5636,Z1381,Z1381⟩,⟨Z2310,(R Z6733 u74 74),Z2310,Z2310⟩,⟨Z3415,Z7626,Z3415,Z3415⟩⟩,⟨⟨Z557,Z5002,Z557,Z557⟩,⟨Z1746,Z5817,Z1746,Z1746⟩,⟨Z2498,(R Z6844 u28 28),Z2498,Z2498⟩,Z3756⟩,⟨⟨Z780,(R Z5303 u117 117),Z780,Z780⟩,⟨Z1919,Z6048,Z1919,Z1919⟩,⟨Z2722,Z7012,Z2722,Z2722⟩,Z4092⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4546,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1121,(R Z5545 u93 93),Z1121,Z1121⟩,⟨(R u121 Z2128 121),(R Z6468 u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7333 u28 28),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4863 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1472 u61 61),Z5693,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u62 Z2354 62),(R Z6757 u99 99),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3470,Z7723,Z3470,Z3470⟩⟩,⟨⟨Z632,(R Z5039 u120 120),Z632,Z632⟩,⟨(R Z1787 u43 43),(R Z5844 u120 120),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2548 121),Z6875,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3854⟩,⟨⟨(R u1 Z830 1),(R Z5429 u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1956,(R (R Z6132 u28 28) u74 74),Z1956,Z1956⟩,⟨(R u62 Z2787 62),(R Z7064 u74 74),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z4320⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4674,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u20 Z1187 20),(R (R Z5574 u93 93) u120 120),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u107 Z2222 107),(R Z6560 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7467,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),Z4925,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u63 (R u31 Z1572 31) 63),Z5726,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨(R u126 Z2391 126),Z6789,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3596,Z7843,Z3596,Z3596⟩⟩,⟨⟨Z693,(R Z5227 u93 93),Z693,Z693⟩,⟨Z1829,Z5886,Z1829,Z1829⟩,⟨(R u52 Z2620 52),(R Z6900 u74 74),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3880⟩,⟨⟨(R u90 Z908 90),(R Z5461 u120 120),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u7 Z1984 7),Z6220,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z2839 63),(R (R Z7132 u28 28) u74 74),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4358 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4414 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 (R u20 Z986 20) 52),Z5501,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z2042,Z6308,Z2042,Z2042⟩,⟨(R u121 Z2955 121),(R Z7220 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z270,(R Z4772 u76 76),Z270,Z270⟩,⟨(R u121 Z1276 121),Z5611,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2269 107),(R Z6713 u74 74),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3375,Z7584,Z3375,Z3375⟩⟩,⟨⟨Z514,(R (R Z4975 u93 93) u117 117),Z514,Z514⟩,⟨(R u65 Z1695 65),Z5769,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2480 u64 64),Z6821,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3689⟩,⟨⟨(R u71 Z742 71),Z5269,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1873,(R Z5992 u28 28),Z1873,Z1873⟩,⟨(R u52 (R u20 Z2675 20) 52),(R Z6961 u28 28),(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4486,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,(R Z5527 u93 93),Z1079,Z1079⟩,⟨(R Z2082 u120 120),Z6404,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3022 57),Z7286,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4824 u76 76) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1390 u95 95),Z5645,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2320 u61 61),(R Z6740 u74 74),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3425,Z7637,Z3425,Z3425⟩⟩,⟨⟨(R Z572 u28 28),Z5013,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1753,Z5823,Z1753,Z1753⟩,⟨Z2502,Z6857,Z2502,Z2502⟩,Z3762⟩,⟨⟨Z794,(R Z5308 u117 117),Z794,Z794⟩,⟨(R Z1923 u117 117),(R Z6076 u99 99),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2735,(R Z7040 u74 74),Z2735,Z2735⟩,(R Z4110 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4576 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5549 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2159,Z6484,Z2159,Z2159⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7412,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4884 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u62 Z1515 62),(R Z5698 u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2362 62),Z6761,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3501,(R (R Z7750 u28 28) u99 99),Z3501,Z3501⟩⟩,⟨⟨(R Z650 u93 93),Z5049,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1791 u43 43),(R Z5850 u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u52 Z2576 52),(R Z6886 u74 74),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3861⟩,⟨⟨(R u65 Z847 65),Z5435,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1963,(R Z6160 u74 74),Z1963,Z1963⟩,⟨(R u126 Z2815 126),(R (R Z7075 u74 74) u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4328⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4686,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1197,(R Z5579 u93 93),Z1197,Z1197⟩,⟨(R u107 (R Z2237 u99 99) 107),Z6616,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7490,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4930,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u31 Z1614 31),(R Z5735 u120 120),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R u63 Z2404 63),Z6795,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3611⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z5233 u93 93),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1833,Z5906,Z1833,Z1833⟩,⟨Z2652,Z6911,Z2652,Z2652⟩,(R Z3895 u76 76)⟩,⟨⟨Z917,(R Z5470 u120 120),Z917,Z917⟩,⟨(R u7 Z1992 7),Z6240,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z7147 u74 74),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,(R Z4369 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4390 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5484 u117 117),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u71 Z2007 71),(R Z6256 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u52 Z2885 52),Z7173,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4702,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5592,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2242,(R Z6640 u99 99),Z2242,Z2242⟩,⟨Z3325,Z7518,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z427 65),Z4955,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1652,(R Z5743 u117 117),Z1652,Z1652⟩,⟨(R u107 Z2434 107),Z6806,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3619⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z5242,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u52 Z1838 52),Z5942,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6925 u99 99),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4448,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1041,(R Z5510 u93 93),Z1041,Z1041⟩,⟨Z2053,Z6340,Z2053,Z2053⟩,⟨(R u121 Z2960 121),(R Z7252 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z295,(R (R Z4799 u76 76) u93 93),Z295,Z295⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5626,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R u107 Z2276 107),Z6720,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3384,Z7608,Z3384,Z3384⟩⟩,⟨⟨(R Z540 u76 76),Z4984,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1726,(R Z5776 u120 120),Z1726,Z1726⟩,⟨Z2488,(R Z6832 u99 99),Z2488,Z2488⟩,Z3713⟩,⟨⟨Z770,Z5285,Z770,Z770⟩,⟨Z1893,Z6016,Z1893,Z1893⟩,⟨(R u52 Z2680 52),Z6978,(R u52 Z2680 52),(R u52 Z2680 52)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4506,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1102,(R Z5535 u93 93),Z1102,Z1102⟩,⟨(R u121 Z2115 121),Z6432,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7303,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4839 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u90 Z1424 90),Z5661,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2342,(R Z6745 u74 74),Z2342,Z2342⟩,⟨Z3441,(R Z7651 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z615,Z5019,Z615,Z615⟩,⟨Z1758,(R (R Z5832 u117 117) u120 120),Z1758,Z1758⟩,⟨Z2507,(R Z6864 u99 99),Z2507,Z2507⟩,Z3806⟩,⟨⟨Z808,(R Z5421 u93 93),Z808,Z808⟩,⟨Z1930,(R Z6104 u74 74),Z1930,Z1930⟩,⟨Z2772,(R Z7048 u74 74),Z2772,Z2772⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4636 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5564 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2185 u74 74) u122 122),Z6512,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u126 Z3201 126),Z7436,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4892 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u31 Z1556 31),Z5709,(R u31 Z1556 31),(R u31 Z1556 31)⟩,⟨(R u126 Z2377 126),Z6779,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3522,(R Z7799 u99 99),Z3522,Z3522⟩⟩,⟨⟨Z657,Z5212,Z657,Z657⟩,⟨Z1822,(R Z5860 u120 120),Z1822,Z1822⟩,⟨(R (R Z2607 u116 116) u122 122),(R (R Z6891 u28 28) u74 74),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3873⟩,⟨⟨(R u65 Z856 65),(R Z5440 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1972,Z6184,Z1972,Z1972⟩,⟨Z2826,(R Z7095 u74 74),Z2826,Z2826⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4402 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z973 20),(R Z5490 u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2019 71),Z6276,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2935 57),Z7191,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4716 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z5596,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2256,Z6660,Z2256,Z2256⟩,⟨Z3337,(R Z7568 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z453,Z4961,Z453,Z453⟩,⟨Z1659,(R Z5750 u120 120),Z1659,Z1659⟩,⟨Z2454,(R Z6811 u99 99),Z2454,Z2454⟩,Z3644⟩,⟨⟨(R u7 Z720 7),(R Z5254 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1862,Z5964,Z1862,Z1862⟩,⟨(R u52 Z2668 52),(R Z6939 u99 99),(R u52 Z2668 52),(R u52 Z2668 52)⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4455 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1049,(R Z5515 u93 93),Z1049,Z1049⟩,⟨Z2067,Z6360,Z2067,Z2067⟩,⟨(R (R u121 Z2964 121) u122 122),Z7268,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4809 u76 76) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1369,Z5630,Z1369,Z1369⟩,⟨(R Z2294 u76 76),Z6725,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3390,(R Z7617 u99 99),Z3390,Z3390⟩⟩,⟨⟨Z551,Z4994,Z551,Z551⟩,⟨Z1741,(R (R Z5783 u117 117) u120 120),Z1741,Z1741⟩,⟨Z2493,(R Z6840 u28 28),Z2493,Z2493⟩,Z3739⟩,⟨⟨Z776,Z5298,Z776,Z776⟩,⟨Z1898,Z6036,Z1898,Z1898⟩,⟨(R u52 (R u20 Z2684 20) 52),(R Z6995 u28 28),(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩,(R Z4066 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4534,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,(R Z5540 u93 93),Z1114,Z1114⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6452,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7326,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z334,(R Z4847 u76 76),Z334,Z334⟩,⟨(R u31 Z1450 31),(R Z5684 u120 120),(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨Z2347,Z6753,Z2347,Z2347⟩,⟨Z3447,Z7708,Z3447,Z3447⟩⟩,⟨⟨Z623,Z5034,Z623,Z623⟩,⟨Z1763,(R Z5840 u120 120),Z1763,Z1763⟩,⟨(R u121 Z2541 121),Z6869,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3829⟩,⟨⟨(R u1 Z817 1),(R Z5426 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1953,(R Z6120 u74 74),Z1953,Z1953⟩,⟨(R u62 Z2781 62),(R Z7055 u74 74),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4660 u117 117),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R (R Z5569 u93 93) u120 120),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u107 Z2216 107),Z6532,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u63 (R u31 Z3229 31) 63),(R Z7448 u28 28),(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4901 u76 76) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u63 (R u31 Z1568 31) 63),(R Z5714 u120 120),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨(R u126 Z2386 126),Z6785,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3547,(R Z7822 u99 99),Z3547,Z3547⟩⟩,⟨⟨Z678,(R Z5222 u93 93),Z678,Z678⟩,⟨(R u52 Z1826 52),(R (R Z5869 u117 117) u120 120),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6896 u74 74),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3877⟩,⟨⟨Z897,Z5449,Z897,Z897⟩,⟨Z1976,(R Z6208 u99 99),Z1976,Z1976⟩,⟨(R u63 Z2830 63),(R (R Z7121 u74 74) u99 99),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4354 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4408 u93 93) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u52 (R u20 Z980 20) 52),Z5497,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z2035,Z6296,Z2035,Z2035⟩,⟨(R u57 Z2946 57),Z7199,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z267,(R (R Z4748 u76 76) u120 120),Z267,Z267⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5606,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2260,Z6688,Z2260,Z2260⟩,⟨Z3355,Z7577,Z3355,Z3355⟩⟩,⟨⟨(R Z465 u26 26),(R Z4967 u93 93),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u1 Z1674 1),(R Z5765 u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2475 u64 64),Z6817,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3661⟩,⟨⟨(R u71 Z733 71),Z5261,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1868 u99 99) u116 116),Z5980,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u52 Z2672 52),Z6955,(R u52 Z2672 52),(R u52 Z2672 52)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4470,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,(R Z5519 u93 93),Z1076,Z1076⟩,⟨(R Z2079 u120 120),Z6384,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3018,(R Z7275 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4820 u76 76) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1387,(R Z5640 u120 120),Z1387,Z1387⟩,⟨Z2313,(R Z6735 u74 74),Z2313,Z2313⟩,⟨Z3417,Z7627,Z3417,Z3417⟩⟩,⟨⟨Z561,Z5005,Z561,Z561⟩,⟨Z1749,(R Z5819 u117 117),Z1749,Z1749⟩,⟨Z2499,(R Z6845 u28 28),Z2499,Z2499⟩,Z3757⟩,⟨⟨Z782,(R Z5304 u120 120),Z782,Z782⟩,⟨(R Z1920 u117 117),Z6052,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2723,(R Z7017 u99 99),Z2723,Z2723⟩,Z4102⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4562,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z1123 u94 94),(R Z5546 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2136,Z6472,Z2136,Z2136⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7357 u28 28),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4865 u76 76) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u62 Z1504 62),(R Z5694 u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2356 62),Z6758,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3471,Z7727,Z3471,Z3471⟩⟩,⟨⟨(R Z646 u93 93),Z5040,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1788,Z5845,Z1788,Z1788⟩,⟨(R Z2556 u117 117),Z6878,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3858⟩,⟨⟨(R u65 Z840 65),Z5431,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1957,(R Z6140 u74 74),Z1957,Z1957⟩,⟨(R u62 Z2789 62),(R Z7070 u74 74),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4322⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4676,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u20 Z1193 20),(R Z5575 u93 93),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u107 Z2225 107),(R Z6568 u28 28),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u126 Z3302 126),(R Z7469 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4926,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u31 Z1574 31),Z5730,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u126 Z2393 126),Z6790,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3608⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z5228 u93 93),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u52 Z1830 52),Z5894,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2623 52),Z6901,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3881⟩,⟨⟨Z909,Z5465,Z909,Z909⟩,⟨(R u7 Z1986 7),Z6224,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z2842 63),(R (R Z7133 u28 28) u74 74),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4360 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4416 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 (R u20 Z989 20) 52),(R (R Z5503 u117 117) u120 120),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z2044,Z6320,Z2044,Z2044⟩,⟨(R u121 Z2956 121),Z7222,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z287,(R Z4777 u76 76),Z287,Z287⟩,⟨(R u121 Z1277 121),(R Z5613 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2270 107),Z6715,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3376,(R (R Z7590 u28 28) u99 99),Z3376,Z3376⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4976 u93 93) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u65 Z1703 65),(R Z5770 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2482,(R Z6822 u99 99),Z2482,Z2482⟩,Z3691⟩,⟨⟨(R u71 Z746 71),Z5270,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1876,Z6000,Z1876,Z1876⟩,⟨(R u52 (R u20 Z2676 20) 52),(R Z6964 u99 99),(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4490,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,(R (R Z5528 u93 93) u117 117),Z1082,Z1082⟩,⟨Z2083,Z6408,Z2083,Z2083⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7294,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4830 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1391,(R (R Z5647 u117 117) u120 120),Z1391,Z1391⟩,⟨Z2325,(R (R Z6741 u74 74) u99 99),Z2325,Z2325⟩,⟨Z3427,Z7639,Z3427,Z3427⟩⟩,⟨⟨Z599,Z5014,Z599,Z599⟩,⟨Z1754,(R Z5825 u120 120),Z1754,Z1754⟩,⟨Z2503,Z6858,Z2503,Z2503⟩,Z3763⟩,⟨⟨Z800,(R Z5310 u120 120),Z800,Z800⟩,⟨Z1924,Z6080,Z1924,Z1924⟩,⟨Z2738,(R Z7041 u74 74),Z2738,Z2738⟩,(R Z4112 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4578 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5559 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2162,Z6492,Z2162,Z2162⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7413 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4886 u76 76) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 Z1516 62),(R Z5699 u120 120),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2364 62),Z6764,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3503,(R Z7754 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z651 u93 93),(R Z5054 u120 120),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1818,(R Z5854 u120 120),Z1818,Z1818⟩,⟨Z2585,(R Z6887 u74 74),Z2585,Z2585⟩,Z3863⟩,⟨⟨(R u65 Z849 65),Z5436,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1965,(R Z6168 u74 74),Z1965,Z1965⟩,⟨(R u126 Z2816 126),(R Z7078 u74 74),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4330⟩⟩,⟨⟨⟨Z194,Z4688,Z194,Z194⟩,⟨(R u20 Z1199 20),(R (R (R Z5581 u93 93) u117 117) u120 120),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u107 Z2238 107),Z6620,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3317,(R Z7491 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z398 1),(R Z4934 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5736,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u63 Z2415 63),(R Z6796 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3613⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z5235,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R u52 Z1834 52),Z5910,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2657,Z6912,Z2657,Z2657⟩,Z3914⟩,⟨⟨(R u20 Z926 20),Z5471,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1993 7),Z6244,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R Z7153 u74 74) u99 99),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,(R Z4372 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27940 ok27940)
