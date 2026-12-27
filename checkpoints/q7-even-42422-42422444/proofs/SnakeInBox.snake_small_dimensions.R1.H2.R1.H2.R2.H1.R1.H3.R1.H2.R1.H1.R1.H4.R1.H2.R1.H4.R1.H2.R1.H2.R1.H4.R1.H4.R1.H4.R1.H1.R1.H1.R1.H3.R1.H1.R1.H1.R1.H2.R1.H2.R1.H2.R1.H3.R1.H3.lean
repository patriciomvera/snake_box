import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s31820 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126452897726475) (lf 57349) (lf 57349)) (node (lf 15100813471) (lf 8855446047466539712540) (lf 15100813471) (lf 15100813471)) (node (lf 864793395251757214) (lf 9150593986731289870426) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 57731139018789) (lf 972878684514615316) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1269899) (lf 1053941278180196404) (lf 1269899) (lf 1269899)) (node (lf 11812520100) (lf 8855274923874838855732) (lf 11812520100) (lf 11812520100)) (node (lf 14564335813) (lf 1103473178237517846) (lf 14564335813) (lf 14564335813)) (node (lf 16175177957) (lf 130854232637544) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812111379) (lf 1116998269764829248) (lf 1812111379) (lf 1812111379)) (node (lf 1433767) (lf 981884780365398070) (lf 1433767) (lf 1433767)) (node (lf 15101206735) (lf 134705074077790) (lf 15101206735) (lf 15101206735)) (lf 1108019663920054450)) (node (node (lf 50031738724379) (lf 1053967666459263076) (lf 50031738724379) (lf 50031738724379)) (node (lf 64874877435926) (lf 1026926274868330560) (lf 64874877435926) (lf 64874877435926)) (node (lf 51683154083914) (lf 118759604551688) (lf 51683154083914) (lf 51683154083914)) (lf 3326231))) (node (node (node (lf 1597573) (lf 1053928083772227612) (lf 1597573) (lf 1597573)) (node (lf 3422871587) (lf 7822239236948668891180) (lf 3422871587) (lf 3422871587)) (node (lf 5570601027) (lf 8855491120846208843872) (lf 5570601027) (lf 5570601027)) (node (lf 61029942616103) (lf 828752501724708890) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 11611119757) (lf 981884783653765174) (lf 11611119757) (lf 11611119757)) (node (lf 102816082649251) (lf 981883680853770292) (lf 102816082649251) (lf 102816082649251)) (node (lf 14698504387) (lf 134702523744288) (lf 14698504387) (lf 14698504387)) (lf 16175194347)) (node (node (lf 46732801122323) (lf 1053958870097805396) (lf 46732801122323) (lf 46732801122323)) (node (lf 132504104607919) (lf 8634103147273783115830) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839151171) (lf 134704133898320) (lf 5839151171) (lf 5839151171)) (lf 2023607)) (node (node (lf 1286173) (lf 1117021359777448042) (lf 1286173) (lf 1286173)) (node (lf 136902151184567) (lf 1008922871206690900) (lf 136902151184567) (lf 136902151184567)) (node (lf 12913153249393756454942) (lf 7305577262904345001996) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3260711))) (node (node (node (lf 4630585349) (lf 981879286095626284) (lf 4630585349) (lf 4630585349)) (node (lf 11611185315) (lf 981879282807259180) (lf 11611185315) (lf 11611185315)) (node (lf 1459212463387459588) (lf 134701985955848) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1108012517094375590) (lf 909811794104107034) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1302673) (lf 954865384912748602) (lf 1302673) (lf 1302673)) (node (lf 24741830492172) (lf 9150593965840568942644) (lf 24741830492172) (lf 24741830492172)) (node (lf 129755929673868) (lf 1103475378334548006) (lf 129755929673868) (lf 129755929673868)) (lf 62129856913489)) (node (node (lf 14295408773) (lf 131950455947350) (lf 14295408773) (lf 14295408773)) (node (lf 3557187603) (lf 8634031091878768312378) (lf 3557187603) (lf 3557187603)) (node (lf 117112149942421) (lf 720658405899026440) (lf 117112149942421) (lf 117112149942421)) (lf 16577847519)) (node (node (lf 720662262378037388) (lf 9150395794262824747036) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 3959767066) (lf 8486529211176512684116) (lf 3959767066) (lf 3959767066)) (node (lf 53332622835744) (lf 6272613637970259607564) (lf 53332622835744) (lf 53332622835744)) (lf 3162439))) (node (node (node (lf 319495) (lf 864790088797028363) (lf 319495) (lf 319495)) (node (lf 10846928735012479320070) (lf 8855473077860397006892) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14295801989) (lf 134702523580428) (lf 14295801989) (lf 14295801989)) (node (lf 60480320782378) (lf 765702103586127908) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 3288473613) (lf 105562176667712) (lf 3288473613) (lf 3288473613)) (node (lf 8707709974640019669132) (lf 8855274924974350483510) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040730831) (lf 134701583761450) (lf 16040730831) (lf 16040730831)) (lf 974931)) (node (node (lf 12416376981) (lf 1117012563684425818) (lf 12416376981) (lf 12416376981)) (node (lf 3557179428) (lf 9150593969139103825978) (lf 3557179428) (lf 3557179428)) (node (lf 53332287348821) (lf 765703198936973320) (lf 53332287348821) (lf 53332287348821)) (lf 3293449)) (node (node (lf 10671579287) (lf 8486457122796149047324) (lf 10671579287) (lf 10671579287)) (node (lf 12953559213) (lf 1035951066443415638) (lf 12953559213) (lf 12953559213)) (node (lf 7181459523) (lf 909828289194442764) (lf 7181459523) (lf 7181459523)) (lf 3318163)))) (node (node (node (node (lf 548869) (lf 819740903148535836) (lf 548869) (lf 548869)) (node (lf 106113677893777) (lf 8855464061865049227292) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362469408) (lf 9150612001129799385178) (lf 4362469408) (lf 4362469408)) (node (lf 57181383196708) (lf 7674566193072293806102) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 24740957921293) (lf 1116991672695062580) (lf 24740957921293) (lf 24740957921293)) (node (lf 1400875) (lf 8412580087702768582708) (lf 1400875) (lf 1400875)) (node (lf 14497136836) (lf 1103490770423824406) (lf 14497136836) (lf 14497136836)) (lf 15906676909)) (node (node (lf 10134659219) (lf 116557561380948) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622125) (lf 1053942375477067830) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712273) (lf 1103500669115629636) (lf 1712273) (lf 1712273)) (lf 2007221)) (node (node (lf 102815008792731) (lf 1117018059967332363) (lf 102815008792731) (lf 102815008792731)) (node (lf 101717107859607) (lf 8412697187890150195264) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066955) (lf 909835981346619400) (lf 122610245066955) (lf 122610245066955)) (lf 3277083))) (node (node (node (lf 1597575) (lf 1116978477548142603) (lf 1597575) (lf 1597575)) (node (lf 15235063971) (lf 8633895976193365557292) (lf 15235063971) (lf 15235063971)) (node (lf 13624713411) (lf 9150639028225121796196) (lf 13624713411) (lf 13624713411)) (node (lf 65427854647335) (lf 7453232287984164061210) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 385041) (lf 1026920779659116598) (lf 385041) (lf 385041)) (node (lf 6862972516324592599178) (lf 1053941275965440052) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634058124478159274122) (lf 1103503965234642976) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 132507192058063)) (node (node (lf 10182981046450943836164) (lf 1117009265149542484) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106114751766673) (lf 9150620988537844842550) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569923) (lf 1103512765085892696) (lf 14698569923) (lf 14698569923)) (lf 66528373178456)) (node (node (lf 18143888187405) (lf 6715389547731715719196) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526453) (lf 1080980466318360660) (lf 12953526453) (lf 12953526453)) (node (lf 15101321423) (lf 8191020978444014092300) (lf 15101321423) (lf 15101321423)) (lf 3195179))) (node (node (node (lf 2483200005) (lf 1026915282369413164) (lf 2483200005) (lf 2483200005)) (node (lf 12148121765) (lf 1080958476085805100) (lf 12148121765) (lf 12148121765)) (node (lf 14295802051) (lf 134703730999304) (lf 14295802051) (lf 14295802051)) (node (lf 66527500755045) (lf 909828290536620064) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433739) (lf 1026922976333217803) (lf 1433739) (lf 1433739)) (node (lf 103915460059301) (lf 9150611980239078457396) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465223) (lf 1103496269055787046) (lf 5436465223) (lf 5436465223)) (lf 62129789796432)) (node (node (lf 117110136348821) (lf 136347495612427) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282405043) (lf 1026922976333447226) (lf 12282405043) (lf 12282405043)) (node (lf 1098997070629994644) (lf 720660604922314760) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 16510730462)) (node (node (lf 846764701413179532) (lf 8412535038512355262492) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12685107355) (lf 8634112170965712289876) (lf 12685107355) (lf 12685107355)) (node (lf 123710025113761) (lf 7674566187574735667212) (lf 123710025113761) (lf 123710025113761)) (lf 3293511))) (node (node (node (lf 1630343) (lf 98965106901044) (lf 1630343) (lf 1630343)) (node (lf 12282290339) (lf 6863008549512073887796) (lf 12282290339) (lf 12282290339)) (node (lf 56630687948871) (lf 1103500665357533196) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407411962027) (lf 101166210678822) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288604689) (lf 1026926277217255488) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 8412580088802280210486) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 1103490772168654896) (lf 14966972615) (lf 14966972615)) (lf 679987)) (node (node (lf 12416458901) (lf 1035951068658057312) (lf 12416458901) (lf 12416458901)) (node (lf 103915996995749) (lf 8855473085556978401338) (lf 103915996995749) (lf 103915996995749)) (node (lf 1549291054346977364) (lf 1071947978161569800) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3244301)) (node (node (lf 14966579351) (lf 1008892084881113116) (lf 14966579351) (lf 14966579351)) (node (lf 12684992669) (lf 1035953265466703958) (lf 12684992669) (lf 12684992669)) (node (lf 15369789635) (lf 6272586620770541846548) (lf 15369789635) (lf 15369789635)) (lf 3309929)))) (node (node (node (node (lf 286739) (lf 85770967367708) (lf 286739) (lf 286739)) (node (lf 15100813457) (lf 8855491083462813499420) (lf 15100813457) (lf 15100813457)) (node (lf 12953526449) (lf 9150666044325327929434) (lf 12953526449) (lf 12953526449)) (node (lf 1099008066820260036) (lf 909828289865531414) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 9887652990688889487364) (lf 837769595577647158) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90067113590792198824411146) (lf 9150449850652492824628) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979607107) (lf 1103475377529241626) (lf 58829979607107) (lf 58829979607107)) (lf 62129856929871)) (node (node (lf 10403111059) (lf 1008922871206674443) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446929) (lf 8855419040162426601526) (lf 62126769446929) (lf 62126769446929)) (node (lf 16175079633) (lf 1103500669249847366) (lf 16175079633) (lf 16175079633)) (lf 8121147447)) (node (node (lf 120409073885339) (lf 1080990363735162982) (lf 120409073885339) (lf 120409073885339)) (node (lf 16577388711) (lf 8486529200181396406336) (lf 16577388711) (lf 16577388711)) (node (lf 122060489244826) (lf 5682263784414951669772) (lf 122060489244826) (lf 122060489244826)) (lf 3277089))) (node (node (node (lf 1335443) (lf 819749699509993516) (lf 1335443) (lf 1335443)) (node (lf 12013887651) (lf 9150449846254446313516) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 9150666053121420951658) (lf 14161600707) (lf 14161600707)) (node (lf 127008828350631) (lf 7453250302382673575962) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647179) (lf 1080963975187660854) (lf 647179) (lf 647179)) (node (lf 8633913991695749628042) (lf 8486484157588052852788) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13624713357) (lf 1103489671851704356) (lf 13624713357) (lf 13624713357)) (lf 16040943847)) (node (node (lf 14295408787) (lf 123154631229526) (lf 14295408787) (lf 14295408787)) (node (lf 16174817457) (lf 8412580091001303466042) (lf 16174817457) (lf 16174817457)) (node (lf 48933972369477) (lf 693631310173929480) (lf 48933972369477) (lf 48933972369477)) (lf 136905708437720)) (node (node (lf 17594132365324) (lf 8855211860285916020764) (lf 17594132365324) (lf 17594132365324)) (node (lf 16711622837) (lf 8634058127770183745620) (lf 16711622837) (lf 16711622837)) (node (lf 1008928926708908190) (lf 7305586270103599759372) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3178801))) (node (node (node (lf 13221601413) (lf 1080958477897957420) (lf 13221601413) (lf 13221601413)) (node (lf 15369412773) (lf 8486484153190006341676) (lf 15369412773) (lf 15369412773)) (node (lf 125908377182403) (lf 16442523656) (lf 125908377182403) (lf 125908377182403)) (node (lf 1621361843598311524) (lf 8191237162221244547104) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1695879) (lf 1080966172666970123) (lf 1695879) (lf 1695879)) (node (lf 97318390243469) (lf 8855491096656953032756) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 1103512761730449446) (lf 6375989323) (lf 6375989323)) (lf 132507191877809)) (node (node (lf 47832446984211) (lf 1026940571136852058) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550856883) (lf 1116994970223034426) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 792718200033984520) (lf 48934106488855) (lf 48934106488855)) (lf 3227907)) (node (node (lf 6375612447) (lf 9150404801462079504412) (lf 6375612447) (lf 6375612447)) (node (lf 12550824091) (lf 9150639019429028773972) (lf 12550824091) (lf 12550824091)) (node (lf 123709957996704) (lf 7453223273088327909388) (lf 123709957996704) (lf 123709957996704)) (lf 3244363))) (node (node (node (lf 145136138895364) (lf 1026919680147488820) (lf 145136138895364) (lf 145136138895364)) (node (lf 15503646887) (lf 8412535051706494795828) (lf 15503646887) (lf 15503646887)) (node (lf 98531217821735768159698950) (lf 1103473178103300116) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071986469458690218) (lf 101166881767472) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 11879456909) (lf 1035933474257109003) (lf 11879456909) (lf 11879456909)) (node (lf 7449468967) (lf 954863182332723254) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 1103503966308384816) (lf 1712209) (lf 1712209)) (lf 2007251)) (node (node (lf 101165808402580) (lf 1080987063388209163) (lf 101165808402580) (lf 101165808402580)) (node (lf 9002857885867424759956) (lf 954868679890862144) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777877) (lf 909820588183601160) (lf 1777877) (lf 1777877)) (lf 3260687)) (node (node (lf 35736342732817) (lf 1080949679992782876) (lf 35736342732817) (lf 35736342732817)) (node (lf 1581239) (lf 1053968763756265558) (lf 1581239) (lf 1581239)) (node (lf 15504007331) (lf 8781343814799604269076) (lf 15504007331) (lf 15504007331)) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 1026906486007955484) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 8486313016404165951532) (lf 1335331) (lf 1335331)) (node (lf 869298094524989600) (lf 9150612004428334268512) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1099008066820014244) (lf 828750302701420570) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 11611021453) (lf 954863185889493046) (lf 11611021453) (lf 11611021453)) (node (lf 129204361732267) (lf 8486457135990288580660) (lf 129204361732267) (lf 129204361732267)) (node (lf 99740291233317385788735498) (lf 134700510019610) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 110620845065368920025317422)) (node (node (lf 14161240211) (lf 1026937269984591883) (lf 14161240211) (lf 14161240211)) (node (lf 11879702701) (lf 8634085132875273601078) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 1103500669518282826) (lf 1728595) (lf 1728595)) (lf 2040055)) (node (node (lf 6862900449933387776138) (lf 1117019160754192486) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416639157) (lf 8855473088855513284672) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 6272559594774731063308) (lf 1826911) (lf 1826911)) (lf 3309861))) (node (node (node (lf 1089541) (lf 864785690750451723) (lf 1089541) (lf 1089541)) (node (lf 55528894275619) (lf 8412670155297269645356) (lf 55528894275619) (lf 55528894275619)) (node (lf 8338874188302428700867) (lf 134700912082952) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805189808295) (lf 8781415875692177211418) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647215) (lf 1116992771199516683) (lf 647215) (lf 647215)) (node (lf 24741897609229) (lf 8412724202890844700724) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906414733) (lf 1103500666968145956) (lf 15906414733) (lf 15906414733)) (lf 16040911055)) (node (node (lf 10537312389) (lf 126452897726550) (lf 10537312389) (lf 10537312389)) (node (lf 1466419) (lf 8043735281518988918842) (lf 1466419) (lf 1466419)) (node (lf 48384216547396) (lf 792710503452475400) (lf 48384216547396) (lf 48384216547396)) (lf 2007277)) (node (node (lf 103914386186381) (lf 8412526031313100505116) (lf 103914386186381) (lf 103914386186381)) (node (lf 1531963) (lf 8486511196778003169364) (lf 1531963) (lf 1531963)) (node (lf 53332689952801) (lf 6272586616372495335436) (lf 53332689952801) (lf 53332689952801)) (lf 3326257))) (node (node (node (lf 882795696851353733) (lf 819754097288069172) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 8412526040113556504708) (lf 8486511174787770613804) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369674949) (lf 1103469879031496716) (lf 15369674949) (lf 15369674949)) (node (lf 61030076604459) (lf 936836690403262496) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7600842271574581133446) (lf 1116994970222805003) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 6936768500368374268044) (lf 837769592020877366) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449862223) (lf 1103490771766001706) (lf 7449862223) (lf 7449862223)) (lf 1085498367919390896)) (node (node (lf 84023517546408279781031942) (lf 1080983766665396314) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550824083) (lf 9150566947541339553850) (lf 12550824083) (lf 12550824083)) (node (lf 4353854988144777773126) (lf 765702099425329160) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3178761)) (node (node (lf 10805829787) (lf 9150449837458353291292) (lf 10805829787) (lf 10805829787)) (node (lf 12685107381) (lf 1035947767908483158) (lf 12685107381) (lf 12685107381)) (node (lf 6913040483) (lf 7453250294686092181516) (lf 6913040483) (lf 6913040483)) (lf 3293521))) (node (node (node (lf 221195) (lf 1035926877187244043) (lf 221195) (lf 221195)) (node (lf 12416589991) (lf 9150404814656219037748) (lf 12416589991) (lf 12416589991)) (node (lf 1035941177349128326) (lf 1103489670777962516) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177963) (lf 8781623053369664536624) (lf 16175177963) (lf 16175177963))) (node (node (lf 14027202705) (lf 1080969472745799744) (lf 14027202705) (lf 14027202705)) (node (lf 16040468655) (lf 8486457137089800208438) (lf 16040468655) (lf 16040468655)) (node (lf 1513271053890756624) (lf 134703463465030) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 2023603)) (node (node (lf 118759605141654) (lf 1117015862219309152) (lf 118759605141654) (lf 118759605141654)) (node (lf 1499191) (lf 8634031095177303195712) (lf 1499191) (lf 1499191)) (node (lf 16711950553) (lf 1071953475719790600) (lf 16711950553) (lf 16711950553)) (lf 3162391)) (node (node (lf 10625756950164884652048) (lf 8855419025868775440412) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1532079) (lf 1117021358502264918) (lf 1532079) (lf 1532079)) (node (lf 1876069) (lf 7674566191972782178324) (lf 1876069) (lf 1876069)) (lf 3187075))))) (node (node (node (node (node (lf 90117) (lf 136348502523915) (lf 90117) (lf 90117)) (node (lf 10805813393) (lf 9150593952646429409308) (lf 10805813393) (lf 10805813393)) (node (lf 1581121) (lf 8486529214475047567450) (lf 1581121) (lf 1581121)) (node (lf 57181383442500) (lf 8191291198819703324692) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 1400971) (lf 1080962875676033076) (lf 1400971) (lf 1400971)) (node (lf 12349391012) (lf 9150422829054728552500) (lf 12349391012) (lf 12349391012)) (node (lf 118761216065732) (lf 1103475377260806166) (lf 118761216065732) (lf 118761216065732)) (node (lf 1974509) (lf 8191291225207982391364) (lf 1974509) (lf 1974509))) (node (node (lf 5570207763) (lf 1116998268757737483) (lf 5570207763) (lf 5570207763)) (node (lf 16040452263) (lf 1008906378532274230) (lf 16040452263) (lf 16040452263)) (node (lf 16174948559) (lf 16443179112) (lf 16174948559) (lf 16174948559)) (lf 2040053)) (node (node (lf 85231410240267290920763402) (lf 1080989262411497483) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 531454995955236886) (lf 1035933474257289280) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 51683154083866) (lf 122058139484168) (lf 51683154083866) (lf 51683154083866)) (lf 3162395))) (node (node (node (lf 1138823) (lf 1053928084040663068) (lf 1138823) (lf 1138823)) (node (lf 11208532131) (lf 819749695953223724) (lf 11208532131) (lf 11208532131)) (node (lf 5033746499) (lf 9150639026026098540640) (lf 5033746499) (lf 5033746499)) (node (lf 57731273252903) (lf 8191093043734633545754) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 6346382602072256233604) (lf 1008906381149601846) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129204361715875) (lf 1008905279020646452) (lf 129204361715875) (lf 129204361715875)) (node (lf 15772246211) (lf 1103490771094913056) (lf 15772246211) (lf 15772246211)) (lf 132507192090831)) (node (node (lf 29139004465157) (lf 1080980468130512980) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953460909) (lf 8855464076158700388406) (lf 12953460909) (lf 12953460909)) (node (lf 14698586323) (lf 1103512764549021776) (lf 14698586323) (lf 14698586323)) (lf 16577781943)) (node (node (lf 18143888236565) (lf 1117024658043895920) (lf 18143888236565) (lf 18143888236565)) (node (lf 1515703) (lf 1026937269984608340) (lf 1515703) (lf 1515703)) (node (lf 12913148743045081579550) (lf 7453151215494289850380) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3309863))) (node (node (node (lf 1409392645) (lf 1008900880973791243) (lf 1409392645) (lf 1409392645)) (node (lf 12148056227) (lf 1008900880974135340) (lf 12148056227) (lf 12148056227)) (node (lf 1459221259480481796) (lf 16443179016) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1108016365720617126) (lf 828755800662294560) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1433745) (lf 102263910219834) (lf 1433745) (lf 1433745)) (node (lf 26391299260428) (lf 8486529193584326639668) (lf 26391299260428) (lf 26391299260428)) (node (lf 129756332327052) (lf 1103478676869480486) (lf 129756332327052) (lf 129756332327052)) (lf 62129856913457)) (node (node (lf 14295670933) (lf 131950724382806) (lf 14295670933) (lf 14295670933)) (node (lf 3959873587) (lf 8855392020763685584954) (lf 3959873587) (lf 3959873587)) (node (lf 1098997070630109380) (lf 747680004065902600) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 2023663)) (node (node (lf 846764701413228692) (lf 6863008536317934354460) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 32438948806682) (lf 8634103163766457532500) (lf 32438948806682) (lf 32438948806682)) (node (lf 53332220182560) (lf 828750301761896460) (lf 53332220182560) (lf 53332220182560)) (lf 3211591))) (node (node (node (lf 581639) (lf 864790093830291508) (lf 581639) (lf 581639)) (node (lf 10847144907794593103878) (lf 9150620983040286703660) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15369543813) (lf 1103490769752735756) (lf 15369543813) (lf 15369543813)) (node (lf 58830449360938) (lf 7453277329477995986980) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 2214731785) (lf 105558888153099) (lf 2214731785) (lf 2214731785)) (node (lf 8707709976289488437388) (lf 9150422830154240180278) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893198023) (lf 1103512761998884906) (lf 13893198023) (lf 13893198023)) (lf 974899)) (node (node (lf 12416458903) (lf 1026943869403299936) (lf 12416458903) (lf 12416458903)) (node (lf 3557179412) (lf 8486529196882861523002) (lf 3557179412) (lf 3557179412)) (node (lf 66526426882133) (lf 101166210138120) (lf 66526426882133) (lf 66526426882133)) (lf 3326217)) (node (node (lf 1302683) (lf 8634031075386093895708) (lf 1302683) (lf 1302683)) (node (lf 12953559197) (lf 1053965465221333078) (lf 12953559197) (lf 12953559197)) (node (lf 7181459491) (lf 972878683977744396) (lf 7181459491) (lf 7181459491)) (lf 3342687)))) (node (node (node (node (lf 155659) (lf 819740903416971292) (lf 155659) (lf 155659)) (node (lf 123705863938193) (lf 9150611967044938924060) (lf 123705863938193) (lf 123705863938193)) (node (lf 4362469408) (lf 8855473103149164445786) (lf 4362469408) (lf 4362469408)) (node (lf 130307497681061) (lf 828753600967917590) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 24740957888517) (lf 1116991671687872523) (lf 24740957888517) (lf 24740957888517)) (node (lf 58827026571307) (lf 8486367063997741006900) (lf 58827026571307) (lf 58827026571307)) (node (lf 14497218758) (lf 1103503964563554326) (lf 14497218758) (lf 14497218758)) (lf 1941677)) (node (node (lf 10403094675) (lf 981901276328181844) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446959) (lf 1080963973643943990) (lf 62126769446959) (lf 62126769446959)) (node (lf 16175079633) (lf 134703328591940) (lf 16175079633) (lf 16175079633)) (lf 2023543)) (node (node (lf 120407194837147) (lf 1117018061242564708) (lf 120407194837147) (lf 120407194837147)) (node (lf 12282388647) (lf 9150566950839874437184) (lf 12282388647) (lf 12282388647)) (node (lf 122610245066907) (lf 999907975236206600) (lf 122610245066907) (lf 122610245066907)) (lf 3326235))) (node (node (node (lf 1204363) (lf 1116978478823964700) (lf 1204363) (lf 1204363)) (node (lf 11476983971) (lf 8855256905078282829868) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 9150666049822886068324) (lf 14161584323) (lf 14161584323)) (node (lf 4353927054535982596134) (lf 6494019610548032061466) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 647185) (lf 1026920777309929483) (lf 647185) (lf 647185)) (node (lf 8633859947400709554314) (lf 1080962874132316212) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027415749) (lf 134700912672800) (lf 14027415749) (lf 14027415749)) (lf 132507192058031)) (node (node (lf 10182981059645083369476) (lf 119855827861590) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 132504104607917) (lf 8855491097756464660534) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698569875) (lf 134705073422430) (lf 14698569875) (lf 14698569875)) (lf 8121139304)) (node (node (lf 17594132414484) (lf 8043555121041219354652) (lf 17594132414484) (lf 17594132414484)) (node (lf 12953526453) (lf 1117009263874195540) (lf 12953526453) (lf 12953526453)) (node (lf 15101321375) (lf 666609717644263436) (lf 15101321375) (lf 15101321375)) (lf 3244331))) (node (node (node (lf 4630814725) (lf 1035922481624170540) (lf 4630814725) (lf 4630814725)) (node (lf 11611185285) (lf 1116987273641639980) (lf 11611185285) (lf 11611185285)) (node (lf 15369543875) (lf 134704133701640) (lf 15369543875) (lf 15369543875)) (node (lf 66528037642343) (lf 1071957877122252832) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695883) (lf 1026922978950807610) (lf 1695883) (lf 1695883)) (node (lf 95119232770189) (lf 8634112153373526245428) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 1103500667102363686) (lf 6376005711) (lf 6376005711)) (lf 62129789796400)) (node (node (lf 117110136283269) (lf 136348770959446) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550840499) (lf 1035930175722405946) (lf 12550840499) (lf 12550840499)) (node (lf 48934106587159) (lf 738675003700232200) (lf 48934106587159) (lf 48934106587159)) (lf 3162371)) (node (node (lf 1302559) (lf 8486322014807327686684) (lf 1302559) (lf 1302559)) (node (lf 103916399648939) (lf 8855473099850629562452) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709622460577) (lf 7969714092754625363980) (lf 123709622460577) (lf 123709622460577)) (lf 3342663))) (node (node (node (lf 1188959098322862084) (lf 98965375336500) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15503515811) (lf 7822239241346715402292) (lf 15503515811) (lf 15503515811)) (node (lf 12027664488512300269574) (lf 134699570495500) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407411765419) (lf 792726999885283370) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5436088337) (lf 1026926274868150283) (lf 5436088337) (lf 5436088337)) (node (lf 7449485359) (lf 8633941017687197483062) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 1103492971191943216) (lf 16040714439) (lf 16040714439)) (lf 64877763379250)) (node (node (lf 14563942549) (lf 1035951066443415563) (lf 14563942549) (lf 14563942549)) (node (lf 101716973625493) (lf 9150620990736868098106) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101272277) (lf 792726996127137800) (lf 15101272277) (lf 15101272277)) (lf 3162383)) (node (node (lf 1826975) (lf 1026906483659030556) (lf 1826975) (lf 1826975)) (node (lf 7084401006900703232156) (lf 1053967664244621398) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15369789603) (lf 828747003763834900) (lf 15369789603) (lf 15369789603)) (lf 3342697)))) (node (node (node (node (lf 548883) (lf 85771235803164) (lf 548883) (lf 548883)) (node (lf 15101075617) (lf 9150638988642703196188) (lf 15101075617) (lf 15101075617)) (node (lf 12953526433) (lf 8486529217773582450784) (lf 12953526433) (lf 12953526433)) (node (lf 1099008066820260004) (lf 972878684648833046) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 9887652997286160605194) (lf 864791193073483830) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 90068884478223274941366282) (lf 954862082821095476) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12175256455500754599946) (lf 134702523695130) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 62129856929839)) (node (node (lf 12013723795) (lf 1008922874092453972) (lf 12013723795) (lf 12013723795)) (node (lf 11215908654132681342992) (lf 9150566945342316298294) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101206673) (lf 134703462809670) (lf 15101206673) (lf 15101206673)) (lf 7986798679)) (node (node (lf 120407194820755) (lf 1117019159478976519) (lf 120407194820755) (lf 120407194820755)) (node (lf 16577388695) (lf 8855464081656258527296) (lf 16577388695) (lf 16577388695)) (node (lf 122060489179290) (lf 5903624713299868942348) (lf 122060489179290) (lf 122060489179290)) (lf 3326241))) (node (node (node (lf 1597587) (lf 837764092583575563) (lf 1597587) (lf 1597587)) (node (lf 15235113123) (lf 954857684774584364) (lf 15235113123) (lf 15235113123)) (node (lf 15235342531) (lf 134699569741832) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941383) (lf 7674611231267590848538) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385031) (lf 1080963973643681803) (lf 385031) (lf 385031)) (node (lf 1417261) (lf 8634058110177997701172) (lf 1417261) (lf 1417261)) (node (lf 15906463885) (lf 1103490771363348516) (lf 15906463885) (lf 15906463885)) (lf 131407411994799)) (node (node (lf 99516339626131) (lf 125353386082390) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174686353) (lf 8633941019886220738618) (lf 16174686353) (lf 16174686353)) (node (lf 48933972369429) (lf 720652908340805640) (lf 48933972369429) (lf 48933972369429)) (lf 136905708437688)) (node (node (lf 88521223397525) (lf 9150359765465805717532) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581241) (lf 8855419056655101018196) (lf 1581241) (lf 1581241)) (node (lf 1843297) (lf 675616916899020812) (lf 1843297) (lf 1843297)) (lf 3211569))) (node (node (node (lf 11074183301) (lf 1116987274648551468) (lf 11074183301) (lf 11074183301)) (node (lf 15369281669) (lf 8855419034664868462636) (lf 15369281669) (lf 15369281669)) (node (lf 1745093) (lf 134706147213320) (lf 1745093) (lf 1745093)) (node (lf 1621361844068098150) (lf 7674737335355692335136) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1433759) (lf 1080966174479351866) (lf 1433759) (lf 1433759)) (node (lf 103915728511117) (lf 9150639001836842729524) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731147) (lf 1103478677137915946) (lf 7449731147) (lf 7449731147)) (lf 132507057660081)) (node (node (lf 47832447049751) (lf 1035947767908483083) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282388643) (lf 8412697184591615311930) (lf 12282388643) (lf 12282388643)) (node (lf 52232641470535) (lf 101165404733448) (lf 52232641470535) (lf 52232641470535)) (lf 3252619)) (node (node (lf 2080595991) (lf 8633913981795782049820) (lf 2080595991) (lf 2080595991)) (node (lf 12550758555) (lf 9150666041026793046100) (lf 12550758555) (lf 12550758555)) (node (lf 1013431976446263456) (lf 8191093036038052151308) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3342667))) (node (node (node (lf 145136608681990) (lf 1026919677798285323) (lf 145136608681990) (lf 145136608681990)) (node (lf 8486322024707295297670) (lf 8486322028001467220020) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893165251) (lf 1103475377126588436) (lf 13893165251) (lf 13893165251)) (node (lf 1071986469458493610) (lf 8781541988576371720240) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14026940557) (lf 1035933476740448320) (lf 14026940557) (lf 14026940557)) (node (lf 11879702699) (lf 8043735279319965663286) (lf 11879702699) (lf 11879702699)) (node (lf 1513262256791076880) (lf 134701986414640) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 2007219)) (node (node (lf 118757994446996) (lf 1080987065200279648) (lf 118757994446996) (lf 118757994446996)) (node (lf 9002839869819446395028) (lf 8265096213702441074752) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711885013) (lf 999892582073188360) (lf 16711885013) (lf 16711885013)) (lf 3293455)) (node (node (lf 53330676293661) (lf 1116978477548617756) (lf 53330676293661) (lf 53330676293661)) (node (lf 1581231) (lf 1080990361923141718) (lf 1581231) (lf 1581231)) (node (lf 15772442819) (lf 6272613642368306118676) (lf 15772442819) (lf 15772442819)) (lf 3309935)))) (node (node (node (node (lf 1138821) (lf 1026906486276390940) (lf 1138821) (lf 1138821)) (node (lf 2617548835) (lf 8633886968994110799916) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 8634112177562782056544) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 7453205266386399789082) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049477) (lf 100064618528822) (lf 95118293049477) (lf 95118293049477)) (node (lf 102815948431523) (lf 8634031088580233429044) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198019) (lf 1103473178908606496) (lf 13893198019) (lf 13893198019)) (lf 13503521126143398363182)) (node (node (lf 7748434236364146507923) (lf 1026937272601968724) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 8855446061760190873654) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839167571) (lf 134703731245130) (lf 5839167571) (lf 5839167571)) (lf 16712130791)) (node (node (lf 8043492070650799079562) (lf 1080992560946429963) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416639157) (lf 9150620994035402981440) (lf 12416639157) (lf 12416639157)) (node (lf 53332690034775) (lf 6493920523659648335884) (lf 53332690034775) (lf 53332690034775)) (lf 3162407))) (node (node (node (lf 872488965) (lf 864785695783780396) (lf 872488965) (lf 872488965)) (node (lf 55528894341157) (lf 8634031084182186917932) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 134701180551176) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846534) (lf 8781442897289941483546) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81605370723245044590002182) (lf 1116992772475125814) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 8486511179185817124916) (lf 26941055082509) (lf 26941055082509)) (node (lf 129756332376260) (lf 1103503965503078436) (lf 129756332376260) (lf 129756332376260)) (lf 16040911023)) (node (node (lf 12147990677) (lf 126450683002891) (lf 12147990677) (lf 12147990677)) (node (lf 3691421747) (lf 8265096210403906191418) (lf 3691421747) (lf 3691421747)) (node (lf 48384216547348) (lf 909804095508938760) (lf 48384216547348) (lf 48384216547348)) (lf 2007229)) (node (node (lf 88521223348365) (lf 8486313007608072929308) (lf 88521223348365) (lf 88521223348365)) (node (lf 32439015923739) (lf 8634085149367948017748) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332287299617) (lf 828747003226963980) (lf 53332287299617) (lf 53332287299617)) (lf 3350935))) (node (node (node (lf 1105927) (lf 819754091852234763) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 9150593961442522431532) (lf 1368103) (lf 1368103)) (node (lf 14295801989) (lf 1103472078054785036) (lf 14295801989) (lf 14295801989)) (node (lf 58830516477995) (lf 8781587015776552484896) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187857) (lf 1116994971498381370) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486564) (lf 8043618185729653817398) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448523) (lf 1103496269324222506) (lf 14027448523) (lf 14027448523)) (lf 132507124760752)) (node (node (lf 12282159251) (lf 1117012562409111559) (lf 12282159251) (lf 12282159251)) (node (lf 6863008549520194945170) (lf 8412724206189379584058) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 4353854988144777773078) (lf 792723697592205320) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3211529)) (node (node (lf 10805829783) (lf 954848888681562140) (lf 10805829783) (lf 10805829783)) (node (lf 12685107373) (lf 1080983764853276758) (lf 12685107373) (lf 12685107373)) (node (lf 7181475939) (lf 765688909446594572) (lf 7181475939) (lf 7181475939)) (lf 3342673))) (node (node (node (lf 352267) (lf 1035926879670681652) (lf 352267) (lf 352267)) (node (lf 12416589989) (lf 8412553066105004310580) (lf 12416589989) (lf 12416589989)) (node (lf 14027382981) (lf 1103496267847827476) (lf 14027382981) (lf 14027382981)) (node (lf 15906726117) (lf 972886383511928902) (lf 15906726117) (lf 15906726117))) (node (node (lf 936845490254913676) (lf 1080969471201902603) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 11745452199) (lf 8634031089679745056822) (lf 11745452199) (lf 11745452199)) (node (lf 1712335) (lf 134703731900490) (lf 1712335) (lf 1712335)) (lf 1859795)) (node (node (lf 118759605141652) (lf 1035953265466703883) (lf 118759605141652) (lf 118759605141652)) (node (lf 30239992635415) (lf 9150539929242110165056) (lf 30239992635415) (lf 30239992635415)) (node (lf 2040025) (lf 108863999754248) (lf 2040025) (lf 2040025)) (lf 3227927)) (node (node (lf 10625756967207516225552) (lf 9150566931048665137180) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1532063) (lf 1117024657037197398) (lf 1532063) (lf 1532063)) (node (lf 57731139264581) (lf 7969714097152671875092) (lf 57731139264581) (lf 57731139264581)) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 774704907143184412) (lf 155653) (lf 155653)) (node (lf 12953329821) (lf 8486529180390187106332) (lf 12953329821) (lf 12953329821)) (node (lf 532528) (lf 8634103167064992415834) (lf 532528) (lf 532528)) (node (lf 57181383442468) (lf 6272586621870053474326) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 1663115) (lf 1080962874132037643) (lf 1663115) (lf 1663115)) (node (lf 12349472934) (lf 7822284277342989189172) (lf 12349472934) (lf 12349472934)) (node (lf 118761216065732) (lf 1103478675795738646) (lf 118761216065732) (lf 118761216065732)) (node (lf 16175177901) (lf 8191327254005001420868) (lf 16175177901) (lf 16175177901))) (node (node (lf 1812127763) (lf 1116998270033264704) (lf 1812127763) (lf 1812127763)) (node (lf 1958063) (lf 1026920777310191670) (lf 1958063) (lf 1958063)) (node (lf 1843409) (lf 134706147819630) (lf 1843409) (lf 1843409)) (lf 2007269)) (node (node (lf 85232590831888008332066826) (lf 1080989264223535204) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416639143) (lf 1080969471202082880) (lf 12416639143) (lf 12416639143)) (node (lf 50033282596890) (lf 12348882952) (lf 50033282596890) (lf 50033282596890)) (lf 3195163))) (node (node (node (lf 1204359) (lf 1080949681804935196) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 8043600165833586163756) (lf 11476967587) (lf 11476967587)) (node (lf 5570650179) (lf 9150666047623862812768) (lf 5570650179) (lf 5570650179)) (node (lf 56631493189671) (lf 6272640667264605274138) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 139275) (lf 1008906378532012043) (lf 139275) (lf 139275)) (node (lf 129205167055019) (lf 1026919677798563892) (lf 129205167055019) (lf 129205167055019)) (node (lf 15772377291) (lf 1103496268653133856) (lf 15772377291) (lf 15772377291)) (lf 132507192090799)) (node (node (lf 46732801187861) (lf 1117009264881107028) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686289) (lf 9150611981338590085174) (lf 11879686289) (lf 11879686289)) (node (lf 14295916739) (lf 1103503968992739416) (lf 14295916739) (lf 14295916739)) (lf 2039929)) (node (node (lf 18143888236557) (lf 1117024657037197323) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622839) (lf 1035944469373567060) (lf 16711622839) (lf 16711622839)) (node (lf 123710025195727) (lf 7674512144379207122956) (lf 123710025195727) (lf 123710025195727)) (lf 3326247))) (node (node (node (lf 2483134469) (lf 1008900883859898412) (lf 2483134469) (lf 2483134469)) (node (lf 15369281699) (lf 1026915279752052780) (lf 15369281699) (lf 15369281699)) (node (lf 1459221260487139332) (lf 134703328296968) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 9076870067985174806694) (lf 7674611234566125731872) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695889) (lf 981886982677020730) (lf 1695889) (lf 1695889)) (node (lf 97318390292645) (lf 8634103146174271488052) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 1103489671985922086) (lf 1695823) (lf 1695823)) (lf 62129856716849)) (node (node (lf 99516339626117) (lf 136347495612423) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959840803) (lf 9150539925943575281722) (lf 3959840803) (lf 3959840803)) (node (lf 1098997070630109332) (lf 765694402843820040) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 2023647)) (node (node (lf 846764701413228684) (lf 7822239228152575868956) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685107379) (lf 8855464092651374805076) (lf 12685107379) (lf 12685107379)) (node (lf 123710025179345) (lf 7305631306099873546252) (lf 123710025179345) (lf 123710025179345)) (lf 3227975))) (node (node (node (lf 1237127) (lf 954862086109429812) (lf 1237127) (lf 1237127)) (node (lf 10847144912193109417990) (lf 9150638997438796218412) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1630279) (lf 1103492968776024076) (lf 1630279) (lf 1630279)) (node (lf 131407546245323) (lf 792723701350400036) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 3288473609) (lf 105562445103168) (lf 3288473609) (lf 3288473609)) (node (lf 1433647) (lf 7822284278442500816950) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 134702523875376) (lf 14966972619) (lf 14966972619)) (lf 811091)) (node (node (lf 14563942551) (lf 1026943867054456843) (lf 14563942551) (lf 14563942551)) (node (lf 29140413874196) (lf 8855464078357723643962) (lf 29140413874196) (lf 29140413874196)) (node (lf 66526963769431) (lf 909818389160312840) (lf 66526963769431) (lf 66526963769431)) (lf 3178765)) (node (node (lf 14966579355) (lf 8855392004271011168284) (lf 14966579355) (lf 14966579355)) (node (lf 12685058221) (lf 1080987063388209238) (lf 12685058221) (lf 12685058221)) (node (lf 15504023779) (lf 101164465848332) (lf 15504023779) (lf 15504023779)) (lf 3178857)))) (node (node (node (node (lf 286731) (lf 864776894657298443) (lf 286731) (lf 286731)) (node (lf 123708011454621) (lf 8855473069064303984668) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953559225) (lf 9150621008329054142554) (lf 12953559225) (lf 12953559225)) (node (lf 125909316706469) (lf 7969741119849947774998) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 80999653353768227677749252) (lf 1116991672963498036) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58826892337187) (lf 8633941016587685855284) (lf 58826892337187) (lf 58826892337187)) (node (lf 14497218756) (lf 134700241584150) (lf 14497218756) (lf 14497218756)) (lf 1957999)) (node (node (lf 12013707411) (lf 1008922871206674439) (lf 12013707411) (lf 12013707411)) (node (lf 35737416605713) (lf 1116992771199778870) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101206673) (lf 1103512763743715396) (lf 15101206673) (lf 15101206673)) (lf 8121147495)) (node (node (lf 102814874558611) (lf 1053968763756265483) (lf 102814874558611) (lf 102814874558611)) (node (lf 12282388631) (lf 8634085138372831739968) (lf 12282388631) (lf 12282388631)) (node (lf 122610245001371) (lf 1071965570347876360) (lf 122610245001371) (lf 122610245001371)) (lf 3211553))) (node (node (node (lf 1335435) (lf 810742500255236140) (lf 1335435) (lf 1335435)) (node (lf 12013854883) (lf 9150404810258172526636) (lf 12013854883) (lf 12013854883)) (node (lf 15235326147) (lf 9150639029324633423974) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526599) (lf 828755800259641370) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 253963) (lf 1026920779927552054) (lf 253963) (lf 253963)) (node (lf 8633913991695816810634) (lf 1116991671688151092) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 15906513099) (lf 1103475378200330276) (lf 15906513099) (lf 15906513099)) (lf 16175194319)) (node (node (lf 10537312403) (lf 119856096297046) (lf 10537312403) (lf 10537312403)) (node (lf 132503030833297) (lf 9150639002936354357302) (lf 132503030833297) (lf 132503030833297)) (node (lf 981901281160872082) (lf 134706147213416) (lf 981901281160872082) (lf 981901281160872082)) (lf 8121139288)) (node (node (lf 17594132414476) (lf 8412490002516081475612) (lf 17594132414476) (lf 17594132414476)) (node (lf 1515701) (lf 8412697198885266473044) (lf 1515701) (lf 1515701)) (node (lf 14967070927) (lf 8781316788803793485836) (lf 14967070927) (lf 14967070927)) (lf 3260715))) (node (node (node (lf 10000375941) (lf 1053936877918584843) (lf 10000375941) (lf 10000375941)) (node (lf 15369347237) (lf 8265123224305089069100) (lf 15369347237) (lf 15369347237)) (node (lf 14295802051) (lf 134704670638088) (lf 14295802051) (lf 14295802051)) (node (lf 66528037642341) (lf 7674728328156437577760) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1302663) (lf 1035930175722176523) (lf 1302663) (lf 1302663)) (node (lf 103915460059277) (lf 8855473082258443518004) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449747535) (lf 1103503965637296166) (lf 7449747535) (lf 7449747535)) (lf 62129789599792)) (node (node (lf 7822230220957683957892) (lf 1008926172627337306) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170915) (lf 1053944574500323386) (lf 12148170915) (lf 12148170915)) (node (lf 52232775721031) (lf 747682203089190920) (lf 52232775721031) (lf 52232775721031)) (lf 3187075)) (node (node (lf 2214846491) (lf 8633895967397272535068) (lf 2214846491) (lf 2214846491)) (node (lf 103916399583387) (lf 9150621005030519259220) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709958062288) (lf 720652913172807692) (lf 123709958062288) (lf 123709958062288)) (lf 3162443))) (node (node (node (lf 1188959098322862084) (lf 981883684142137396) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12282355879) (lf 819754093999734836) (lf 12282355879) (lf 12282355879)) (node (lf 12027736546106338197510) (lf 1103512759985618956) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 129207851638955) (lf 8781442906086034505770) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5436219409) (lf 1026926277485690944) (lf 5436219409) (lf 5436219409)) (node (lf 3154468903) (lf 8855301946572114755638) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 1103496269726875696) (lf 16040845519) (lf 16040845519)) (lf 2023669)) (node (node (lf 14564139157) (lf 1053965467167572064) (lf 14564139157) (lf 14564139157)) (node (lf 103915996881045) (lf 9150639005135377612858) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101272277) (lf 101166478606344) (lf 15101272277) (lf 15101272277)) (lf 3211535)) (node (node (lf 1318945) (lf 1035913683047989276) (lf 1318945) (lf 1318945)) (node (lf 12953542839) (lf 1080989262411497558) (lf 12953542839) (lf 12953542839)) (node (lf 15772475619) (lf 7453178241490100633620) (lf 15772475619) (lf 15772475619)) (lf 3162479)))) (node (node (node (node (lf 548899) (lf 981870490002604060) (lf 548899) (lf 548899)) (node (lf 123708011454609) (lf 9150666010240467468316) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953460897) (lf 8634103170363527299168) (lf 12953460897) (lf 12953460897)) (node (lf 1099004218327990436) (lf 972859989864153110) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 95118293082253) (lf 864791188308672523) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884532267569981440010) (lf 8265096207105371308084) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12175328513094792527882) (lf 1103500666297057306) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 62129856897071)) (node (node (lf 14161207443) (lf 1026937269984591879) (lf 14161207443) (lf 14161207443)) (node (lf 11216124826914795126800) (lf 8412724203990356328502) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16174948497) (lf 1103512763877933126) (lf 16174948497) (lf 16174948497)) (lf 7986798647)) (node (node (lf 120409073901723) (lf 1117019160485757030) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076626847213796245654) (lf 9150611986836148224064) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120410617757850) (lf 6051198665889813790732) (lf 120410617757850) (lf 120410617757850)) (lf 3195173))) (node (node (node (lf 1597603) (lf 837764098019508268) (lf 1597603) (lf 1597603)) (node (lf 8338730055520019054755) (lf 8043735273822407524396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 134700106678280) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941351) (lf 8191120065332397817882) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385055) (lf 1080963975456096310) (lf 385055) (lf 385055)) (node (lf 26941055131685) (lf 8855419039062914973748) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906513093) (lf 1103492970386636836) (lf 15906513093) (lf 15906513093)) (lf 16040943823)) (node (node (lf 117108525670547) (lf 125351037157387) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607889) (lf 9150449853951027707962) (lf 132504104607889) (lf 132504104607889)) (node (lf 46734814781461) (lf 738667307118723080) (lf 46734814781461) (lf 46734814781461)) (lf 1121531563521802424)) (node (node (lf 88521223397517) (lf 810733700605444124) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711688377) (lf 9150566961834990714964) (lf 16711688377) (lf 16711688377)) (node (lf 53332690018385) (lf 8781325796003048243212) (lf 53332690018385) (lf 53332690018385)) (lf 3244337))) (node (node (node (lf 13221666949) (lf 1116987273641295883) (lf 13221666949) (lf 13221666949)) (node (lf 125906229502117) (lf 9150566939844758159404) (lf 125906229502117) (lf 125906229502117)) (node (lf 1876165) (lf 1103463281961631756) (lf 1876165) (lf 1876165)) (node (lf 1621361844068098148) (lf 7969885240535582031904) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 1695903) (lf 1116994970222804999) (lf 1695903) (lf 1695903)) (node (lf 103915460010125) (lf 9150666023434607001652) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989319) (lf 134702523826218) (lf 6375989319) (lf 6375989319)) (lf 132507124990160)) (node (node (lf 10256632915856606773254) (lf 1035947770391609434) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388627) (lf 8634058113476532584506) (lf 12282388627) (lf 12282388627)) (node (lf 65427317907527) (lf 891797393312530440) (lf 65427317907527) (lf 65427317907527)) (lf 3293443)) (node (node (lf 6375596059) (lf 8855274910680699322396) (lf 6375596059) (lf 6375596059)) (node (lf 846779546229620890) (lf 1008926169741606998) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123709555343520) (lf 738667311682322444) (lf 123709555343520) (lf 123709555343520)) (lf 3178833))) (node (node (node (lf 1138699) (lf 1026919680415924276) (lf 1138699) (lf 1138699)) (node (lf 11879637157) (lf 8633895980591412068404) (lf 11879637157) (lf 11879637157)) (node (lf 15503777987) (lf 1103478675661520916) (lf 15503777987) (lf 15503777987)) (node (lf 1062978719843958954) (lf 8781560002974881234992) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 11879587985) (lf 1053947874981527616) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 8265096208204882935862) (lf 11879702695) (lf 11879702695)) (node (lf 1513271052884099088) (lf 1103512762401538096) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 2023651)) (node (node (lf 972878685320429716) (lf 1117015861950873696) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 9002857884217955877012) (lf 8412670166292385923136) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711950553) (lf 1071950177184858120) (lf 16711950553) (lf 16711950553)) (lf 3326223)) (node (node (lf 53330676293649) (lf 8412697168098940895260) (lf 53330676293649) (lf 53330676293649)) (node (lf 1581215) (lf 1117019159478976598) (lf 1581215) (lf 1581215)) (node (lf 15772442787) (lf 7305631310497920057364) (lf 15772442787) (lf 15772442787)) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 1035913683047514123) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 8855247897879028072492) (lf 2885984291) (lf 2885984291)) (node (lf 4765294659) (lf 8855473106447699329120) (lf 4765294659) (lf 4765294659)) (node (lf 57731273482279) (lf 7674566195271317061658) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 10537246853) (lf 100061329932299) (lf 10537246853) (lf 10537246853)) (node (lf 129204227498147) (lf 8855392017465150701620) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698537163) (lf 1103475377931894816) (lf 14698537163) (lf 14698537163)) (lf 13503516619794991923246)) (node (node (lf 1220629) (lf 1035944469373550603) (lf 1220629) (lf 1220629)) (node (lf 12953460911) (lf 9150593966940080570422) (lf 12953460911) (lf 12953460911)) (node (lf 6107603027) (lf 1103500669920936016) (lf 6107603027) (lf 6107603027)) (lf 16712130743)) (node (node (lf 8043618172539944263818) (lf 1117021359509012586) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 136901614297269) (lf 9150639008433912496192) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332690001999) (lf 828743704692031500) (lf 53332690001999) (lf 53332690001999)) (lf 3211559))) (node (node (node (lf 1409359877) (lf 954857688331354156) (lf 1409359877) (lf 1409359877)) (node (lf 55528894275589) (lf 8855392013067104190508) (lf 55528894275589) (lf 55528894275589)) (node (lf 55531042021443) (lf 134701314785288) (lf 55531042021443) (lf 55531042021443)) (node (lf 1108016365720846502) (lf 972878684917268506) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1187979) (lf 864793392096739386) (lf 1187979) (lf 1187979)) (node (lf 26391299309604) (lf 8634085131775761973300) (lf 26391299309604) (lf 26391299309604)) (node (lf 114362766885004) (lf 134701181108260) (lf 114362766885004) (lf 114362766885004)) (lf 8855513644349823500462)) (node (node (lf 14295474325) (lf 126453166162006) (lf 14295474325) (lf 14295474325)) (node (lf 3959857203) (lf 8412670162993851039802) (lf 3959857203) (lf 3959857203)) (node (lf 46734747664404) (lf 999876089398525960) (lf 46734747664404) (lf 46734747664404)) (lf 1941693)) (node (node (lf 103914654638229) (lf 8633886960198017777692) (lf 103914654638229) (lf 103914654638229)) (node (lf 3959832618) (lf 8855446078252865290324) (lf 3959832618) (lf 3959832618)) (node (lf 53332622901328) (lf 7453178237092054122508) (lf 53332622901328) (lf 53332622901328)) (lf 3195205))) (node (node (node (lf 73735) (lf 837768490630152203) (lf 73735) (lf 73735)) (node (lf 56628540137507) (lf 9150611975841031946284) (lf 56628540137507) (lf 56628540137507)) (node (lf 15369543813) (lf 1103475376589717516) (lf 15369543813) (lf 15369543813)) (node (lf 60480320979018) (lf 7305676355290286866468) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1140957193) (lf 954868683179196480) (lf 1140957193) (lf 1140957193)) (node (lf 8707655931444491223180) (lf 8264979114614571089974) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448519) (lf 1103500667370799146) (lf 14027448519) (lf 14027448519)) (lf 132506990543024)) (node (node (lf 819742003734659206) (lf 1117012563415990362) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1482805) (lf 8486511182484352008250) (lf 1482805) (lf 1482805)) (node (lf 4353827965996922093590) (lf 999889283538255880) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 3227913)) (node (node (lf 1319071) (lf 8265096193911231774748) (lf 1319071) (lf 1319071)) (node (lf 12685107357) (lf 1117012562409111638) (lf 12685107357) (lf 12685107357)) (node (lf 6778806339) (lf 792710507210866700) (lf 6778806339) (lf 6778806339)) (lf 3277145))) (node (node (node (lf 614411) (lf 1053941277911760948) (lf 614411) (lf 614411)) (node (lf 101166882275492) (lf 8486340042399976734772) (lf 101166882275492) (lf 101166882275492)) (node (lf 14564253893) (lf 1103503964429336596) (lf 14564253893) (lf 14564253893)) (node (lf 1941739) (lf 108864000032838) (lf 1941739) (lf 1941739))) (node (node (lf 1204243) (lf 1080969473014235200) (lf 1204243) (lf 1204243)) (node (lf 1433771) (lf 8855392018564662329398) (lf 1433771) (lf 1433771)) (node (lf 15101206735) (lf 134704134553680) (lf 15101206735) (lf 15101206735)) (lf 1859763)) (node (node (lf 1269787) (lf 1035953267949748324) (lf 1269787) (lf 1269787)) (node (lf 65424633159703) (lf 981890277923536960) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 111063023042568) (lf 1794139) (lf 1794139)) (lf 3277079)) (node (node (lf 10805829789) (lf 8412724189696705167388) (lf 10805829789) (lf 10805829789)) (node (lf 1499311) (lf 8412724223781565628506) (lf 1499311) (lf 1499311)) (node (lf 57731139264549) (lf 8191075026037589147668) (lf 57731139264549) (lf 57731139264549)) (lf 100064886702087))))) (node (node (node (node (node (lf 286725) (lf 810733704162213916) (lf 286725) (lf 286725)) (node (lf 15100813469) (lf 8634103132980131954716) (lf 15100813469) (lf 15100813469)) (node (lf 532512) (lf 8855464095949909688410) (lf 532512) (lf 532512)) (node (lf 55531914428452) (lf 828747003898052630) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1155085) (lf 1080962875944468532) (lf 1155085) (lf 1155085)) (node (lf 12349472932) (lf 8265006135112823734324) (lf 12349472932) (lf 12349472932)) (node (lf 13960265924) (lf 134702523662358) (lf 13960265924) (lf 13960265924)) (node (lf 1941733) (lf 8781623070961850581072) (lf 1941733) (lf 1941733))) (node (node (lf 5570224147) (lf 116557292945492) (lf 5570224147) (lf 5570224147)) (node (lf 1450033) (lf 1035927976699150390) (lf 1450033) (lf 1450033)) (node (lf 1974481) (lf 1103490773510832196) (lf 1974481) (lf 1974481)) (lf 2007253)) (node (node (lf 85232590957989897410068490) (lf 1117018060974129252) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416639127) (lf 1116998268757917760) (lf 12416639127) (lf 12416639127)) (node (lf 423388398255423514) (lf 130854232637448) (lf 423388398255423514) (lf 423388398255423514)) (lf 3244315))) (node (node (node (lf 1335431) (lf 1116978478555529244) (lf 1335431) (lf 1335431)) (node (lf 12013838499) (lf 8412535047308448284716) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 9150621013826612281444) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 828753601236353050) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253969) (lf 1008906381418037302) (lf 253969) (lf 253969)) (node (lf 129205167022243) (lf 1035926877187522612) (lf 129205167022243) (lf 129205167022243)) (node (lf 129207314800843) (lf 1103500666699710496) (lf 129207314800843) (lf 129207314800843)) (lf 16175194343)) (node (node (lf 46732801122309) (lf 1117009263874179083) (lf 46732801122309) (lf 46732801122309)) (node (lf 16174686381) (lf 8855473083357955145782) (lf 16174686381) (lf 16174686381)) (node (lf 14295916691) (lf 134704670769240) (lf 14295916691) (lf 14295916691)) (lf 66528440295513)) (node (node (lf 15944730714125) (lf 1117024658312331376) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622839) (lf 1053958868151484500) (lf 16711622839) (lf 16711622839)) (node (lf 15101321435) (lf 7969660049559096819724) (lf 15101321435) (lf 15101321435)) (lf 3162411))) (node (node (node (lf 4630618117) (lf 1026915279751708683) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565667) (lf 1035922479141011500) (lf 125905692565667) (lf 125905692565667)) (node (lf 1614019) (lf 134703462531080) (lf 1614019) (lf 1614019)) (node (lf 62129454243941) (lf 891813892027105312) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1302667) (lf 1008908580441292858) (lf 1302667) (lf 1302667)) (node (lf 97318390292621) (lf 8855464075059188760628) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 1103490771497566246) (lf 5436465227) (lf 5436465227)) (lf 62129454063665)) (node (node (lf 117108525670533) (lf 136348502523990) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959840787) (lf 1008908577555529786) (lf 3959840787) (lf 3959840787)) (node (lf 1098995421161226388) (lf 101165136265224) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1958111)) (node (node (lf 846763051944411276) (lf 819740899860201500) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685107371) (lf 9150611997831264501844) (lf 12685107371) (lf 12685107371)) (node (lf 123710025179297) (lf 7453205258689818394636) (lf 123710025179297) (lf 123710025179297)) (lf 3260743))) (node (node (node (lf 1368199) (lf 954862086377865268) (lf 1368199) (lf 1368199)) (node (lf 11745419427) (lf 9150666019036560490540) (lf 11745419427) (lf 11745419427)) (node (lf 56630687883331) (lf 1103496267310956556) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407411962059) (lf 8781442903887011250214) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5435957257) (lf 1008911876090232843) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 864791189785149494) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 1103489672657010736) (lf 16040714443) (lf 16040714443)) (lf 811059)) (node (node (lf 14564139159) (lf 1026943869671735392) (lf 14564139159) (lf 14564139159)) (node (lf 3557064724) (lf 9150611983537613340730) (lf 3557064724) (lf 3557064724)) (node (lf 66526963769429) (lf 999890383049900040) (lf 66526963769429) (lf 66526963769429)) (lf 3195149)) (node (node (lf 1302679) (lf 9150539909450900865052) (lf 1302679) (lf 1302679)) (node (lf 12685058205) (lf 1117015860944044118) (lf 12685058205) (lf 12685058205)) (node (lf 15772459235) (lf 5903633724897170210836) (lf 15772459235) (lf 15772459235)) (lf 3228009)))) (node (node (node (node (lf 548875) (lf 954848892238331932) (lf 548875) (lf 548875)) (node (lf 12953329809) (lf 9150620974244193681436) (lf 12953329809) (lf 12953329809)) (node (lf 12953559201) (lf 9150639022727563657306) (lf 12953559201) (lf 12953559201)) (node (lf 130307497435301) (lf 8781442895090918227990) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 9887580933094851559428) (lf 837769590141796363) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 58827831877675) (lf 8855301945472603127860) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 1103469879971020826) (lf 1663051) (lf 1663051)) (lf 62129856929895)) (node (node (lf 14161191059) (lf 1008922873824018516) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446957) (lf 8412697182392592056374) (lf 62126769446957) (lf 62126769446957)) (node (lf 16174948497) (lf 1103496271203270726) (lf 16174948497) (lf 16174948497)) (lf 8121147479)) (node (node (lf 120407060603027) (lf 1053968765970890854) (lf 120407060603027) (lf 120407060603027)) (node (lf 12282290327) (lf 9150593972437638709312) (lf 12282290327) (lf 12282290327)) (node (lf 122060489244874) (lf 5534689831825006821388) (lf 122060489244874) (lf 122060489244874)) (lf 3244321))) (node (node (node (lf 1597579) (lf 819749693805658123) (lf 1597579) (lf 1597579)) (node (lf 15235080355) (lf 9150422824656682041388) (lf 15235080355) (lf 15235080355)) (node (lf 13624729795) (lf 9150666050922397696102) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526567) (lf 7305676349792728727578) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385035) (lf 1053942377691824182) (lf 385035) (lf 385035)) (node (lf 8633913990596238000266) (lf 8412697181293080428596) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027415693) (lf 1103478676735262756) (lf 14027415693) (lf 14027415693)) (lf 16175194287)) (node (node (lf 12147925139) (lf 123154362794070) (lf 12147925139) (lf 12147925139)) (node (lf 12953460881) (lf 9150666024534118629430) (lf 12953460881) (lf 12953460881)) (node (lf 1744981) (lf 666609712007053320) (lf 1744981) (lf 1744981)) (lf 8121024600)) (node (node (lf 15944663597068) (lf 8633850931400998748188) (lf 15944663597068) (lf 15944663597068)) (node (lf 16711622837) (lf 8486484175180238897236) (lf 16711622837) (lf 16711622837)) (node (lf 14967070879) (lf 5903633720499123699724) (lf 14967070879) (lf 14967070879)) (lf 3309867))) (node (node (node (lf 11074117765) (lf 1080958476085461003) (lf 11074117765) (lf 11074117765)) (node (lf 12148056197) (lf 8412697176895033917484) (lf 12148056197) (lf 12148056197)) (node (lf 15369543875) (lf 134705073340424) (lf 15369543875) (lf 15369543875)) (node (lf 1621357445551800420) (lf 7969876233336327274528) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1433735) (lf 1035930178205564986) (lf 1433735) (lf 1433735)) (node (lf 103915728511141) (lf 9150620987438333214772) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302214727) (lf 134701315325990) (lf 5302214727) (lf 5302214727)) (lf 62129386946608)) (node (node (lf 1237015) (lf 1026940568519524359) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 1080966172667199546) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 765696601867108360) (lf 52232775720983) (lf 52232775720983)) (lf 3195139)) (node (node (lf 2214846487) (lf 8855256896282189807644) (lf 2214846487) (lf 2214846487)) (node (lf 12550824107) (lf 8855491114249139077204) (lf 12550824107) (lf 12550824107)) (node (lf 123709958062240) (lf 8781370831999322030092) (lf 123709958062240) (lf 123709958062240)) (lf 3195211))) (node (node (node (lf 1188959098322862084) (lf 1008905281906409524) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15503581351) (lf 8264961099116549947444) (lf 15503581351) (lf 15503581351)) (node (lf 12027736550504854511622) (lf 1103469879568367636) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1071986469458690250) (lf 101166479114282) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10805715085) (lf 1035933476472012864) (lf 10805715085) (lf 10805715085)) (node (lf 7449468971) (lf 9150449851752004452406) (lf 7449468971) (lf 7449468971)) (node (lf 8781650092566125297862) (lf 1103500667773452336) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2007267)) (node (node (lf 14564139169) (lf 1053965467436007520) (lf 14564139169) (lf 14564139169)) (node (lf 9002857885867424759972) (lf 9150666026733141884986) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711885013) (lf 891806189405683720) (lf 16711885013) (lf 16711885013)) (lf 3244303)) (node (node (lf 53330676293663) (lf 1053928081825906716) (lf 53330676293663) (lf 53330676293663)) (node (lf 1581243) (lf 1117018059967332438) (lf 1581243) (lf 1581243)) (node (lf 15504007363) (lf 7969687075554907602964) (lf 15504007363) (lf 15504007363)) (lf 3244399)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008892087766876188) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8265006124671624773776) (lf 7822230229749414133804) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115557105825) (lf 8855464099248444571744) (lf 106115557105825) (lf 106115557105825)) (node (lf 9003074083391570215076) (lf 6272613645666841002010) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10537279629) (lf 954863185621057590) (lf 10537279629) (lf 10537279629)) (node (lf 102816082665643) (lf 8412670159695316156468) (lf 102816082665643) (lf 102816082665643)) (node (lf 12175328519692063694858) (lf 1103503964831989786) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 13503521126143666995246)) (node (node (lf 12013756563) (lf 1026937272333533268) (lf 12013756563) (lf 12013756563)) (node (lf 11216124835161333678096) (lf 8486511180285328752694) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132506252353681) (lf 1103496271471706186) (lf 132506252353681) (lf 132506252353681)) (lf 7986667575)) (node (node (lf 120409073868947) (lf 1117019159478976523) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288719541) (lf 8634112159970596012096) (lf 106115288719541) (lf 106115288719541)) (node (lf 999919527894007962) (lf 6124985642184786214924) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227941))) (node (node (node (lf 7158066364012550996100) (lf 864785695515344940) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 8265096202707324796972) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 134700240912392) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 765696606027989018) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647199) (lf 1116992772206690358) (lf 647199) (lf 647199)) (node (lf 26941055131661) (lf 9150566944242804670516) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027366541) (lf 1103496268921569316) (lf 14027366541) (lf 14027366541)) (lf 16040943791)) (node (node (lf 117110136283283) (lf 125353654517846) (lf 117110136283283) (lf 117110136283283)) (node (lf 8855301943827497320592) (lf 954865381355978810) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48933972254741) (lf 765688905285599240) (lf 48933972254741) (lf 48933972254741)) (lf 1121531563521802424)) (node (node (lf 86322065875085) (lf 8264952078723155656732) (lf 86322065875085) (lf 86322065875085)) (node (lf 2039993) (lf 8412724220483030745172) (lf 2039993) (lf 2039993)) (node (lf 53332690018337) (lf 5903651734897633214476) (lf 53332690018337) (lf 53332690018337)) (lf 3309873))) (node (node (node (lf 13221798021) (lf 1116987274916986924) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565637) (lf 8412724198492798189612) (lf 125905692565637) (lf 125905692565637)) (node (lf 1613957) (lf 1103466580496564236) (lf 1613957) (lf 1613957)) (node (lf 1925227) (lf 7674755349754201849888) (lf 1925227) (lf 1925227))) (node (node (lf 1695919) (lf 1116994971229945914) (lf 1695919) (lf 1695919)) (node (lf 130303739076749) (lf 7822257256844736544822) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 1103489672254357546) (lf 7449731143) (lf 7449731143)) (lf 132507124990128)) (node (node (lf 10256777031044682629126) (lf 1053962168901124186) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550824099) (lf 8855419042361449857082) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 101165807435784) (lf 52232641372183) (lf 52232641372183)) (lf 3318163)) (node (node (lf 6375596055) (lf 9150422815860589019164) (lf 6375596055) (lf 6375596055)) (node (lf 12953559227) (lf 1026940568519524438) (lf 12953559227) (lf 12953559227)) (node (lf 1859683) (lf 828755799320117260) (lf 1859683) (lf 1859683)) (lf 3244369))) (node (node (node (lf 106507) (lf 1035926879402246196) (lf 106507) (lf 106507)) (node (lf 12416508069) (lf 8855256909476329340980) (lf 12416508069) (lf 12416508069)) (node (lf 15503843527) (lf 134702523645972) (lf 15503843527) (lf 15503843527)) (node (lf 1071985919098699946) (lf 7969930285327948841008) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14027071633) (lf 1053947873035026443) (lf 14027071633) (lf 14027071633)) (node (lf 1450159) (lf 8412670160794827784246) (lf 1450159) (lf 1450159)) (node (lf 12396716473473078771728) (lf 134703329247300) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2023635)) (node (node (lf 118759605059732) (lf 1117015860944044043) (lf 118759605059732) (lf 118759605059732)) (node (lf 9002857885867424645268) (lf 8486457142587358347328) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1843417) (lf 999895880608120840) (lf 1843417) (lf 1843417)) (lf 3195157)) (node (node (lf 10625612834976808796176) (lf 8634058096983858167836) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1532087) (lf 1080992560946430038) (lf 1532087) (lf 1532087)) (node (lf 8634112179769926238370) (lf 7453205263087864905748) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 1035913685531148316) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 9150395803058917769260) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 9150621011627589025888) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 7969714100451206758426) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 11610988677) (lf 100064886964278) (lf 11610988677) (lf 11610988677)) (node (lf 129205167038635) (lf 9150539922645040398388) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772278987) (lf 1103478676466827296) (lf 15772278987) (lf 15772278987)) (lf 132507192090855)) (node (node (lf 29139004465171) (lf 1035944471856726100) (lf 29139004465171) (lf 29139004465171)) (node (lf 16174686383) (lf 8486529194683838267446) (lf 16174686383) (lf 16174686383)) (node (lf 6107619411) (lf 1103503968455868496) (lf 6107619411) (lf 6107619411)) (lf 2023655)) (node (node (lf 8043618172539877081226) (lf 1117021358502264843) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526455) (lf 9150666030031676768320) (lf 12953526455) (lf 12953526455)) (node (lf 53332690001951) (lf 7231790286609372577804) (lf 53332690001951) (lf 53332690001951)) (lf 3227943))) (node (node (node (lf 2483101701) (lf 94567328825388) (lf 2483101701) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 9150539918246993887276) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042021381) (lf 134701583253512) (lf 55531042021381) (lf 55531042021381)) (node (lf 1071983720075411622) (lf 7453376403172240179226) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1187975) (lf 864793387331960843) (lf 1187975) (lf 1187975)) (node (lf 26391299309580) (lf 8855446060660679245876) (lf 26391299309580) (lf 26391299309580)) (node (lf 129756332376204) (lf 1103512761596231716) (lf 129756332376204) (lf 129756332376204)) (lf 1974385)) (node (node (lf 12147925125) (lf 128652189450326) (lf 12147925125) (lf 12147925125)) (node (lf 3557187619) (lf 8486457139288823463994) (lf 3557187619) (lf 3557187619)) (node (lf 48384216432660) (lf 1071933684510195720) (lf 48384216432660) (lf 48384216432660)) (lf 16376496316)) (node (node (lf 103914654638221) (lf 8855247889082935050268) (lf 103914654638221) (lf 103914654638221)) (node (lf 3959832602) (lf 9150593983432754987092) (lf 3959832602) (lf 3959832602)) (node (lf 53332622901280) (lf 7969687071156861091852) (lf 53332622901280) (lf 53332622901280)) (lf 3227973))) (node (node (node (lf 188423) (lf 837768496066019380) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 8634112148975479734316) (lf 56628540203047) (lf 56628540203047)) (node (lf 15369674949) (lf 1103478675124649996) (lf 15369674949) (lf 15369674949)) (node (lf 60480320978986) (lf 7453250307880231714852) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 2214731789) (lf 954868679756480523) (lf 2214731789) (lf 2214731789)) (node (lf 8707709976289488486540) (lf 8412553067204515938358) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966989007) (lf 1103503965905731626) (lf 14966989007) (lf 14966989007)) (lf 974947)) (node (node (lf 10805764245) (lf 1117012562409111563) (lf 10805764245) (lf 10805764245)) (node (lf 29140480991253) (lf 8634085135074296856634) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777753) (lf 1071946878649925640) (lf 1777753) (lf 1777753)) (lf 3260681)) (node (node (lf 14966595743) (lf 8412670146501176623132) (lf 14966595743) (lf 14966595743)) (node (lf 12953559221) (lf 1026943867054456918) (lf 12953559221) (lf 12953559221)) (node (lf 7181492323) (lf 8781442889593360089100) (lf 7181492323) (lf 7181492323)) (lf 3211615))) (node (node (node (lf 1155211) (lf 1053941275965161483) (lf 1155211) (lf 1155211)) (node (lf 101166882275492) (lf 8633913994989921583156) (lf 101166882275492) (lf 101166882275492)) (node (lf 14564335815) (lf 134700107366420) (lf 14564335815) (lf 14564335815)) (node (lf 15906726061) (lf 111063023288394) (lf 15906726061) (lf 15906726061))) (node (node (lf 1543675923) (lf 1116998268757737479) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 9150539923744552026166) (lf 16040452267) (lf 16040452267)) (node (lf 16174948559) (lf 134704671424600) (lf 16174948559) (lf 16174948559)) (lf 1728691)) (node (node (lf 50029859676187) (lf 1053967664244621323) (lf 50029859676187) (lf 50029859676187)) (node (lf 64874877435942) (lf 1008911876090413120) (lf 64874877435942) (lf 64874877435942)) (node (lf 52232909840411) (lf 114361557975048) (lf 52232909840411) (lf 52232909840411)) (lf 3293463)) (node (node (lf 123705863954589) (lf 8486511165991677591580) (lf 123705863954589) (lf 123705863954589)) (node (lf 1499295) (lf 8855446081551400173658) (lf 1499295) (lf 1499295)) (node (lf 55531981545509) (lf 8781370836397368541204) (lf 55531981545509) (lf 55531981545509)) (lf 9328836615))))))
set_option maxRecDepth 524288 in
private def p31820 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fdc3f347978fee1e5a3f6c7f91edd1d2e3fc874a8fd71fe43f647cd8ff21f323ddc7bb0fe91fa63dd87ea8fc71eec3f147db8f761f6a3f0c7e10fe51f763f087e88f331f843cc47bd8fe21f723c8c7f10f211d3e3fd874e8f2b1fec3de47558ff61e5200bc755002d1d463a880168e9f1d3c00b474b8e96005a035c0e300ba01aa78cc0611e313cbe082805f1e5d3bce1ec8ef29dcb020c7724ee781063b9a164c0830591184e382861286e71c241b943758e120dd2750c0671d4109ce03382728563020c15842a981060aa2155c08305550ab604182ac9d53020c75442af81060aba2a2c7070a890576032815c814701fc05146118e0a184230cc7050c31185638286148c2f1c1430b45498e0e15222a1c7070a85151e383854686e31c241b843778e120dda1b7c70906dd1cd638187349d3b020474e419b8102066a0ccc08103313b2e3848eca9d1f019c7474fb1860a3d427d7c7150dd53eb6343873e80d73d8c03540738b7601ca7d5c5f3006d37de34582da9b8f371c0d281a31b45371e6e381a71bed3af634584ba8f5b172475e447980d211e23c4c7ad0f111f4e3dd87d29f53141c25d47838ff21e0a7d3c07701c20aec022808c9f4b03fc0aa4fa3867a1baa755c1db01b11dc60418eaa84c7018413140bb8ee202ea7d0c5770ba93e7e07c84dd01b13e7607c8f9b89be03627ccc31d01b13e5e18f80d89f2b1b1427a4f9381b203c407a81c89f231f043ac4f8f8f0a1f0a7c6c05d00d53e2e3ac8f689ee3108c7b84f359e6a02ea78cc2ed1e313e2607c8f3a9f0f189437547cf8ff61f3a79dc08305e603623b5c05d00df02ec3b587f90eb201bc0038f1c865b0cb406c406d80ba01b23e2c0bb1e76055a3b7c0bb0ed61dbc3fc87f70eb21f14036c06d08d512a604284a89f0b019c17a80d880e701cc3c781fa9f071c5c3754f81807602427bfc75d0f553df607284cf0ea53dee263805d084611b27bcc05d08d93dde07284d50c461d4a3eac7d509e93dd607886dc80db002403647758eea02ea7b9c05d02ad3dc632c84989d6b16e475a475380ba1d4a7b7c76b0175154e2a986ea9e3b3c741314f6780ba3d9a7b6c75d0f693dae0718f6980ba01ca7b3c03f00d53d6607182e90f453d0e02e8f129e5701747ac47a380ba3d0c3f087a304c200440038f2a9e8701743b0877f1e853cd679a82648f43005c05d87a10e9d1ebe3f087ae8f7f1fdc3df47cb8f761f2a3b6c76d01753ad605d84f71d6a1daa7b2c2f90da93d8e3c781f69ec3017406e808d00da3d7e3ae87689ebb147c2cd8582852301ec14847ad8fe21eb27a3c07f01e20b447a347738ee602ea7adc33d06c53d66020806e9eaf19243954f5588323c460778f108eef1ddc3fd875a9ea70cf41df4f5189c203627a7c33d06c11e9e3fc87a69e9b07ac06c479f8fee1e7a3c7c78f0ebb1fdc3ae4f4180be02ec79d81588f531ea47a083148ecf1fec3b34f159e2a0c527a3c04f01453ce63fd87a89e6b3ce43cf479b80c23d1a3abc1cd034a02ec047876b0ff21d923a6c79b0f461d343ab87590f923cd27a5c76f01751d4e05d876b0ede1d343a987590f8a3cd679a806e9e931fdc3e24f47843e098a7a2c4230aae11c27a1c06b000a05527a0c7fb0f653cfe0428f3d89b6036279bcf3701751dee3fb877a9e771dec79cc7f70edd3cde3b88ecd02a91ede3ab87b69e6b00242364f1180fe06ec78847798ff21de2799c05f007e038c789c06b01763c4c3ac4f318fe21e22793cf270f353cbe0e981549e5b1fe43cd47858ff61e123e0c7f90f811e863fd876c833b02040ce477d8efa1fc43d04f2b82aa01ac794c7791e4f1fe43ac478d8f1a3c963fd87769e37020c78d4ec5810a3b12791c7570f453c862ed865c9e3f03ac0fb4f1d8f4602ec3ab87729e370bf4156419f8102067a78cc21f04c1067e088819e9e2f0c4c78ac0bb0f623c4e3fc876a9e2301340514f0f8102067a117c70708a6150a116c22d045e1c02775c3e31dd53c3638c87338e060ed43994f0b812e130a784c43b09853c1e0c081aa9dff1c2477f4f05860e1012781c5650e593c0628d853a9dff0d241b84efd8e061cca39bc703074e1cda77dcec7006d3be60a781729deb0f6477a4ef783e6101a77ac3ad1de71c1c1a5814306e13bc628786d88e631c0c3984321866a0c8406c4eef806200cc2fb4eed812e082c0e24eeb8412025c0e24ee98dde3ab2773c2fd05513b9617d82aa9dc71a1c22f84ba9dc319f425284ba9dbf1c142a14edd8a3614e2113c227044a0f5276dc3d50106089417e82aa8593089416482a89db30214271842f09513b5e38483a907be0dba000c00700020ba41318ed5862a1e6c3fc87b09da70f6c1ea4ed187c21cfa767c7c71d9b1fc43be4ecb87b20d2c1b74ec98196034401b4ec7844e08a43804ec589ca12a2761c6d50dba0be4760c4ed01b13afe087852c9d7b137c75dc1df0b613ae605f80cd042d3ade07a83369d6b1fe43ea4eb38d161bc4758c3e90e7d3abe3788ead87c61cfa755c2ff05593aa611582a89d4f1bc4752c68b0e7d3a8e37f86f7074609c41ca4ea18c6e3a3a74fc5010a26036274ec11903353a6e74d8bbd0ac62f9274dc5650ace2ea274cc7110e593a5e2928527006d3a563968e938dc60d82748c34307793a3e11582fb04e53a362cd8e8b8a3e1602744c30f0579) (ReplayFast.packedGroup 6 0x42fe0f090bd8222057285dc34907ce0dc285cc1e307a60bf420050b787a63b9a85ac0a1039142ce28d85610a7542c62ec86eaa15f176430250ad86461062855c13b06e142a6124836ea14f050c1d58370a14b042c0cc50a388aa1842850c43b0a71427e37d8610a13b10ec29f509b8a4608ba84cc5230a85425e33c873ea12b01dc03d909384760b02848c6810db9423e2918544a11b0d2c1ea508b8a46151a844c07700f624ea843c191038d42161288372a1070cc436b50818ace1cb283fc4590a9141f607a85cd03be3b0a83dc5110ba941e61ef873ea0ef0d241b9507588be185a839c29f1da541c62cc8590a0df157c2e6506d8c9a1caa835c5630a754176252858ea0af12842c7496b832216424a9c4591dbd24761988418919b14ec370872c90f31b7c301481d8bd617a401b432d8a46163a18dc31b065920062b18e988b0f0f6c39f41ad919a21e44b58587035a1bdc3a486ad0d5e200403a850b0ba2077410880d8835b01e403e9057123a40fc4a981ad103a21e44b5858700f201ec2c8819120b941a635786ad01b2082c28b85d0835b233443c896b0a1606b2833c6af01b106b643c896b0b0e01e403b81aca0bf1c3c396420b841607fc06c5057919a21e44b585870a1641462b685cca093157c3964997827a151249dc30f057d161e03c807d0b32169c4a9893b0a3e161a466c997119a254a822c125035d06b62e881ed035926361e4873e92f7158c39648cd90f225ac2d3897b0b1e16444c687490dda23324c6c87912d6169c4bd858f094a263403e807b19231a34330497b90f225ac2d386f70e920c144bd84a5093a1af24bdc87912d6169c37b87490d1a200403a807d00f6164c4bd8661131925ee37b81e30e920c14378867d0d6a1cfc06c83c90a1a405c10585d0919b12944c6807d00f6198c82786e712f61a1c39f9045079223324cbc07900fa161428f893a91e30a7c3384879a0a2200403c807700f6417c4a9905711e221e446690490e7e1bc43838703123a265c2b39047103a064462b85911922324c64a85af0b5a0bf481c906582da070a831c5e70c2521e6831873f00f201ec1e19047067a20741f38878a0af414403c807b07de2334831873f07be415a831c07900f61c2482b50618c9a1ca282fd05120be207403c807d20c21cfc383903f1239418603c807d0b0a01e403d86e90786411c46683d711e1417e828807900fa40fc48e87070e7e01e403d83dd20bb0f04466505b8d421b5282cc32b0db1415e43c9055867a0f0a829c2250555414633e8687131a25ec827c07d00f6410a826c3a906ed412e385872ca08f01e403b9046a09301e403b83dd103a411e0f981aca08b01e403d83c2a087176c331504189ce1af281fc51d0b0940f603087c91e923c8c7a5800d04c540ee03e84d30fd940e603f80ef01b140de77583e301b201fc0e250358e7a12ea819c4a90852130a7f7c0f71fdd40c62119024a03b13a40ec901d0b16082c2d84f9b83be03dc7cd502f80be155c7a28ecf02b140b6020902b81ca3e32814c5ed0cdd40660709018a04f0104812c46d20473e447c6502185f21b4427086bca03f1a2c260501d8b163a72763c7011d8e00dc2f48258a037042c0ec81b30331406602380909fb319ec7ec50178332067408c858ea02b0ad410e87a89f571d647c646338bea3eaa316c62d0c661c02809c2f7066d12d63908748886710cc2188700882f12d420b501187ce0dba807c799002d4036311807120173c9c1314417882e1cfa804c6ad0e91401e2cd81f8a00b0d241b7500380ca079c06c50019f1a3d7c0474fff8cfa19d27fec6b50e913fee2f386109ff30fa40e34ff78cf23fd635086729fe716cc2d84eab80ca3aaa369c6d30e7d3f4e06e8fd29fe315f40c34fef8b92085a7f6c1eb08013fae341873e9fd30fa434282e09fcf0bdc0f58f9c9d8307ac7604797843a0a4c3cb823e9fcb17b433a4fe3883a11aa7f0c6a301b13f7e084815c9f63079c0328fb087270e4c1c687009fbb13a423c4fdb85d2188436186989d830c147604fd98bce19d27ebc6790ce93f561bc84009fa700ec7c642d7867a0ef216ac2d705aa1cfa7e8c343077d3b5617486210d863b541314fcf8aae05623eac7ed0fa93f360f585b09f973efc2004fc98cea179c2fa82589f8f109c23c4fc5877210027e1cf271e313f063ae8f8c9f7f0c143a44fbd89ba11e27ddc67f05b53ee628886dc9f6f0c1416ec4eb01b10b6616e873d05b13ed628386dc8f530b9c3d482929f6706fc0514fa58cfa1cfa7cfc7791e5d3e061dc8f7f880610027bec75d1ed13de633f82de9eef3dfc7c6442d885a10ac3804f739f1a3ca47974f3586760d823cbc7970f5501ce02e80729e3b018478e475780c23cd206fc0df0ead3dc603e8f7c9edf0ba47bb474d80c61d32799c1cf1e653d8603e8f709e8b13447a24f5980ee3d823fdc1cf1f491fe60348f9e8fef073c7b947f5839e3d623f9c4c91ef11fc603b8f8080e30174038418380f2060a130c06104c1024603b8090852701ec149418580f206120c3c079030d11b6031846c811b01dc046449580fa1252235c06308d511c6031847088df018c237426580c209920acc05f02b1055e02f815682ab017c0aa449380fa124a24bc07d092d023e03b808e812701dc049429580f60a5224cc07d09311d463fb87508fcf)) (q (ReplayFast.packedGroup 6 0x4540ae4215842a14342e851138392042c7874eed8e1a1c3c388870b16162fcc7768bdb0b4e1d241fb868d0d622d3c5fb86e30dbe0efc32e817d091e164a776c70d0e1e2fcc3888b0b0dc61b841fe83ff07ee2d3c88985990b521d1c77685ed077a1604144848f0ced3bb64a1894101b22d3c7768bf6a227250c4a0870b0e921ae4358911301b145ae286820b0ba1444e5fb86e31ddb4404524868b0a1a2fdc2be8eed2226292404c9169a06612fa776c50d0afa05f40c089f1012e40cc77651678302444a8b2c48f0cb9458e0c08582a2c31c64398515f87ae1cfa8aec6a722b71c7c3a451598e1a1ca27dec4891f7a12328abc6e706c945562ed8602a2a70e6c85d51518c9a453e30286df0e5545360ee90d0a2971b9429a8606a28f129426051458bca18428a0c5d90c0544e634790798bbe1972805c3e90d16028416f4eed8a1a025c776873d097d3f96225845d006d39c61d681769c4315b48474deb810a020c7f2496f8a321baa453c08900fe020c191824905b122461248376811701fc0408205038102260448f0d11b6022c46988a71121231e325872a914f1c4445388c70e5a159446148af88b21222453c08511861cac396864d0ac6232c46085051dc520d68058f8c811700b4064808b0e6a09ca045c33107660224448827f046e022c1288f3510bd022e1d980891e1a236c41a808b119e1cd635386832105022e465833100fe020c3248e6f1bca0adc738408981160d0c0448f0d0e6a021403f88a7134219f422984c0914f440442b480b84760af239ac0891e1a215c045834312521cd440591011341227e38a85df0dd5202e04280830cfa19d42eb85ed0dd61c544cc47fd911a04944154735810a020428c851d0b2a2582307cff51341124604280810b250d1638c8efc81170ecc04280810116229c1a288a12236226444f84910b32164a248c07f0102158428d85bf03da14ec08e81c11016068c6f5434580fe02041a29144868f0474859434583024504453408b811222ec1d9808b2242202c0c087031c4220c2045c3b3010a020445085950dee15e439a40898766441489c860f228625bc40588a720f202246f988a0811322640c0851d207e160c26881810ffa01fc03a80830102449445a9149115e0a3c2488db91c0a0f0c044808b03ae1b9c1a383450cbe1d3c349876ca0f31c1c88d88a103023886042807f0036020c0408e2d1b760a3c15c88af1c4219f483c8fc892df44e4307914312de451c1a191090c1e25bc88d894d04260ecc882856d02f1451e40b91470e224494343882520da206a8a3c7070e7e0f7c40383430e223d3c1b191270e5a08dc08e881b0abe390e2a286fb0c2525ee109841892df44e430783b32286451c4b7897b12260a3c1a1914d078525ee147834300fe020c1e1897b1bae06941098e4292f71c444bd893092df44e430780850106452c4b78fd912ce449c437870907be3e928a6c1811be6242a8a5c7110e5a157c10985050ba94526042807f2291451e8a3880ea29319f489b51478e2225ec409513f8686444a89ec6810e7d183e03f8081227e44e489e91050766451c8a4860f1036449c40381431d32157c0bb460f8e0e452c40383df214e050c39f86ff06ee183c2a3514b8e223d6c396811d0abe41fa8a4d143228e440c407514780fe02048a2c80b227f0f8c89f514387c601fc040913f840a071289ed13d227e226488d88a1030245067ae889ea27f44f489f8e990aca242289fc34322360efc0c08e990aca24b289ec5671d32159c396870f113d44ee2f686b10ced3fd633c8ff4a27320c41d991050e221cb42af9139108a084c0bc51398aca20fa892c683224944de28284bea26b1c1c39f51338ad6150a898c7110e5544be12682d8a25b0f8403f808306564452895c33b06c544861f1807f01024482894c4d30d361f843b9512784763d3a892c08500fe142c25f51238bb618126f9c0850102169c2c94de9810637a489181a5034e37ca891cde900fe020c6cc81a31b81448610681c4a23f159c466511b810a020488d511d823a0d8a88dc5230b2944662cc8582a21b0f94886511789e21b2288ac68505bd444e14783c29bd301fc04180811b72385c0d48de8a22300ec818c4cf2061443e1a191089feb02140418ff4a21b0924170510b8e220e026f5c07f010238646dd81a91bd544260c083be8fe300ec7c68f5f0fe1441e48585671299441601580c702b9440e2b38e98a15b0f848564e3d8a3a14ea6e5c1a71b9538067008e3d034e378a880c28f077943fe11882330e011d2e030821b0e9543f626984230c4e11c287dc1050f893a1603e84d10fd9394609f83769c9f393c2da85bb1ca1393e74285b91c9d43e60f183d3033143de07a90f583ba0362879c0f503be0362878c2f3058a43be11282a8a1db077417b8415080143ae28e8582a1d3193430450e78bb6181a872d0d101b202041ea50e3861e1012870d02308d5437e2758748a1bb03dc0778da4a1b71324811846ea1b30ad414850158cb24052047c03b011d435e31b82728307074c0828182a1ab0bdc20050d39ebe0232868c08305fa0362867c67d0ce11dde29b87771f19433607f81051b211dde3bb8128a1971d3c3ad47c580be1f12864c057006d431e2f787230e01431619483e10d16430e04c82de85270b9c10e82b50525430626b861f08d9) (ReplayFast.packedGroup 6 0x49ce1449272a4ef07cc2df527581da1f525bcd27516f149a628d9268a4eb410c5ba5273a08649b65578ab91d1a2a92914c7030e7d2cce376873e84af2ccc12b516b85fa45ac8684e838a3641aa5b1d0430cc22d943478b629923159c29f4b33810a128424e80a1166632441f481c7038a16442958e8305c6089402992289d073a0c07a81fd1e753246599849d0942063c0c58c90a3ff47fc0bc4c9181420fa4648926d05c532460428c90a4db3a0c1928f3a9d07009c06782b099230894125922896670644759859084af3a0c59985910df614ac936825719222d04938c28905ad095e25082569e071c3c78142578512021424782571c9d2cce7418b331923123c2c886f7051232443a44b339d0649b4599859084af095c93792298562033c01b4f098ac2496a599cf090de2146459982892452274c092906b24e20b5c5b652718a0a15d42e64b5f824a447a599ced105122ccc4e98ef716bd274e16b89d296bf0b5c5af522985ae2d32599c2d716653c263788519093a3c2475382cd10fa0a2491483ff21a214342e684c30abe4282784ced1151a2aa44de8abd03e63c22937c2250c254186568906115893c262b0873f059a170c2788f090a7149b62c886f10b0d49ae2b1905ea4d30494835526580ae130a4f1cbbb13c63bdc5bc525da0864994928856724ba499e74c89c8a4cb2c945059263824a44aa930cb9d24bf3bdc509525d8ace496e092853a84af118c12b8616a4b3141c22a8486a4af28540928bd2a4ab084c2e85253846e0d9a928d0430cc62edc4fe924f8dce493609283629633305460d8b1917c6492e2ec9240a49304941b35247849a1862922c24d0c251b963728662a4870934171523987660a120d5c1f303553a0e24e808507a648e474152418a36479291fc2ff0dad31be09281f318dd48f611582fb056148ee23f863ea473030c06082b10062066291bc10b029948d60f98b9ea467049429f523183b2085a917c3270db948b66558d2b0b723482692cab920862af22dacd250b6a16ec6544e8385fa43e40f1802501b1393e54b90431535393629d8dfd8dd20d8a6fcc55f1bf216d42dd8e4f0a6e37f26fccdf91d0616dc726522b8cc61b9c2ed83c314f548a653f8e9114e9489e2b385611559489644491e7a3ce1cb2692cca70b723492701c51b113d37e629b8e030b6e37e28bec0e722f901ce0738072a3f3039c8fc52238c9247a2036c0e700d91efe20f87bea443038c0fc50db81ce436a817c1d7205d1576387855ca3db19fc8f640438202010a8e4c0452391473e03091cea2e707548b950f785ee43da7dac6831f693d862678f609e8b018c7a24f5980763d62855c3e72155429e1ef90a6a43f191c85750d78606435a7f7c1df1fdd1fee02f87fa8b1707942c542c985fa0b2290ec13b22a53aa617d8ea8a437013c12c521985560bfc17986daa42f483446452158c4e1d32909c6e50b0948460c88592a41f06442c886ff07a9483603c807b20a9425627682ff01b121ce09e8546909b2134439497f8e1e1ca243fc20d0ba12136343884d00ee01ec34586830cfa211c4c1897f057e0c3c475807900fa01ec33186e707860fbc464484da12a1a2c33e904f109921ce343867d10fe413c43947338e361cca3b7c76f0006003c8704fb381de3eca905c723072a482637e8640a40f179c33d8612a40b03943a652038dfe0e52900cf291f1947fe7ef817a9c3f139c17f866b0d791d36812874c9b97014c0a6455d8ac6146c2ae4dbf9b7e372c70f42d181e20b4419b51fd8bca18ea8fdc3d5058a3b6a2c5c1190b1547e62dd84f6a3ef148c2c851f583ca42928f9c5f1006d3b961158ee4a17b078c1c390bc896b12d420043b187623bf28f8c67d0be6128c33751ef844609ca8f6c29f05b5014602880a2a3d701e408281d30f4147a6386872a921f479c4878565120d479e2b38563125d479619d86eaa2ff189c8bf51e38a3214e28f0c79d04c507ee20281fa85930f1c16451df8e7213028eec3792171476e29687009b7f06a40d18dbea3b30edc4a351d783ae47562ab8156a3a70c3c20551d184f6184a035c1cf00d5473e03d821f0e9d010e02181a7025147363a386d4a3971bec2a351c9857602428e3c681228947163f18780a3870a3c74851c183e6170a8dfc21f1e391e6e176879aa37b019c14051bb87c20b8a8dcc6e306c546de2f28612a32b1c248ca4643904e07cc48040df80f2037a31fc6430dea18fa8dac03b1e2546ce2eb8602a363129433751af8d16028426151ad8436461a8d5c6830da9466638f9198a1f7074c87d4d498a3a14e2429c853111208ec4c34d33a35634cc0d38d48a35706a40d18d30a3530e941a25025802a001c81251a78676227a8cfc5b107ba467a8d2c6810c210e8638e83a11df9468e344873ea04f107481351a19eda0c5285ac3e92169467e0c881c2a33b0c1c140519b8676146c7c1519980d2019c3538642a32f0f6439f519587ce1cfa8c9c06700ca0d241ca51918e32463e1db8efca31b01a4033918b8bca19028c4c713216101b63af87c700d9461e1748f1c8e9b1d3413151858df61bfc11a518393d615944fe5181843645fe1788262a2fb13cc8bdcfc10fad1efe263849308821efc3e851798bda19da2c5c58b1e1d45de051917587ba1cfa8b9c57f030d45c607781b5014545be21b8700a2db))) (q (q (ReplayFast.packedGroup 6 0x123c9364c6f8abe14e25e4c205039117ee2fd86ea9643142c0ffc5d12526274c04284a9206600840778fb322ee45c405186f307aa07fc8b545d383da174a57dc23b1d29095e40c8257064e402a559cab3252a12a2514c5671629289e2af848a940f1bb4377863a939b1be437e863a87931a0c1e449bd97862f2457d92bf17a126362ab8da892431ba41b243c9810a31bc9478ec707f60f244c686af093a02144de892125e126f64c6868d22ba123c4d7cf2120f22f021e4d28f18de021476392af07ee31bc1e48a27137a26bc50392b51399289e4c6868d255e123c8ae8f2110fb41e450243c998de21f424783ef07920fdc51381251451289e09283f716410f264c6868d07ee457483792290792164428c8a271e422e448d38ae8944f0fdc0928f2125ae289a837cf2120dd26363a486f70dda26342c8506f824a41bc976d12b164921f624e808525da21f41fc83fb25e30364977c50f25dd4bb68ae848f25da1c9438c87490d1a4ada977c3330db94ade79092b6a5db0fbc8ae848f150e142c2e6855f07ee4574247929ea57743dc36c529fa53e4aec5644a87950e141c7da86d5060e1a342058f2103e62ae2975c56715750b0e20582c303520d9a974cf3515f54b9e5b28bb6a5cb07cc2054f659eca1b72971d2b31e694b863918394a5bf08dc309509d8abe42728f1c43b23c53b1e22a85070c221bf492c80691d8d4a662f2872325313b1e38284550986184430c86fb0dea013c76352dd86623ed2957c3dd03224aba95dc5db2576197253dc09714f528a696d912b14514b6e11d9248a5b3142c2e852d7824a0d9c1b186e70cc64b5615a8404a5a742cc5f7506f824a41bc96752d186ce0d8c37486e30a7a1804395506f919a142c83752cf824a23342b392cda2562c52965c1ed08154b2628585cc9f2f0ccc7cb52c78a0e1b52962c56315454b0e38c8748a58308ec1b052bf8e2a3d5a95ec53306c54aee34686d48aeb15d43984a27a256289a95cc56316094ade5618ac90bbe1c643a4868d0cb94ad611d8f34a41f0f74907516f886a45ba959c237236d4ac628886d4a55f1644956c6f10e7d4aae27380d894ff29fc15552a98aca276a953c33b1bfd4a9618382daa547159c94ec70d0e592a1e5488a8715122a2c2b3929ca54344ac58e529f9d3229c4539929d8c92456294dc4db0b994a661388640a52f04946fe529589b64a4e27386d49bff08dc1b04df19be237fc0d28daca523136c27386d8a51f14ac0cb8590964344ac590527f8ac627aa928c08705c548de27886dca44b08dc3044dfd9bfa14f25b1cb631831430e09288cc98df0f6c12b920f103125b612682da90330fec40c49178ac627a243bc68d1e4120661ed825710320f543798586903320640cd803324fe12a240cd25107b648a424e8257010a123c1fd915d07f2161c1f786f10dda16443a4868d2186006491b88190a1620862bb85cc90333ae443b88211e42245c4b1881918de23a2410ceb91042248447a8c6f12d921de432888910ee1c3491250c38636430c06c527d83e6418239bc71d0e6d2d5625484db098519862b28e98896b15c4117425784ae12d45aa8660a4df04747ad4661a4fa0fa4330523f8ace1cba5aac4b504ae2d52915c5630ace2f7a909c33b06c92d561f48b550cc146be3269130a07f142406c46cf89e21b3a4e9c02913a5393e0f6840697630c1c2054b658aca2e8a5b1c56117dd2d5614b80a107d2021427384a9005210a48d783d3038a03dc5a6c1fd01b12d06138863e94f7080c0e249d381a212a24dcc43709511b9621d91ae8cc31cfc3768748896b095c37284b51372274c93e923d1db20a242478a7b20862d0472786610cc61a3c2eb8d2516c606045024b41978a282481f8b6493ef146c5ed49d3a4fa48f476c8289091e29ec8218c070cc2198c34785d71a4a300a4dcc2570dca26e44fb8b410512274a5a0d28f05122d545a08b6d0a3a049429d8563169927de12b86e513ee26e25aac18120a927de5aa89f7176241660928f5a896b49f417e82b1006a12a406a84ff20b212d2727d2130cc526e612b86e514f626e2692c71f0c8929ee53d82b101ae12a4559c4371a4929fe179923e94f708cc93749b98512123c7278a7f208648ac53d8aaf030226e253fca7f156626f481fc181207d4a3e38c874924fb0bf427382b1006a12a2372d2510dc949ee2b18be2a4e7192c8ac514588aa451292ece99139d49461ed87050e7d41862cd85be9a4b10a430846e5a4fa49ec12b86e496f314142e646e587b61b9439f86ed07f61d2427384a91a4a10a4286809909852c662b38a758c9a1cba4f1d1b90e551b96144848f07de278c53a86e516f249448218ef713bd1b9653a89e307ee0a2424786e524b929d693989e387de278c1f7848f05120fdc53a83fb1632139c2548d250852026428484c29633456c3a4870b20c22c62930c5d923c9418684092609a4b12a401490d094eb2b4c6928e4f14ea159c3889060a4fb095c93e528d8a3a496a945c455248d4a260f981b0a50f17643238602a4870c8c92152858bb23ebe19d8faea50709cc141527d8e061c643a484e7095210d421b927ca4f749fc93d52818e32402293fc4e709fe0c9c36d527b864e49ea93ec71924f949ee12b927aa4fb0f3c380527b895200a414b808524f20fec06c5273891e49ca93cc50f0db9) (ReplayFast.packedGroup 6 0x4de6282848aa55f191c34792aea6ef3a645825375887612225b2d22b16c94dce08e8544a6e3157c74c51f38bde47ca7d4c68308a63ea2991c5f1264537e66fc8036a59f10ec967536f9d2e4db62268546a6d746442b2922715254da62b2856714654d9e1d18282a6cb3cd45165363a61e0d1a9b0c243049e00da9afc72304e217bc23a8640a6bb123c2c0519d876624722ffc68309850d1e2ff92bb233a0d1c9accbb724d62f7a9aac70f0e222c128cec3ef068e4aec2ff919d07ee159c99cce9920be2c128cecb7526722a5c8ce83f715ed4676388833b1e6a08dc53dc37f080a096c8ce43478bfe464495d8bc707de4aec8c883471592306452e8c2914f6302428e8b951316261c1fb8b2521c60cec615889f184e1a0c9934a7b972a0f740c88bef14f642ca1a3d2bb232230641ee834718122fbc1a590b31eba04740be8edb06e90d1e1a583dd03223b6c5f7834706e94d2e2b38e951a921804397532d8d064d72993c6a722ba1b5c7f386d4a61b1b7c30244ef8d7213ba957d1230d960ad49a446618d1a197a2ffd3390bfe1984957930d07ee49ac52192b516054c3699c85ff0cc24c9c957d19118462f9c56092af07ee2c72957c51b0bb64d4a330c3f726a917fe33085ff0ace4abc74a823b1d3249ac1fb8a22a55f4ce433085ff07ee4c3253dc11d1c9e070a2ffc661267246441ee8a7b265a17fc2b08bf9149608ec87392818a6e0d9a2ffd19107ba4cb41fb8ec7255e35242ed85ff25014abe763851d0a7604749578f3526a608ec52552af961a4d642cd817d255e16fa996caad156e489c2cd85bf21d642cc0f68f0b82fa4cb253dc661267246441fb935f1e16464499c866126be0fdc2ed8a7b0476292c8cd8a2c94f746440c883f71e6a22ec45b8a7b0dfe4d2c2ca535f87ee29e45568ad30e2e146c2ed86eb067229ea9aec6a7258d29ae19985150db5198699c919126ba0fdc535935f047628cc3308a20a6bf3a542b28f3515e129ee0c88a7aa6bb28fc54f823b07ee3cd457f535b8d0645d29accb0d1eba2c4a9aad35515294d5e04e81c8a6ab28dc95a8af4a69706441ee84a126964bfa9a9c33b1f054d4611d921ea69f05f40e1534d8876181a88ed11d03854d2e09c809d038d4d262ed865ea68f05840b181c2a61f114c9784a7ba68e0f749878a3b07aa009c17e83fb14f54d1e2d6849d0b254d1627285b0a687158476e534189ce45bc254503f89f640fa16ec06905b94cfe01a852c875f0ebc1a2533d886611e299dc251075a3b2a99cc34b266f0eb4855533584a21852999c2770c8149062ef871524814cc6347932f861e1b2a22ec45d0c2941960b79064a5bf4b7c7444a6b94d61984549532d823a070a995ce9914ed4ca627885990b794c9e9358aa2a64b1ab428186d4a57b4af444f532384d61902990c681236d4c7e3408618a63b0ecc0bd531b84a6186298cc7110e1a2be298bc25b262b0cec388837ea627189c8c3531189be127425d530f810200b451d530d8ace4c1a985d05f1d32226a2b9c57322c14c2627284e725854c1e981872ca60b177c347865ea6071c443878a6ca60307740e152ff86ae0d6401b52fd810201fc0e34ae78e221c3c5734b5596aa130297dc2f305554be61298614a5ef1c3c3888b02a5eb035c2d8478d82521e340fc513d8e0a44f2979c2771df94bc609e92ed8ae215225e4c13d17914ba639182710bca18f296bc55f0a914b3e28c8542a57f047492951458d0e451295dc7050d0e45d295bc17d0b090b0e18782c294f729ec06c52af83da070a835c11d20d54a8e18792e4a53f192c8f446cd861e1b3294ac5e50c294a4e15d8366971b117c3438b8ca5033cd4596515184764542936c55f0e5d48a6387872aa34f0134051517788be45ae3438610a0f31c5c930506f8d0a161a785ca65256a2cb2763cb13256a29526fcc7230be21c025cbc04d01e2028a5c6c5eb0c2128ee1ea82fd055507fe51d81ff1db2114c2838486964310ec8aa4a9b823a44aa51dc1ff13a7148c25a49bd8bd6091430949afa3721cb243ec5eb048e184a43bc43b21cd0f262b8854483ff0f2443e81fe903315945d341ff8d0607fc43b8a9b07922f0c4de870322ea206451d823b252a12a421a8437135d26f60ff887722ba0fdc4de49af935e4ba24dbc6810da926be38183510e3a1c0243bc3c910fa07fc1e4915d091e21dc34689ae90ef1a0c94a89b6878b0c1c96542578a3e2eaa0ffc3c903fe1c0c38c9281095210d421b8701078a3b1a0ffc3c90d06095c59081ff07de457443b8b9d171a4a8c5cb48778792095c28389d30d0621dc2548429136e1abc6fc802109863dd405148779e0a4a420ffc3c910ee142c341825703fd2ace28e8a878a362f7243bc877079221f63408ab290ef0fdc8ae848f0d0621dc381871922ea1d24346887d150d3b1e341922890fb3c8443e81250cba44ac2ef8b1e950f1c643a4868d0e4a457424792b690ef21dc1e4906f07ee45744e9848f095210a44db868d0d5e37e47908a8710f937e634183dd22ea1bcc1fd90e50a1e3c2a543c125259e4bb24dbc4a908521a0c4e9808507f20fec06c850f0db203c4261487787de0f24763848f20de21dc1e484a908520084019868307ee45744e98085091e1d241fc83fb0dda03648ba850f150e053495d89b71bf24a7a837c6832529095e34182569d8f)) (q (ReplayFast.packedGroup 6 0x3c00a8f1c92d319ec4b451cfa39e47823bdc77b0ea214849e6541f894a165294dc5a70b2116962d2929b0b1d468607291a11f19506e26384f4a727015c12c50838cf2420a38ed3b5006e04bc1b8439d873a1c7477e529184a217941b7873d0c25431e3269392a17714449c24f4d829242ea4eec709218d1a8e94886a30cdd143e2878f4c922f245c4ee520b8c6e1222399c733076a0e84747827e872f0e5c77f52058bb6507c3024dd185120ae46e852018c4e188473e50cb85d248127e7c2a5052e4d8a79ec1d9010203dc79e4f9581da3e527c3c0ed062a13d43ed87b89d73133c211846a820304040e6818484670ab415482330cdd39ee2db81d124411dde01e87769cab074c0ab4e13881e1cfa705c1d71f9d350629b844092eb1ac4a0d49698bce19c24aec6a10dad200e35086708ff7019c141455b84b20a0225ac0e30ff600f490044698bda23c20a8cf031145016e38c84b508d23ae4451805b02a215942af806510d205cc905811d225624e4391889a88d3016c0a886f70abe265c4874151911212d402d855f00ca054475c8173023a1c84233d12b116d054602d86f7128e157c4cb93e280b712d4825895d232222244b4897523221bdc38588a328521c7c4ca8721116e0cec6a089250a36119c234880300b616fc0f781f51c26156c0a88e0a9c27464439088b70e160dfa705c25f04ba1e8429c804b1e6937d637b874512d5379e0c883dd20c935068c888a30ae2265c32185be92eb412c8c884b50dee3954825895d232225a43858975124925a68259191128d2576825895d0e32251a4aec7192096228c3908889096a1c7c4ca859b12ba166438586f71c1637d42ab846712d222dc19d88a30ae205bc0b68925070622dc401806500b609747098d411bce048409390cb00e1384e06780cd1c26190a6fac6f7096a412c6fa8e55914601a42b889970c863ae472a4df5896a412c44486f71146033c066802500322494200896b1d7205346fa4e1392d610026fac0690c86209c0928df49c1722dc451859b12ba166406780cd00d2384c2b889251c1610044b586431d72391a705c51b0676019c03285571f0e382a709c06900ca39ec2ab8e12a853464448054279e062382a0cc237050112d625a9419209550960c08f5ca8331c7c4518565241624e21e4c13d0791482e034855f121e122422c9223126538562b8908e9c1b195c35e49758a36156225ac4b52322222225ac4b52322251c49288a3076642cc032811d024a05c4102882692d3265403380651c1a188c70a44b58dee12d24b1c3b302f1228e497896312d225d490588a292eb019c4b1896900d246444ba871f0c82506474c4963a32225d4387872b232225d432489630c36417c014855f121e11647de520b80d2019c03283a324151d2e01f874b1f55508e2ab806ca8430d0c1bf541fa69208dc14482daa83b1a1419586d6a83701a4033863e91e319fc47854198df6157c117890ea7c7243c492856112e9490e1f09242a7ab19e49f153af8142407a9cac3e7275d491e1ef9394a3db1a2492350758d0e41d28e4c3db23d9038607091c8a28f19f48a3487d8d1221f2894c3d927a9438603e91289e6f017c79b406d80da3b343fb8013000a438287dc07921f54a4e949840a9f7f1c647df5417849a46da854c3e5215115e62828578a82b09bc31e54138d024c9aa08c611137a3f92575c3e50e7d15e65758b09282217542bc905f16595046575940f8abe1752a06c5ab0ba1502e07b8f50a81315b42a250678d5a419a575c21303da101c5755407893a163aa02c2f921e5500e1fa83f301b150062d385d0a5f30d541a98723231a17949af8fe525f24eca9ffc07f010a13029fec081010a16529fdc15b07294fe629f8866a7ef0c7c35586daa7eb1bdc37c811aa7e71a04231931aa7e309a411a53ef8c6a1c029f6c3a3050d4fae39186409e1f148c2938f0ea7d304f4103856d0b9e07042c585449cc744045fc413387ce07240e281331cc5431e1a490c6a7cf1a9433853e58a362ab2228c4510a4a151a9f1c69f0ce1398e04080369cbf020404183d49ba3374473182b71cbd4f8634086128853021421453df831e4eaa9eec2f305594f6e17982f90ce14f6617982a8a7af089415753d586960dc29e9c28f05794f460f18f0ea79f0a3c82a4429885200da9e6c0ff02ad4eee9dd8a1ea797155c87d4a8784ae2a1c5da53c9831616429e3c72327661c029e2c03d1f194f0e21393b4a7830cf488053bf872a4ef608a8700a7772a0c1478ad2a773184c37e836ea76f04cc01b53b5869a0d3c01b53b386a60d5401b53b18392071c0fe8f0ea75f04ec1bb476f86b61c02087c0630edd0436086810f0e012d361018b4ca75b0cf419d8adca48b179c33f9244a75714ac2c853a98cfe0a7c1f480a1049a0b829d3c4e9091540ce25f903309363b12256c4ad0e7d4e9685f81c2959b19243268acca73b0a249ce53a3832216529d0c6f70a854e7e11b90e6a73b123c331539b94c608ec567420b8b9a17542d4820aa7331444245539788a615224fbc51d13ed4e561d4891ca7274c343945391a6c20dba9c7c0e31f194e36776872ca71715dc83d4f838bb63e0a9c4ca6704762b529c3c505270b15dc24645758e3615d2834d0690e914e0e2ed91e4a7034d8c9bfc20726fb14147d0537b8af2458212bc51d04ad) (q (ReplayFast.packedGroup 6 0x12446c189609a7b020c04083d9211934c61db8d309a773d147c791729a6336246aa898b1342176c69d868d0cba36244d08d3b0e8e12444b0861b00fe133c211846d0f861f243b38f231a7e1e6c698857f1a7a359c13b82791aba03846bb4d3180fe02046a68d3104ee09e46a580e11aa134fe04280830102353c6b9857f1b1934ee03f80830c7e09dc13c82d910ae34ec69f86591a6f34dc6ac82bb1ad534fe69f8d790576357a69dc08500fe020c69d8dd11ae1362638f85ed28ad3556a3d91911aaa1c7c3a38d889aab02046aa80851b1536362c989609b13020c6b780851b12363431d86590bda268289bc08500fe44daa3dd47b2322262c32389a72923021403f8507291f1a0c25f4d8b8b26362c4b0547b93320edc6bd546f88aa130c30c8f471f690d6e01a803306b551b61249394a397117c8e59074a86b00cc2948595286a163aa25c083010a3f62977c5eb048e41d268fc3e504920b6a62cc6c71955289e24f866e93df1ce436e49e98e0a1c244edcacd1586192c56349458b1a3aea497c0e701ca33b240bc6e706c11ef67c88eb88d6703b418946ab864e3ed2354c25b0501177610d856985d2098a021c0430ad117267c880708b6b157c2da8ca50b6e16ec68f4569823a157c0bd83a302e61aa46558569034642fc64c45698d52314401e80710ebe1e443548cab18a204742af817b074605cc383944b217e205c4ed8c990ace0734910420388f6342a093c27304f9010e02187030ad21aa4382870928de080c2e485370ace489c4a2894917de048409386090c0608e42ee874f0eb601c462845c98d521c0c3838bab1a060e8c8988af084071c1437786ed0e061c1c39c892f13d22e845f38bdf040614dc62c922317c62f8435887490ce229f48a645698abe4bbc2e4848d0d56081c2d986a9144e314401e80710ebe1ef42b4843b01ae1bbc3768fc704de18f435989ee944f4bbc2e48a26902f1c0c3848816a5df157c5bc46ab8abe081c10086ab25de172424653cd805e11e2355c55f040e080435592ee93df1aa438293cd13d645544f753cd8e0a1c240928aa522aa2aa2977d46d0e0e1c242e68e9f10d6204c09289088d5751d410086ab0b92122a355c06908f61734274903928f60362021c55f0e72010c7dc851120f61aaca4885cd09161b541008069280a40e4a3d490f840207ac2e74817955a1c0c3838bab024a27ca3feca03024a2efa021c6a925de157c08e873b0d56314401e80710eb21d6c3bc8f25291e52449e6890f010201fc97e87fd193231ac0d380430ace205a487c7030e0e03644878946a79b072c0ed93cd1919524639c86aea91f157c35592ef023a1ce40bd817307460194882948f0d5e0362a47c6a91956157c08e817303d2512c69585b713d1523628b9472a917035439c84df1d85522638287030e0e521e5e38bd30c8e2f32a42c2371e9d520638287072902520e325864d17815206382870728ff2f14a3ec64917954bbe39c92ee8ffb047439d87030e0e1c2497e87fd125151ee39c9479810a12faa3bca0f0c8e2852354c55f023a1c1437786ed0e061c1c38486a9155a2eac4a58bef128e04944f9944b03fa51dc5fd864717ea51e45a684770916502c31d54798dde1bb413783050c7951de381944b128e252c39c86ab169a1abe18f86af0dad1aae39c85030daa13ac24546a9823a51dc2b3855f0e761aa4355817b02e60e8c85f81c326fa27a2355c70528ee159c38486ab0c9a48ac5528207024a27aa355cbe51556081c09289f08d5351dc2b3855f28f21ce43548511040e084410085cd28da449476146a98e0a1bbc3768bdf1262228c4f4864903fa080c5f086a90a061aaca0a80d8a8f3159c2af811d20f627a4a25d44b02f642f40b954778e0a1c1c5d1864d0c922ea45d287071212241c39c93269f271ce47c9507da80a1b527c9c5111f7241f483d4f658e763e4a355c6ab28151aa639c8f650daa1aa45a654758a2651ce10885d4a8df1c0c383946ea8e31bc406593fd0b6151be74d8bfa93d31c1c38489e9154604945d0546d8e0e1c244838811024a21a2a35c67f0bda19c2a34c5ed0d6219c2952ce91080a0a2495254678d1a4d22a32c3072409518e3838eb0a8c30a3c7444589886a1624254545f8b1216c2a2ec27128b71ac42f6871f0c7947d62ca91f50b1d516611d914ea8af1ac431d51bb849a1a248dd5455849a1a24309540589da5012908c4a5242129f627684e52051286650c8a7d051e2b2aa29c73d03893db67b68f66a893193450254178ada15223c6c0ff039e1e329eac689282d38662f693d49b87512470c8dc2a8a31a1c30c544f87324012a26c08305fe502aa25c73b038551260d48dc2a88f128421c4e3780f601e471b521589ae48526fdc0dd1f19323e17f82b084ff0e7c138827e98b319348aa4c5798b2323c0d48c5698b3069c0d18c589bdf369c6f781a51bf5370e6e181a31b7538660d38e18a88b262c42b823b1119023601d808ca88704140ab54418d660a8c338543f87c6071287fd0ff055150f60f183d3202d360e2bf8d829b17362c2bf8d88a87743fc7734f6d9eda0c4aa1cd00302f150de21184cf08d950d60f28198a86715b42ea4db980f601e46dc54318c1a4e4a8e7c2ed239d0b1e7a382c7046950be6098bc10ace309aa16c4e3085e11e2a15c62123021e943f4864ea3c3) (ReplayFast.packedGroup 6 0x6947114d55810a01fc22984bc9a6b0e7404280811a6a36341ce8929010a01fc6aa84bd0876008c1ce89792686252a6aac39d004625e4278894b0ac2166c2de4d3586a2032c0178d3508f13546042807f08aa12f26a6d1c70d0211ec36a4d378d064b1a69ac747073a1c7c2cc802312f224a41a884650196031c0428081129616c42b0851b1a6a22ec138863d0df6165269ac7170ab120ee1a186ea8cc31bec33a4575a1424ffa1cec351019600bc1ce84788743092419b439d8e36463a011c351019600bc011857508f1008e892802282671a1419386d680470e841f88df312c20e841fb88db073a20ec4d08661120a269c0648023017a01fc017801b010600b40408857066e0c3c1478e2b030220ac880833d23a622340f681329a631a2c75843a1873a0e8441dc6b11a7d0e864a583a11be62584890882b11760fbc88788da8cc31a2c89b43a1934222ec38b89a71be6258428f89051176032406384011a7a223469b840527060c1c6aa898a873b0d4406593cc86a30d446a6839d074219846a643a186a235341cc8349215220ec69e808501060e7446d899910ae0e844c58647134e3fdc4d0828f1a610e861d083511a9a100c1ce8d3d11b60e641a490a910ae17e4a25825113420a1c14783071ac20afc35f8d349a9b0d444538d4d075e2412453cd3d114d353606483511a7a031c7bf483b86a20ebc41d4d3f810a020c8bc483b86a220ec69e807f0106352c1f282490d160b8241dcd3d11b60e641a4827121524fac142828310ae17b4183823727a626821a8d19110760d44330c3f11209156e2ef855a8c1f177c347855b851e197a1a8c83b2322223403f80830ab6183c1a883271aca236a307c83b003600b4307872304e2462c12c93668c1f0e848c888570ab61afc41d89990c1e17e4a25866113420c1c1fb88db051e34fa307d1910ab6006c016898b288a0964307919110ae20ec04183f711b60a3c72e861f269134fe15f8d35807619546fd87e90ec519868c88999289626842ef855b0d0220ec1fb88db051e198436b455b880620ec1d0919100ba032c06480bd010a01fc0418081134e34d442b8337061e156c4cc86471316512c4d086bd0d1e39d47398e6d1c76377c6a884cf08460a2c14680dd007647ac1c78e0e8ab7006c016872304e2462c2ad4d35a32220ec1a888db111a01fc04184051e9e0c1c11b82d89077464469a89051076269c44688bb00fe020c69f8405061e215c95382d89a7f3c14482483ba322223441d8d3f11b622ec19388571d220a3c4d0944b256a262a69fc83b064e353241dd1911aba34d441d83db120a02140418ff71a7d3596a4282d89abb34d406480c71ab635342004d5b80fe020c88a4d4da322020c0428d351fee241469fd12512f24d8c77b882a9a6b0ecc69a84151a7234fc1f780889a7f01fc041868b05bd34d669a8d3987c20f5c0444d359a9a1062418c6871a690e8641891a9074134d622a93fe8927231414789568743124c1d08d551a7220c4a2580831342266442b8d5b09260e846aa88572896268441883f711b60a3c69a82771a7d0e8669c88310926512c06580c9010635741d083ed06620c8c4d0899911b61af44d38857051e1a3c6ba4d5d9aba124c41891a91a72358419388571332512c4d0808304ea356e6ad828f07ee236a6aec4931ac21a046ae4d61819202f419b8d5f8d124a2a6aec4550c310d46041808106a23b4a6acd399042d34e64189299092520c624988311a721794a2a8d5907de032405e8337264209d46ae4d598bca20eca2a80889a7334e46ac8d4a9ab735bc3118d609ab346444188d591a7a356c13d88bb13322234482871514f70cec53d4d5b819200b413983451332358c3118d7a9ab335344184d3989261a2406480c700fe020c040924328aa1bf476984009077032406384009063124c418883b1a7a03240168273050208dc8c88d59117520ee06480c700fe10048dd8d4a9063124c4188d5d1aaa352c1f7890510760d1413b8d349a6f438c42b48318926032406384030bca1c7c31d86a70c8235542008d3d010602046b283451abe09dc39e83d5067234d441f88310e2e29ea69ac07f010634dc6ad8d35056a34e26adc2b70572356a6b2c07f010622ec44689a710ae0c3c6b58d3905723cd26afc5e50e36190497991b69abb179438f86409ab33cd44464d5580fe020c8974d519cce188c7394d4d87de0c8c0444d4b8192031c04484009a8b1be49044d439b2a18046cf4d319316191c4d387df8d06141ca3386d48927124c1fb84931a62355404187df0c46187c8d4898b11b6191c4d391251fea26846a18d4b1a8a35826a5c0c7017a01fc041808107760a3c42b912d0d0a0c9c16c8d1f05be08dc44683e9042e20ac69983649a8b0de404280831ae235d4267838f0e8e35146b9810503a6155c2bf85a3238a382a6a1c0830102353c14786ab10ad1f7e8d48998892734c46aa80c9005a09cc042808309261f7c6b08d651a9635a426784230c3e0bbc34e87ef1e9211b2249c4930fbf188c8c88998892700ac06380c9005a09cc249815d1a85124e064802d04e6124c3a38d66892702046a681d3010a359421184cf0aae15fc2d187df0f9e124a6a5cd610cb235a269fc0831ad934c66c48d31068a268404280831ada35f469f86591b0d34fe69880851afa02046a983450e8e))))) (q (q (q (ReplayFast.packedGroup 6 0xe8412d8271115a1c44a1043a1819202f414183a105092096431839d0046022c3268d77028625f49358936873b218c011808b0c9a214443a839d1a6a0ecc412825b04e24c544564825803600b4498439d90c6008c045864d10ea214406480bd003600b42018825073a096419b830f0502096c13888ad06761c4474c840b06c6157c0f6811d1df20e0a412c07f0106209411b8f0505b12096431808301023d3c4c8836106723b4a045c87b110e01fc04088b5104a04ec04581c11c9e23f245ac87b110e34f44698863075a008c428861b04fe01fc0418081030236ec7168d53007601c43ac8f2d0f36250c713926b20be09c4491855f220a050c738487b90c62614428887b104a259c4918957023a44ac45a83a304e2494c14149678046256609292d092af218c2b8887b104a008c03f808112ae34d41d98e0102f6084c4b985651285255e2b880c70056393c4a649558bfa1baa4a6cd3902f521ee4318985004601fc040894d0382081c43d494d90c6008c08e813d25a225f2498c28505060c8c12c49139bfe46da460c2710509218ea25827f0afa01fc0178862914310ec8b5483188aa45aa40fc237102b1154a28481383024f3a2bac3e725f909fe13f911b1029124e09d92fc868f0e6c83b427f8046021404088a104fe0d1c08e94910926165428c85930b3220c44be8d350aea37cc40f45758aea16fc39e81f30e5a4bf4387881284ff09fc1f888a69143008c40a8df310810d1ea48807f005e0d1c6b3944b10c71a1c22a8b54868f021404085950a320d1c343853b12f9207e4318022868f4ffc21d88310a7e25f213fc08500fe00ac00d808104fe04741a3881f029a514c40a81c50b2a0f7437d94910046228442f8f5b1182158c461485f90be219a450c0231ad6221c9fc864d0876184443a481f84fe0474011911b10da207c4a8864912aa0d8c19d83671142242e11b88c5874622661388282903f446c13f811d10da207c929868108b2186240fd11b0046020c0408d6712b2192c4aa857108b2179476f8611252a1bfc39e823707aa0d9419e88c4868f09fc08e80230056006c0b5815f068e207c0a6911b10da359c4ac864b12aa116476f912b1d46228240fc34704fe0474011808501060204103813d037a242c2ca86ff07aa35a44188f5b13210d1e13f81ed023a008c40f8207040a04f40de8899121612442cc88411fea44f41a385bf1aaa2112485d107119a242a44ccd5d1ab644f41a8481f84fe00ac00d880f029909fe13f881f1029220604280831fad21ee4b98f031285210642085630ace24c2420c9090aca244a40fd11b0046021403f80810b2a1464a48881f097e4ffc282845512fa21042ba486392e619344b348419d361934915481f810202142ca873d0d164bf46f9808101061bfc1ea80c7017a085c1f88088902b5244249480f810a3ea2403c2371d29124e0118d6712b2192c8a2895484ff008c03f8081038209fc43688151bd235bc4038d6712b2512c325895712aa196c2f294551082124c40783f71141203e388912b06763a6409286eb0abe242c28c8952900f09fc011880712a219249968954900f09fc4368023100e203c49685651aca2532407c07f0102070440a8d730ada2534781892c900f01fc04081c1102a2264485427f80fe02040e080232236362c13f944b0d02203c4038867110237a440f885f8ac621aa40fc08500fe37cc437881f10c6470427884be903f44b4416828f07de217a407c07f01020704011887b1a66207c94e911b101e158c4094d33804601fc040911b018e00ac699891f1ae24a746e1855f1a730e8c0ae81729a67446c44cc1251ae121ee0119321046e01fc04081c12236360c6b881251b860e8c79a889884ff01fc04081c12236008c6bc807f0102446c6c580231bd2363413f81250246246c3248d3300e21d646e18f2d07461e6c98a889884ff008c43a864910f609fc6df886284ff006c016912d233a0cc412c827f1a7136fe88d88671be6457443785990ace49da6c6c0231b1a446c4338e8310d536366c5911b0046363448d912b0c92226448f83a304e20a141a882829b1b3a0c96889369b17446c03f80810382008c6c5897d1b1a193443a881b024a37cc4b390b3126d363603f80810382221c6c688249b17446c03f80810382362c4438825124636360928df312e642cc4a14d8ba896446c03f80810382008c06580c90c96451435e881f131e247c43d8de91ade19640928df09b07446c6bccd79101d35b63438d6c92fb008c491864d123521460118851130a192c4be485190a2008a6bcd26b102535de1ef8397114d35d603f80830d0a44326a8c5071aa135ce6df8dee9adf021403f80811b8e35bc70d81a91b7935c634083630dd20cf419d8367046e186421d853d11820fdc44c4d6f810a01fc0408dc71bd935b622f93fe9ad726bc0114d698046221c326864b10ea451443d4d678046256432689509acb15ac83f4d618d12490a6aec07f01063fa21a8c01b005a0d426aacd55080e218a6aac363067a0d9c11d88ca9a6b008c476864d11f9264601188cb0c9a234a428c6490c9a26421cec02310a219344244351864e0962011c0231a6a446c06580c70b6234d46aa84f100460e744bc911b12c20d44042807f003600b4040847b08fe4c3c2a4901f1062252c41581430b360964a2285c11ba6) (ReplayFast.packedGroup 6 0x30406682ef05d636646cd914d03ce09e40b84e6780f243ec7a1854f0082369c72ec47d1b3d377e3f680071f550f3e034802301b2434418082f71b32365c6cd807b043e377c07283cf230d38ee17884c50d3516268678588931b08ac6cc82231b2a00b40138e3b0c6e18d44c68da09c7700d47118def1b41389e31b8e2389d611e26e3c2ef1b5a0b9c6cd86351b8d383e05c80a905ca019c01184231c1e186c747827323de36640188d9505ce00fc6cd8f8d0eb21f042358e1b1b1e155c6e38ec11b51386e0f3815c9c1f02a4818803f1b1938062a881551b4e073c0b78d929bf703d47554df1860613ac35e4de99b2a350ca154ddf8046188c3108da11f6e36b24c0c3011302365a6e9c6c524e918d6697821d046e18dc6d08dab0c36036c01f8f8d20621d643ad87611b4618d43aa87b71b360b9c15a823f062a350c36384ab1b4918d607c8da50c6a13242668da10c6e36b231ac0f51b2603e46d280db018200fc30d807b18aa374c6d090db1bbe0bbc6d6862f0c6a37a46c78def8aae37b63a38da89bd30e3c0ae81132779377e02e8f330fda363c0e68d91071e42fa6e9c0f51b2603e46d2803f1a6a186c11b87590ec21d8c79687dd0fb6374c6cb86371b5a36ac360864f23f2350c23e8da69ba7087417682629b8f03e46d28dd31a5e03e46d280f51b26371c6cb80c5018631546f48da11bbe09cc1c58391267937a607a8d931a5e073c03d805d01f2369406d806d0aae3d9c6d487590fda0bbc4694ddf806a031423c4dd3898e13246e8cda3285a36826e3c07b05da35ac7994dc385ce0ad47b68f810521354e0e88d931aa634ba6dfc7c114f63a847478da10c3611ba6ddc4cb1d6936366ce82771b29362e32b82b08027004c00a81570efa098a6c1c7c70f923b3479181570022098a6b3cd671af3058c6ce4d7782ce36726bacf2704c935ce17482ed1b363e246cc4d71860a36b26b7d0dd1ad7132c2668d6991a636a26b3c38702f5357621690c8871336741c48d8e9aab188c6d54d539b3603b401f8f8d0eb21f0427b8dad09da139c6d48da31d72155c2a68d8f02ca369a6a8d0dd1a5e353601f8d349a7300fc818498d9d82263269ac0e71f1934ce15a83149a3f0e246ce47d188463d843e88f4921813456272858894f70e146ce499180f646fa4c7cd99217236424c0c9811a5d261600a917e930303b44bec2f1242925ce2558d9e92af3b04479c0231b550f3e05386210f361e943dd83cf0cae19646d189571db11a6636182e90432001c10f8d9905fa0aac159831511e61ed21e7c6c30c420ba434b400d8d86188417482c900f601e40068d991b223b5413183d305fa0acc3d282ad0f76195c34c42c985d2018478e8773235a3c5410c821f0fc236541598d990d320b2485b8ee70cae0f3c51d480f8c4220d4407495783961f64278895721ba364c0e681d112e5255e27180690c4243446cc879b1e5a1d642558d9f205a34ba3ecc621016e072c6d288fd1b4201a427187d912ae43446cc879b0f4a1f6c7ca49739b5216346c847d9885e138c36184a90cae13d47ed87e10fb1255e6d288fd1b42138c03483070d860ba412d89571b2207340e98d931b1e058c14249578c4202dc2c68da903ae07446c78d930222255c87c8d990f361e944b3c7bb0d35255e0618023169920d6001800d106924c603e84c70ed5248e7b48d2e91fb187c17586c5099223f423687c90fc21a6a47ec6c505d6187c26488fd0fde1a6a47ec00901da23ce3ae8f8d1a5d13de6cd82eb01da48546cb84f711db09dc6ce44f79b3636ac30f86c5099203b46ca803f1f1a436c3b087630fba1f6c3298f0309ed234e3a38dac919f233c0b18d92919f073485f8d90916b008c36086c31b4a366c17b87f8915b189c20e84d708e121ee1f48095039121d606c90672012137c36c48678d0a0c9c68f4863a3de0a1a42fc0e303ed212e5bd89d9024a2a42422c0e722f6506a41ec41d2181208e2d49008837706ec411482d9a5a344c3138cce8fe303743f84823809a0532407c2f10ed50d461a882e0830b074c7668f310f22055c8038184900b201431086231a292016668861f198d0f06009846a873b078c7694199822e0662045d36106e5008e0458d51004509fe2f286a70e3e353431d4023878209fc0458023073a19242be80cb018e201447991250b624572402d2dd01150f06011808b073a0f0413f8823101e212c41e882d12ce4d2c402884510a3081c9c5484b901e208c011808b073a021403f884b10ce141c25e843b10be3b74435484b95f608ec1b086e70c0e10ec85d8840901f203c04548239a7a008c045839d0c92208c99688ce904734f420180c9018e208c20047df851e1f7a411c08b004609fc7fa839d0c9248744258823131e060449f915d0a3e4462425c02307820e74324808b10a21a349a4828f0d4e212a428cd370115209678282848aeb05242ba43c18d56022a1cec08b00fe020c1ce887507820c9c6ad82d907b608dc7a788ca8783006c016839d04b221d41e088ed00462094456871114f520961d18f05050d0f061ce808b003600b489683b306620964143439d9a7a232c045827f073a35dc923811d027607b4783881a873b34f4045827f0192031c2008d3d119635d4424921d103606047fa8981051e0f02045c02310c62144045864d073a34f41d68991104a)) (q (ReplayFast.packedGroup 6 0x45cc1dc83bb056236644c88f190c360de435e84010d7e100c19083171b350eee32b85ed09310b96333878a82cb02bc6cb816505ca366410f84c50222364403c80090776368427484eb1b5236b40ea86391e390eee0578d9702ca0b946cc821f098a01840888d9100f2002407e84451b5a13b42738da91b46075405d8f4b1e3a3cc47a486250c5245cc75c83bb0aa5111610f84c502223644004917f0c4e1e944c887cb03aa1e1c6d4842309ca368a0b2c0af1b2e04446c8811504be1d4c6d28dad09ba137c26d8da11b52165c6d186270afe34bc0718d9302ca369c2a6844517b10b961728d9d070e233a172c4c5015e365c03081111b2201e400480bb0ee63d2c3ba8f311e463d243e982e51b5a125c2718da10c4e26143c3c4c508d9125e0888d9100f2002426280af1b2e018405d8f310eea1f4c1728dad1e963d2407e80311b46125c15883b922e636a42748da10c4e108c23644979b46131403c800900c21dd43e98657092e15fc6d484e91b42108c24a4497898a125a172c4c501fa00c427584ed09ce36846d48da30afe45cc21182e48933126421187868f17164425447879c4636823aec6670e821c023a9c025005601b406d825f01b213846d246398c4236aa31ac4d709a63742318c025005601b4266903f1b4902be68f80ae8c5f34bc3a983298c3e36aa057c115022600c462a8273015e36840acc6310c721c02057cc55022a044c0188273058a36b430d81111b22002423280af1a5e18bc0ac81d51b52139426f8da31b4a0ca427b462f89ae03f4018825f1b4a136c26f8da31b5236ac211857f08da1f443e18d990f0a1f3c8b982e589320ee46c5415998aa0b146978dad09ae186c03c8752815f34bc015802500da036406d8c55022a044c0188273058a36b426b861b0222364403c80090ea600ac012806d01b207540e68da91b26437487984f680130b9405781591b5a00c4004862f0d6209ca317ca7b00110ca66d0827304ea186c6ca8d391a5d0bb60198e2682b3056400440af801202bc6d6815985d639b2059c32902b102be00482e501fa00c405784eb09da139c6d08da91b4602cc139837905da363c2ab8e0b06533b3c75c42ed8062002417280b3071e09ca059c6b9015f00241728025005600c403680d9015e0ac46cc82e71b3602cc31a8d8c81670ccc35e40af80560b940128009006600740188c5525fe02cc05782c58c5e4fba059c0330772002417280fd0062045429581191b1e12a46c88da3015e186c31b8da11a7637b2057c3f704e50026019801d004a00ac6cb82f105d20bb46d68d9b1b3235cc6d280af21ee364c69780b325fe0f4c1e3800923f636543a3803f1b5216e405c917c8013365c1788dad1bda365c1768d9905e236b43358da30cae02cc1e98d9107720ba46cd802b015e34bc01290f71b2602e407e857f22e61e1c3c5875d0fa61264004938e8167365c1748d9b00da00ac17280af1a5e009487b8d9301b235cc6d282ed1b320bc46d680b9015200cc0188c5505623b9c194840106aa1d1c72e86b11b5204547118d8f28463682057cd9705e236b42738da309d6368421184ed1b520bb46cc82e91b3602cc05782e501fa00c435a82ab05620b141dc83d31b2a364410d91730f0e1d4401f8d2e9ae70bc46d6806d09c235ca72ec7430cd21c0271dc1d703a2363c6bccd791b2536ee0e88dba8f77188417882630f4a1eec71d4e55899a135c2698da51b42368c04287f89a8700fc476c2751b29203e17c8f50888b1a34232863e83f71e9479687cb0eb211b40048070830f01ec15a8f1480db061c6d2806d09963aaa036cd2f101e07746c981871b4a097c03688ed1b2e072c0f5876b1b520ba42dc8f690ebe1e440fd425f81ce34ba036cd2f00da23b46cb825f03d239d2036c61b00da11146d3406d80da36840e5847d1b3e01047a1807d1ccd01b6769806d0aae3aaa036c1871b4a07746c984c901d601b469741879a5e36ac0c380e303ba364a0c3c1871b423ac40f4cf291ed1061e0f48da303d636a42228da7030e3cac72e418791da365c03081cb0eb21de43c18e8505da079c0f18e751b1e3644866857f1d22061a222c1eb1b523da43ac877903ce078c6c78d910a9e433472a41e991da365c0f481cb08f6367c7b480410eb21d6c3b087830f2a1f743288dad1a860bb41748d991b3619ac22290209a8723b46cb806103963c4c407c07903c63642328c2f1101d111630d847b1b3e11fc6d38ed90a0a451476a82251a86194491584449dab15f40e580d305620ee40ca8d91030e0414769c1e71b1d07a67698dad015607ac6d484d51b4207a47c54ed389b23aae0f58da883d33cb43c18779017223b46cb8eab0c361e6c1318d99043200440f48d8f03ba07ac6c98da90fee153c23f8da683d3072c06a80d303c207a46c88da909a2368c217866b1d6b0ac425483b91fe13aae0f58da909a2399ea168da2931b039469748ed9d561de447681cb03ce078c7588d8f219a368473381571b5a263486b4eb18396079c0f181eb1b1e43348ea8da89d571d646978e6d1d4703947b448ed91da36547368d2f007e0de40728f8d0eb21de473ac1e703c639d46c7446f8aae11ba733c1dd1cce364a736ce731b35399e0f58da909b2078c6c88079039634bc0718e6d1ccd39d67978d909ce709e46ce4e67a796399c6d04e6d81aa) (ReplayFast.packedGroup 6 0xbe43a987c5032f02ec6c88033006201ec03e8d99032e368a2cbc66b191d15fe4c6840d801a363c0eb80af1b42155c00482ed9aaa0a520cbc4e70cd60ac40cb84a8852b40f48f08470817702ec1768dad001a363c03c80af1b420024012802b00da0be43a9829501b203e46d284c9279637b214ac2ed1b5a00346c781d300f202bc6d0805f0012131427384ed0eea368c6d487cb052902ee1768dad001a363c0e98079015e368402f80091b36263431787750f9602ec27384ed1b4636a414ac4230aae11aa05dcd9b131a00346c781d3001201e402f862f0eea1f8c3b68f390c5a36741bc859705da36b43a38da90c62366405d8d97043e02bc6d0800d1b1e155c1768dad03a60024019806d18aa168c2be857f1b4612a432b8665052a0ee4200840d0e7d18c60578da1001a363c1768dad1b361d1c6d48557131a074c004807900be18bc3ba87e30066168c2be857f1b4619ac254462f85da36b405786291b4118b66cd85970176365c0578da1001a363c012802b00da18b426284c901b2437469787f51b2518b66cd898d05da36b40068d8f03a601e40578da1001203f46f78f408b2f35c4176c0bb1b2e00346c781d3015e3684004862709ae165c0578da10176365c313800d1b1e03f4012802b00da0bb431680db04be263406c8da51b36137c26d8d9d1b52368c2088fc51a7518b60578da109ae02ec6cb800d1b1e074c03c805f00121dcc791917f1bbe34ba176c0af1b42135c05d8d970c4e00346c781d300f200241bc8757059302bc6d0800d1b1e03f4012802b00da036c12f80d91b4a137c26d8da9205e368a05dc0af1b4200346c780fd004a00ac018806d059202ec06d825f131a36946cd82f51f0a203c7ce827309b636b46d483791b4636ac30f902e81770b24176800d1b1e074c03c80af1b42002405d862f1b5902ee03c800d1b1e074c004805f05920bb405d8ecd01fa00c4181827306f20552176c0af1b4200c426b8dad060629ec13942c982fa003405782c902fa0c04176800d1b1e074c03c80af1b42017c00489230eb21fb4314c4d51bd918962378dec85db02bc006875305934fd44e6863b0df6046a057c00d1b1e017c0048c5505da186c16480af1b2e18dc6d68dab0c4a364403c81d30c521dcc3f08e731b361b0c34d462985da02bc6cb826f004a00ac03680db04be036426e8da48c4b045c08c8158815f34bc176861b015e0de40068d8f0c4a367405381cf03a6364c6c88413217236643cd8f2d1f15189601580af00120bb430d82c91a5e165c1bc806d1b3a18946cd84110ff2369412f89911b3242e46c880790ed5189669782c905da186c004898d106a1daa2cbc2f705fa366c6cc898d13210b2669782c901563da2164c2c91ad636922a9c4cb1ad10b26006847f059235bc0b942c98eb23cb42628025005601b406c82c905da186c012806d0f3643446cc4499804a00ac7f342ed80660bb423c449784be13d20f4c1e902ad0bb60068d8f001203f426284e909c613746d48da31b4a075c03e825f0f8a13746d2825f001a363c02f84c509d236a40eb800909c6368c03e87ed0eb2153c6d3847d1b3e3cac69740af815e13a46d4800d1b1e13140eb84dd1b4a097c07e800909c6368c03e8f36815f02bc766875f1a5e125c6cb82ed1b3611164c68f6885db01b422282f51caa0bb224bcd2f015e3b343af877f1e46002424c84971b3602ac22244978012125c7c64499a056125e0038260815f00346c7803300da315424b80b7039e074c6c98d91022e046469780af1b2e11e424c862d21ba045608a8dac893311146cd80090066315423c861b0c5a09946d687a50d8a259a057c301015d125e0068d8f01fa0552222c2f7001a363c00480fd004a00ac03680d901b603d46978d93039e055479b8ecd00061d7c7c640af8056009403680d9001a363c0198c5503ae073c0e98da91b26364480e8117015d0eee7398d9685db0bb46d640af82b211e2006c0af1ae202bc006831785ee366a006c0af001a0b261808d96822319446d5400d931a002400e8031001a133426b86351b4a368430d847b1b3e34bc6d586c3205a37a43b087b70fba0c5432782b30bf236741d68258801b04444c6800d1b55044605780d7018604446c88009004a00ac05380b703aa36a476083011b5a34bc6cb8165242a36820b2c06d022b0f3c6d540af804a00ac03680af1b2e059406c80db062e36b408a8da3088a364c07b8dfb1b360b243ec8daa859300ac012806d02ca03642228d9321ba0c5c6d68dfb1b361b1426680db015e365c0888d9100f20eec1644445862e36b431881111b2207341dd81151b460c5c6d6802b004a01b40b280d901b602bc6cb806100f2002407e8033006202ec3b98f310fc2264434e8d990cae3ad21ddc3bb1b4204546d1861b28590eee18b8dad00560094036816501b202bc6cb80090775045618b8dad00560094036816501b202bc6cb8009022a36841ddc0db064348546974115862e36b4269802b004a01b40b280d901b602bc6cb80610222364408a8113001200cc62a84790c361c7c38085ed1b5622d4870869b039a1fbc6c9879f1bf6098c34c8d9a862f00ac012806d02ca036406d80af1b2e01840888d9100f20454089800901fa00cc0188c550e861d1c3808da903aa0b946d184d11d0a15fc05d87730eea1ec47988f230fa6))) (q (q (ReplayFast.packedGroup 6 0x263490a406f8026018c6cb82e91a5e263402e80b31b5a189c26b81ad00dd02ce00980631b2e34bc6d58623035a3dbc6f640af9aaa1d32031c30100ce01b40318da51e7e368c05980af1b4102ce0318da500ce01b426e80b2815f018c6d2806700da02bc6d484df016723cc06c40af80c636940338dab002634bc036802301b213846d6861f05d638ec7b8406380ce004c1838d2f00da36ac01180d9015e054c6d088fd1b5a018c27684e704e636a46d1837902320e242ab80b31d7200143e587631a6902be6978dab00260024036818f1b4218dc27484e31b5a36a46d1827102ba02bc088418f8c3634bc009898d11fa36b4273818e832f0b9c69940af83ae363a009c0131b3502a63458ed08027004c6d5402b908a107c69a868f0eb21f3424a40138776004c011806d0c42188c6d68da105f20b72009cd2f0056019403380691b1e004c6cb8da11b3a09ec6ca821b007e3e343ac87c11e5a02a41318dad01721892015c3bb032e36b4011806d00563cec06c8d99015e1e6c79682c880570bc40118d2f00da035c262802b0e9a36843fc84e909c636946d48da30d8224c43dd81d5043e36446cc83d321e2086c6ca402b9a5e00ac0094197804634bc036800d05f2369406c825f09d6139c6d0818f9b463dec3e587631245061e18280d880c70c1c6d684e71b4613b46d4842300fa018c12f84c504b6088c1158d951b320b9c6a981870ee63d2c36387af1e920a4c235846d0cb6155431541539b361b1c4c684eb09c636b46d18153044608ac6ca90151b31054e2718da309d236a42758dad04e604640888d2e8233075c1c4411180ba01f417584c51ba5043e73984e91b3611e42138d9f008210bc6d1884501771b1c6d540a99e5a1f048bf80152181029e4c68f7c80e3179c30b402b81c635e2009c023131a366c12f8da500da02bc3fc8da101c6364c6c780130aa2369c0b78d9c8027363c011898d1b36097c6d2806d015e1fe46d080ab014e02a40158da91f3a019c6cb86230026360c236402b9b1e008c4c68d9b04be369403680af0ff236840558071005611bc03386231b2d01c63e387cb1d9a1d8c8eb800500e102be4c68316805701b406d825f1b4a008c4c68d9b101e36b43fc80d91b42136c86084231b45003e6d5802308f6367c697805d00d201b46cb8d73001e368c0158dad001a366c816875900da36ac0118069001a366c4c683052816364c6f681d11d0900ae0078da300d2365c6978dab00461374278806d09a600ac06c87f901b6437414281111b26073c0e68d8f217a3642015cdab09a634bc03680c3079d003e0348d971ae634bc23d8d9f008236ac0158dad0c42003c0578d9b05e636643cd8f2d0eb201c2057cdab1b2e18846978307131a40b436182810eb21d8411b8f2d0f6e1e6c1608314805710bc0348dab004601b481f8d2f1b5611ec6cf806d004601a40068d9b205a1d6479682ff1b321e6c30d8e22801f01b46d5802300d240fa006c0f9101d002662a8033015e368405d8d91022e046400484c509ae13542678dad1b52368c2c6875d095100260c7800f1b520a540a9810f1b2e02bc6d0800d1b1e00240158d93039e0bb2015c0af1b42043c6cb802b004a065c6d6800f1b5250146cd8d2f1aaa432a0cbc18f001e36a40578da1021e365c14a80090641063e0a9810f1b2e02bc6d083051b5a189c17b82fd1b3636644c0879b1b4a1e943e590fd115a0b120a9c00f1b52054c12f898d1b4a12646cd4153815e36840068d8f0aa2369c0878d97001e36a405d8d9101fa00940158197039e054c6c985c70e8e34bc1948dad1b46189c211818f1f3636943f987c71d9a38046ce418f8b8e030c06b8ebb07e6063c9184197821e365c0578da1032e0bdc17e83051b3636646d6807b043e4c4a0cbc391032e10346d64391821e365c1c88379015e36846aa810f1b2e02ec6c8800d1b1e017c004803113223c746cc821b07a642dc85c8d9521e20acc2018f171b350e460578da1021e365c1c884711b5a065c6aa8009021e1d5c6cb4471821e365c0578da10012189c3ab840d815e36840878d970c4e1a340078da901763644019807b00fa06b46cc8da309ca1634254866d1a490e460878d97001e36a405d8d91015e368401980d7072201ec03e8d991b460bfc2c684a91b5a19b43138d2503590e460878d97001a363c02f80091e961e7c1c88dad05fe3c646cc4391815e3684004862704c9043e180800f1b52234c0878d2f015e368473984f6865313944a2410f801e36a414a80bb1b2202bc6d0800d1b1e017c0048025005601b46d28f9b09be364c0e78d2f021e15446d385c50b6216346d1807d0fda0b263ac8922821f02bc6d08009021d0b164b98da2852b0094015806d01b6097c06c84df1b49003e05d8d910b32003c1bc8031052a365c180827318aa046408b82c522b5003e14a8d97060200346c781d7015e36842ab80bb1b22046408b800901fa00c462a8e0b0f021f2c1648f4100f601f40078d991b4611c41e9861b247a09cc33683910e010b260578da10ea636b419482c8852b10346c980af1b42168c6d68627001a363c004829501c634ba14ac1d70aae0a52206c57f1b360bdc0578da10b4636b4313800d1b1e075c2ab80bb1b220024012840d04be369479e8da31b063d122d1c57f1b3600346c781d7015e36842ab800901fa) (ReplayFast.packedGroup 6 0x473a269c67d22e9083e10784d280e319ec03844db902e181226cc0a70df6507a0e0c1c903820f7478744d3865e1062268c1cf03f1126629184a523ea151a037c5e7014e1a1c0389147044a013c165806e892f1c7c2d486b90e9111c603493c288df0c047f6445d875644a2222c1e706021002209ce7b0f1e4e3a208c1c5009a070a206c053009e071a1e7d0231d710eee05e80c7042d022e1d681430a8a1bfc292852701150e6e1a489dd1bf10e5e085819a83b3042c0ec819a872319d425882e0871719f48d843898dda02a2157c03505520abc17f91f0865712947fb432987a6162a190c3ad27290c5e33f829f07b60b82179d411137a20747f2931a85e31a1419586dc85db1a947f042dd88c2151a164c3df20990b162f2845c85830d241cd813f06e50a560d3870f17a9097e14483bc834f1c3c0d38aa10e222c043868bd907e22df413883991049069e0d3870f0e222c0438587490b5624b449585a907fa036410883a3237204742bb817a83af0fa40e141d58c261cf480241a78e1e07540eb86a7034e097c5ea426187ca0924a27425f8d1a445c35c86bb0e1e097c2d5892b125a0364397855f28e5097e93685cc83af1c3c3868bd883ab1c3c38681d5034e1a9c5ec41d58e1e1c345ec864d0e1e45145eb41a79dda2ffa0c7c08500ce0c0c955400b801637746ea82b51bb5061e28284c282cb07949a241559046523406c41539596192c5684119867a08ec9e7828f2126069c1b241158e122baa088c6890c2d043e2a7838081770cec6ff9206817310ec91240b788764e7a059d3a502e102be33f829f0ce9029e2528ffe80df028c06180f31dc20aaa036d36f006d018e33e868b26c5004e07980a2801f0c1487a400b801639ac15c8e6480170aec15b8e6080130be43688336800b0f7c1cb4003801e365c739800906f2003c6cb8d2f0016000c05c801301b6366c07d82eb05ce00146d68d991b4236ac7478e0f0c36368c81389728013003c6cb80631b1e34bc00580030026036c004806f1b360b9c6cc822b1ed201b43ac8f9f1b2101be0078d970006018c6c7801300de36646e388ec80df003c6cb80631b1e34bc005801301b60024115806d1b22350c7b9406da1f221ec85b400f9b3a000c1788dad002602fc6b98da51a5e002c6c980b9001e365401f87471b5216e48be400f80060ba413d8d9a8017000c00980f51b360b9c6cc82eb1b5a0ba46cb80b900c6363c0028da100161d646f78dbe8017004c07a8d9b00060ba46cb8d511b19001600182e71b320bac6d682e91b2e29ec75040038026000c6b78003014e004c07d80051b42003c6c68d2f014e366c037801301b6030c0368f670eb21e9c057800b1b3102be3b087b70eb21fac0538d9b00de000c0028da10026036c7478ea10c3636b46d586c3062a0acc77286570d2d029e0018013018601b407c8e550aa63692037c003016e018c6c7801301b634bc1bc8a7b0f46365a002c4d709aa35a2001c0631b1e0014088800500c6363c0eb8da9014e365c00180af00de0e2c0598da10026437469784f711a502ce00990dd00c6363c0eb8da903a636446978c55021e40740ac406f8026001408c87590f4e018c6c781d31b22029c6cb8003015e366c06d80c31a5e0024036806f1b32002c6c6406fa1f2082485c400b843a370a002c0a71b2e000c0578d9b00c6363c00980db1a5e01747898039000a010401f8f371b3e36541bc806e8007018c6c7801301b6030c697800900da315403d8079015a000c0058d991b223e3411583d321f21d6485b923d0ef219fc0aa887b1c263f52053c0631b1e004c06d8d2f00ba029c20181190eb21d7c05987911b26073c42f87ed00f206ba059c4131b39029e0598d9b022a029c08c87630fb6004c0318d8f039e364c86e80bb092d046600980db1245029e0538012822b018c6c7801301b634bc03d8079015a36646c891dd0f4502ce0318d8f0026036c69780f51b26073c3d18d9d06f21044057807b00f2263a057c0631b1e004c07a8d93039e029e06d8d2f00ba1fb47c5406f8446004c06180bf017a34bc00482730c3600dc21484271b463dc46d040639aee00240368d6702b900ae2b2856716e1004e0378da1014e004c2748e3b1b51004e0378da11a5e029c0098d8f015e01b40e98d91010201a40eb8da91d820452009c0b31b4a02bc0378da100d2004c0318d9705d234bc004806d02ba0de408c87591e5a3c6413082651b32001c30d8083285a3f1c06c8da31b3e0bfc0158dac823334bc2228012814f04646cc8083015e01bc6d080690026018c6cb82e91a5e263402e806d014e3d2c03e8da309c6036417f8dad02a6186c41a415380c6365c31c81ac823302bc00980631b2e0ba4697898d00ba01ec7a580a79a5e029c00940b3816601bc6d0806909ba01b46d58023030d04460e78d92816736b40378da109ba02bc0b28d2e815f01bc6d080690026018c6cb8d2f131a01b426290d11b3202bc6d280b31b5a11ec6cf80411f1a1d646d58f2d0c421e6a057c0af1b5201bc6d08069099a131c6d68da3010a3b02059c0af1b5201bc6d0806912ad02be0378da100d201b426584d909a236946d68da3060a3cfa037c0af016e01ba057cd2f002626340318d9705d202ba037c01300c6365c1748d2f131a01bc30d80b31b5a18a43a640b39a5e004c0318d9705d2)) (q (ReplayFast.packedGroup 6 0x49a444b4837876e119a398c89b08ce1cc43fd857700ca081c0b9813d112e146c83547fb9136228c23383b71e0622da398c3b7116d190e2fd85388ab715c40a18d5088cf156c23388371146190c78189068c87033405f80650ae235440bc813d042d119e2ad8345124a15c46a8811d028622242338143111204741fb8f5b11ad156e11480650ab615dc72781788ab708a41a287310ab62224032864302761fea321c345114608a43988643080d1cc639888a3106f15dc03493788e631cc42b3855b106e464c3859080906f417c434455b8452156c032811d0ff7393c0b847319aaa42022adc35d0a5e0d1439887fb223e228c032855a8ff708a41a2873106ba14bc0328025128e05e40bb88cf03da06ec0d0820727c636046f192931eb1156e2ad81788e63157c46689470aee42cc45146d182920f9c2a386ff06e1156e10388ce845308a447c855b11de1cc406780bf00ce1fec1428237066e093490f88e88ab708a447c8731019e02fc034806700ca3514142833727aa23a41a28901235e4b8444942298ff608dc2ad88ef0ff6019c034863f0d3e23d43988229050a094436888e910ee121a114c55b11de1feca14806700d218fc39882850da20c9c24584870452157c9f58e9911251fee39887fa8ab750a42ad864911d201a492c455b8e62156c034806714d1156e0338731050a0c9c41b88dd11261a341fb86a1117a156c47a48dda8521cc40348067050a1b449b8848a8e630eb46b788a31ad2238447c919911de01a402d873112021c34244922311d2116484088dc9adf35a447088f911db14444764d699ad215dc4514d69a84e35a26b5c4590fa523866b4929f11de1c7c6b5922911c135ae03480670c9a462c4744d69876e24026b3c67f20e61bcc39f4d4f8ae2353a6aac70f0e22226a6a9c5ad23ed083e1d9820e9aa301940bb4d4f8286429c6a1c6ff0a8934ee337867505fe43fa69cc48f0871182621d860894874da45218563146d34d660a828f16b534ce36086c71cf134be34391b69a3f01dc03e8dbc991f1a147dc4c559d2e151a4e6c47513992f663808bd58a5614a401b4b7d8d16061a5bcc5d503be17325b8c5cf0c72173234bc22f08a6141434b85251fba121259fc56324e52c0605784e711e12b5e74d8c2517f615845e94ad38cfe17d414e867095a33e347e9803d00052b2e1ed829f1ef122461f28890958b14ac08d4abd81064252554c54f0f5d0f460f183d103312a362f985f5102d29f6770932920b929ee33c86d694d33a049008e68894f129c2d14a1b899a374a4eece870d8639da4e1ca6314ce191c52e496d9fc601042e442cf8dba12fc0788051897e014425d425f94fa16c2088c3e913e604443898717141e274413883a305060b3c142411187d227cc4b689e70a360f944e083db13ae0cf40888a0b21621bac12f8a0e82230fa44f9896d13ce146c1f289c107b6275c19e86eb07ca0fa44e0845507b6275c2eb94850221264614e85f527e1263e291856d24de15124c6c453098526162b5898188a612324b9c9530df641d212fc3e507d227041ed89d7067a176c12f8a1292db0fa41f289c107b6275c4b3cf5b12af04744a2c571272d24c6346838a925b0a742fa823492571cf48b449238a3a0604875853b0b6e3c1a48ed12b15c523f622a87d290fb1ac4814425f8d62097ca3542d9849a0c9c98f86d710fa481c84884b705b107760ee8fca91e700cc010814c919f006401288ce852b0a5439548ed80d2122a469ca691386049456b48cf829a05da45ac241049600da456cb430c962cfa431ce2b1c2e389470287f51a9d217e25284be908b309491a8a14906b28245638bc5218630aa412c17d20e11df67e883bd0f5e1df43cd41138226386a40bc131028200da31cc0f70c711d76269875c88270104209480f894250d2401c1cf10bd1fe62668f948d4719e435141a78b66069a3f9c68b022911161c784448fdf18dc6f8400981f200223f6c3ad28d91fae2f89440845308a4a1847e1a9025222063c0c728e11f662bb94748203068c08041d98cf2200a0d9c1b303b11f4e33d8ffa83c301dc6dc419f83c2067a3e8c355277d1f2e8cc93268f8b039481847bb90c60a120b2c58d02c91ec60298efa8f5f074ca21408d856e02323d2c3dd07d24f623d1c1e321a11e3e2c68ec48f0f0bfc3359052828f1bdc9014135828e04d48f947818d0e14143bfc45509751dd62b18edc8ee711bc8ae4153a322054c569476d8ae241fa2dec5bd0b0213c424784ba8d2b0c2c34a86ca8ed71a14a31475da6c61a2c8ba47578aca25fa0a9c153157a3c0c554457f8d0249e2178d41d0afe0bc23a9c5ad20111d3604a80fa8d3b12347e3848a8d3705f42ca415382a62b4c1db869b02a63bf4569469b82a61c6456946998892150a31ac13d02f5054e0a98a1b0c6a2a34317c21326f9054e554870f0c5e054c39546358c5e438c568415395a2054c32686348d2f15dc5bc466d8d16161a328c705234518e6270800e8c6b4f545624631813240ca317d38b042607b42038a8c8c5b1a241f0832312d918a603b805d01ba46d2312c5af03c6164a2d1c0d90b5a1ad42c9858f202e1bec1f783f7217219da2c5c5ad1ff90b6617182d907b6323a2bfc4e107c2247407b800e8aab11548d24553a0fa1b7227bc2a7046913ae19e836489c70c04139421f843e) (q (ReplayFast.packedGroup 6 0x81c0e1819f02e9364e6c9915c9b4316c47e54335866a3bc234dc48f0d35367e3838eac9b3b0cf488441c18ed607026cdc90f1b35070638381c09b370fe40aa425fa2ba07ac12f46318b5218c2045c56d011522264448fea83830f740e04d998876047496b4d97a8e60362304c6090a912dc65b887489b2b07cc8e086c70815364e0f592f50801364618c832501b1363e84785450a4e4ec26c6c3f11a9632422e0c59b0b81362e3838ea490f3129443c4d8384d646120fec17b02ee07f40ae47718d621dc2438c3e910e101b699b834d069e0524190824f00d936060a491529af310ec8d94d7783c64c026b9c0d50d7935669f4813d0ada081c2a484b70ba931561978d588033006462a4abd80322af25ecc01917b12f5600c8bd496e300645b84a8d80322a323d8c0190f6122d600c88b4902f006440b4135803204d231cc0190c711e8e00c87a28aa700642a94d7180323e5a045c019011535be00c91f2873700641cd415580320552176c01905d9357600c8d5c801b0064006400f8032003a036c01900d921d600c88749ad300649e3481d803220726b3c0191ec9356e00c948a9ab300647cc4d558032504a6a8c0192899351600c8f9299230064a014b4d80323cf238ec0190e392bae00c906685e700641794a6980322d32214c0190851268e00c93b4933b00649d94997803240fa4cac01926c1261e00c92fe92eb00647f2496b803245324aec01921c9251e00c90f68637006418d4941803240e249cc019206d24ce00c8f9a924b0064760490780323f9a480c0191f3923e600c8ec281b3006406c48f580323a7a01bc019006d23c600c8e9681f7025c07d48ef8d0a1f2a476c6790f9523a61a583ad2151238672785d091bb3cd489588d7846e0474467c0cf078a42d2312c63311e1082e00c820a8b4719b42699380894f006434186a11fea129419584a7117a189414c831b1de2168a45ec6830d42129419582fd0465129e00c80d7018a035425348b780321c841ff90689163049478048afa02e164a318c019224a142c34185ab06361b64350863120cd22a637e834d1dce0762178c019225a0bc2451cd49087616f244dc327019e402c112850f05630bf4158450f80320fa469883271ab6402c37786ed0d061a8435182990db2143c3a4489787d202849d781c7091e4ada449c17d05124152444c50b0d064b242ea903301de3ecc02880211d89220e11d84da90f319f443e48778d162baa438c68b01420b82434d4650d95219643c872a90b316648b1477d86861c44a10926b0efa0e02429c9e30e5614dc43c41338d1a04ca41dc5d9107520de1938228904f3b9c018933e9023146c8c4480987b6359a400d3db01e20cda3fdc76f07a6507a3b7c67d094a1d1c3394463a0ba484437d80a68797006433d91752896179c7d283cb00dd029e25280a7287a164a1e5c0a708c60a9c1e58bd88ccf169c37d86f50b1e199c20b473187ba421a319c0190c6515ee00c85a71be62dc420b455b825e0ed2234c2112801119e3588468882f169c3a443b580324e421b2c01904864d842f98bd8845319e44ae40698d42420a033c5a70b9d019600c920f12d60a6c5ea40278d62456a012c019028a4eda00cc02500320ed41a2801988ce00941d98067050600641288889046e009c08e836509d60cec46b83ed116d009e11480250766019420a81708033119c11480250662268c19183b300ce0a0c11b80690032009c4c3825907be105c2af855b0af6249428d853b023a487c1b88d451329105e00c80250766019c14182290646009c12c870900ca258c01280690916105c244446788ce08a40128065082a258a12ac2550d124ee2233c55f004a0fc49854229804a019c91c41c1a12e4d8a0a8c6870efd033635e8748817f4b54748402588ce0e8c012405b87d20b6a014c68f02a500960a88237019a1cc423383ad0452009439880cd02a2070423383b7075a08dc0348571091210ec0148f35111100a679a888321d221c2012c01908ce0eb40a880270e6203340e0825904f608dc0348029004a323c342805b233225742fb82290e0e15c4a318489017e1504837876e8383119c1d68237045201a40e042299e6a21920e0c571115d05461148f05237903462b881c1132d033e1f480ce819b1cc406687110ff6054442891e6819f028434582e2819b119c41b80cd060e1cc403383ad11124a9c14040cd84524b2c23383ad02a220dc398938b114620042af8e990ff605449c58467075a016c3988837114620040b680cd233222244ca857b24822672066c0d1019e03343508749233e1002400c06900ca05cc244811d08763244404415188ce0eb4400851b0e621c5c3fd8467076e204402d885902da05bc0a889a31112209c4ca8889067642d444f899d11fa261c429921e82a31cc440087fb1022054242cc467076e14bc9f1851b00d24284244482780d2019c4ba918b133a4e0c4c3481188ce0edc0328577040e05cc08e926b101344ac444480190024764233457b8af6251a400c7310e2225044048801127120263988711118d200638f872b0c9a463449947fb8e621fec4088467075a498c43447fb8ff6200439847fb8e6220dc4138467075a498c44440bf819a02fc03480651ab205ca398c7fb0aee119c03487311012226c41b88b711da22c424492290c9a22a41d6845910b2) (ReplayFast.packedGroup 6 0x1c34553410d8746109c39080d10e0a2fc411b824d04a6091430883f113fe0d540ad83f70c1610ec306810d0e0205dc28c855f1d2a054c29c88ad142e2a74a308a848c1727fc39083a307fe371c13680d1084e2fc48b5860b14b12da67118fdd0e9129660118a5893ff03445f88253004627fc011881d089d184639080230d0218446e3827516d242425f8c81501a1113e227916a97bf1a1c30947d187fe0362213c02301a223142f287210e0a09c41d187d113fe462c213916a9763013c02981c896ff29a40e44b6581423fe25aecd970b522dc22bfc3330afd2bee22c856b13c3008c4f08afb0a852cde34390490fbd2bee2928a5f8a4e27fa30ac4590ae23ef42928ede868f008c30a86fb0bd217ac40b854683ab0b041d1802304a20d1c0ea812f103929664cb8a18948f158c5f042f38e7a0bca50cc487285a12ea502cb5f141927fe1298245006d120e76c848293c3185437d85429303205ca044611804625d440e861092b3116497847e7966e159459d402b80562dfc2b18b728fbf117c84f89528ed713940284541818a035410b41c18c7205ca068c1c10a82132c068465f827a081c2b68d590a9217541ee84b70391132e28885770813122c2468fc709d217320e0c54101a22ec420484cb0cbe36043b581c10fbe304c60a8ab916b6177c19e870d253a1bac1b1855f0a324dca3efc649157629648938b5c8cbf132c9ac8541099619245dc926b17c1132e20480d11762150432f8d810382132c3ef8f0317d51f7e6d485df1b7e1c347818b491f4614641e444cb8ed619242658bf102a6297c2b28afa8997176c265465f8fbe197c6d247df8cbe15045e0926b17d11f5e29c8ba48cbf03442a08bb1081219246e88d370d061aac346919507ee197c82f8bf08cbf4d2450c8afb20be291a2e1c5071f52114c2acd42d090d132e69b8fa90d1a4592204c40901a2132c2af898089971f7c94e854120be2fa2204c7df0e4203442a08409182627f45db870d176230542ef8bdf245649a428d8ab904c2295c1fb8d350cbe1a3430f85590e911026204870d0fbe2d9439644098fbe0fc406885410d7e1c945c88a05285e07cc32787e70fae16fc2e1840901da132c27a47df8a8219244f089ff0fbe2ee45bb80d08fbf19242a080d11762306c4ac8abb04c229641fb87df16b92ec633c8dd293c303444f08b778ae226024f0cb770a8203443248bb113c2375693589ec9ba7008c3508b690da92ec60f98bb11f6937462b2856717492dde1f885410c922ddc2b3905f1705370e19391c89b4b2d9494e49818a0e26026b4c57109152f261f18bc8991f08cc3394b6987fe0ff42814a6b8e0e148c38049eb8e7a1b722aec57108b6122228ac70711e235a2232c4650ab9140e281851501b11d3653480d906361d324f4c3fd01b1275614d82da8297241c36a4137829604da230c461089b15142a1844d102d118629288f1102e11842a445f18be2275209ac6fb026a15124eac6fb0bde205c2a2498f8d06369407890328d2f015c14045418a82034231ac327191d150613880230d4e45741ff83fd0c7e13a453580d88a2707ac06c40d18d2e1934289864901a2008c1d1857713aa2f2c0458acd0c6a28342a083f716d115062bb86490c9a2fcc011898f1816147c39085408c6b081c31a49d58d2e1924326851317e6146c2b180d10aee14e421d894d8a0a12323d8c49707fa365a2a0c85916e1144e1f8851301a31a5c324864d01a22fcc7818c1c81a30344391802304e24d7c1d18dc711820a0c17b8995116a0fc475b8337018203e44ea87070ae2253424685410f61275634b864d13aa2f9455f92691779275634b864d13aa2ea45af8aaa93ab1a5c326872515ae417a321c51b0c8520d655f82d19e062aaa068c6970c9a034439182710746371c011935f050626544df823707ee3d3c4ea40d18e4609c41d18dc700464d7c14188b511820bdc1f882d1066e3adc0608835027a034241ac6970e4609c49af87250c9a2b5c1d18dc700460a0c45a899520be292457d8aaa8d2f1c946e88dd317da370c50489eb0aee1c8434b8bc50ac649a441a89e9069237542168dda9bab0e8c6d682c1004636e46ea80369bbb0e8c0118dc70506357401b8ddb8866122234bc9eb1ba21a5a6eac12f1ce104de09b80369ba727ac3258dd117d2374c34bc5770d2d374e9358bc09ba30fc44f5851387fa144a6cbc577121e23d46cb45138aee1c8c011827126be0e8c6e388c1050622d419b8eb70a2617521cdc72304e20e8c6e3870905820e6a6e3c35527f5370e4f5802307fa2a222acc5990ab12a262bb820b121e23d24f5ca8913d6305c3258c13243a2ae413883a307ee0a0ca428b5a95132a246de8a8920be2fb2598c6bb0d720362544c9eb243a0fc43258da907ee09c41d18283046e370c5448b309b870e8c78288c09b7f3c0c5524dbd8aca2fb26d5cd6f17b127ae1fb89ea9b4f14a482b49eb9b4e27ac4fe4da79b56369c60b864b1825369e6d38dab84e21c8c9af8dbd16b636ac55c8349073236e41ca4dbd87e23bdc7818b8095133d3c5444b4188ee1ae45a04db980460b046d6815b006d36b6134824305050b0612782c093d73c0c4f54dab9e9e08dc9b34da79b4e192c6d4cf0317d1369e7818bec92f70ecc4bd4da58d063ee20e2c3e9014207126d1c6832329363e0508d8e82eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xce4129898102b20a6c11a42539b0623c2091c11d06be25bca044017802e1aa408c80d10246094c98c872d0abe1022129c64b0d5204649c28dd508764a5a091c6a90ab23bb400b812304a6498c5088a0d06764af439642538246046435480170ab22f3c5e5833b0aee227c28c8ba90d3a147c2d28bb2824704643549385087603442ac8afd252e273a00bd145002d047e12982c4802f27dc3268a8b002e49fc4ef401781a227dc3268a8b1c4a0cec39386a90aee498c48a8bc312322e8c895811d0246047c79a8d610e3e2dd42bd8bad0a3e1bac2f185e1002e1e6411f91d3061e06a40d182bf0cb61612545c64d01a22a2c861926695171564504ce991bf127de2ac86a91dda15dc39689bb93ee26be38f857a8d531aa4308c1190c211aa6354864b01a226ec4d78a730e222c5c39649f1a20629c24ddc6a90c9a192c08c8725135e26ec388872d0abe50bc4e4c455091926ee4d786a90c9603443688e66935f45144e4477f935e1dfc57a49af8ace38ea403cdf11d311aa608c86a91c4611646f647df982e192460e46a9823227c4308c4531bd9046628281188abb28343248a08823318442ac81190d522b343ef864b0aba2b0a3efc5590c2226bc2aec4590ab91aa608c86110d521c9c3ef8b370c9619340688c13163d1f7e354855f0c22201c34387de900f156435481191c091aa608c86110d521854326864b17e11aa608c80d10ab24a7460a455d8ae2278208cc559228a04642ae8be50c9a2a942b28ab88abb399408cc559228a184406881190aba19346098da88abb304c72a4119a28a389c08c43838d520e0a08cc55901a24974308811908b2201c94a411989e215742ac8aed01a23a641a38a2b165604641f78ae08c2315642828611137639ac58b864b1b2926ee30885090a0a13ec278802315d227943258abb137647046488a8a93cb1564068932a8c23141406887251cd239ac4f2864b0c9a50bc40a82370c2127962ac80d113ca207c6f44e6b8a0a15648a28df09cd314145748e6781a2399c325864d1d32184440f8b1e9ccf15640688c1513ca3a643248237102a2c8a574c4fb0a1214148a28ae900463242732c0d1260d271e4e28563138d39769b58e5d1529206640c8bba9c7715945784e238ab203447118e3b14ed388e2ac80d11c46398674d8e98940303445918649164d184679a89cb15f21b4430849e59cc227945009103139d398679a8b1b15fa159c3084e5d8ace4b1271dca9d22062afa711cb1b1c462bf2609ce990abe304a6b0c2132639304e54d9396935f2b34563455d8aba26bc4bdc3e1064625ea2aec9af0aba47b425b8d608abb38ec4e489af1cba192c3268e610aca15746094e618aba2fa272ece3b139226bc2ac855d1c09395658d8565161538ee7098e278c9a034474c8da88abb0f84011820f19221374270855c9bd315646f84a05940a2b324e4c5591be227c432680d11391308626f84e10e91272674c89c893e315646f88e12935f14144d7463f8ad6008c38f8b710b5623d435d83011bd218fc37d847b226526be6af8e2713e2193406889af0abe4e5c08e918318424b3455c49afa60e255c4d749f18ab213c40688e0b13e22bb2702ce050c9236f2610c5651dee2e024f8cdbd13e22f9655f8b858aca2aaa4f8c55f13e22c6c6108be522564e0c08e851f211e2ffa4f8c565170a3bdc4f84dbd9b7a305a576c55901a21cb43888aed163647044e74e278a0a357c2ac8df115d1389695c8af693ef15640688b1513ee37e45d48a9d179e2ecc28f938293ef158c4fb8aab16164e0c5fb4b15978a158c5f649c9962a2bdc5388b5f1391365655f856715392ba60688e250c9a1cb43888b1515d236544e44e258ab2034439687111bf229dc58d8e2396be273a70ac55901a237c4709864d2671384e2ac80d11c1f1cb4705c70f0e222c2a702cbf30aca3072084c17b021205e2700c0230dee4c8c4784dff86c63d6c6fdc33b15c1360e14d8d828abb008c31f855d04d611326fcc0d115fa193457b4df19d3619346f14def88b637b62b8848c9bd318fc91d863d08f64e82226c8f10ae2113208dc6fb0dfa079c08d4dd18e221c3458f4b038ace20623bfc563160506560ca81eb0b2518360ca859484ab0f9412a45598ab218342e145599ba21834340850708aa15643bf4ddf8d02141ca374dd19bbe18346f48de30c92291e6e88a47177137a630680d118361cb26f1d22b25cd306e3868c1a9bbf183426549fd93fa2edc58a926315712c5e9758a988da32c5c2b38af882930ecc1988287050a0c048f7414582920f9c368837108b611244d14025828a093c1218024828b0f9c8088377028a268a012c3e7004a268c1b84773a2ba07ac3b98ddd88020bdc1424217875a050c2b8817b02ee076c10b4ddb828638526e9ca6f1e0629b26dfc4770b6136a658a8f03160936962b890989b03141c2ff4d358a0e114c7d4909b0905306e3878711160d0b6634282d8982b3a645934bf181a23a6458f4a059796281460e4a598686459a50bc251064127fe7818b0a92431c147d6418ba7a2062c2d38fca915b09446974611824a248492d460d80461a0c3e543479d322c8a122cd6f0c79043606992f481a3043439080d10e0a008c22c86150ae20d1c13892f904a609146ee410d81a223f406881d50219182e7628748884f0fa432843558e1e) (ReplayFast.packedGroup 6 0x169c24184bc92330eb484249178dfa0d3c1a689750c2d209693b88250355245628f8fae853704f41ed8e5f0536205a179cd710db1095612883ad05e60a1c12a80bd01920cda47cd42d0909225e2ed8603259e1baa40cc45f21150a6e1ab829b07aa0e741cb4807806a0c9c45a868507b627523efc98f11f116f62cd85bc84171c3c1054799823a278a3becec503fd1dee12888148eeb0bd413947738a0a44cc81a8d1520a11c9e22f94508d77306c394404781ba011a232c34b08c90cd6341833487330e646d6465b87de3632032c49100c918c62d38630811b0374046458989ca1622172c6fb05c9178606285e0889f17a4227438d80f2347a089c38d022518fe292936c820f041c3bd4185820a061221bc2eb1435011e023900085cb10dc17245e18196356a2d2c871273a4eba1e8c9170ace4aa2002c7f300090b7637f83d1253507f621d80170b490016456800482b31ae4648400583fa0b74391834904e20e641ca8159000a057c923415985ba1c8c1cc827103fa005c90e82c11b8e1a9c31e86fb0bae35bc141823702b2154c42087290e1e181449b4159828650240ac42dd83fa1784453833105ba491a2f0c3ad0bc234f41a58465266e18fa2a9c5770a221a0c892937d0aa64b222f0c1fd075a1dca190c6ff0a4e14944ca837285bb1a9c8ae83f312661b6a0fec1fd07e207f439183ad04e2371c9af83a105b907f60fe8e0b04150b764ca8282826f1bfc9b68136828b15d40a24137869a04dc16e89a283fb07f4391839904e24d7c1f882c11b8e36b41d0803683fb178400b813b075a0c8499b8237069e07f42af8729218e4d522f0c65b0bc11aa61fd83f912b9196e1a58d3d075a119431fc035006600842f783d906963b2c76d8d3d0e121c7c5ec83fb033518462d381dd28010ed61d689a3076917c600b913088e3157c1e44217887616920acc143075a03d62b881770892076c3848217077603d407b88c1050a37bc6f68d6922da11c40ac45e1802e1cac371870f0e22288c584910115b1169639586df0e1e1c443018b048793005c397420b802e1caa0a7cd3313b9048e1358282823f10ec44b401781a2047c325814f002e048c57c926b160d048e8a28122802f048c4ac82c5002d048e0a7811f0c9a03440918b051c4a417a091c20b029e047c068864d0c962c7c011808b0246005a105c0d1023e19346d4814f829e082c98780168417053c09ac1431289048e011856b026a18fc38f8123282a082a0a7c5591d320f246f8814f002e0f2408f864b0c9a008c2d28a9717822a2479a826f05ee50622d2ce99029e005c1e4811f0ac6192c32680230efa2a241fc8b4881670f8c1d982050165053e1e48559029e201a2aec5ef08ea111c294944688930eb40bd414f88920f240a7811e88930f2408f864b0c9a2f0408f83c90c96193474c856317d10f26224844b07924f542ae86a926c63a6452185a50fce470c40c45a5a4d6159c9b18a4317c6470c5a343c98792112622c937113c10f2608f864b0896291c74c42c58ae2050c83f41238ad6008c31f86bb0415047e2ac80d1023e17842d2844902461c4408f8559058a0f2428c883506763a646de86eb0bfa0d822d2c4490246047c2ac8023075a0514403444982462564162c11f0ab23982091c11f01a2005c3848123058a15c40a18d4f075a085c738817b018203d407b916d02ba0a14245834f02b1048e00b811f01a20eb409185710286353c10b817b018603d43dd41238246156408f87df220651fa1dac71d00620ed2091c02305e6005a08fc55901a2169408f8afd24d62c2a08fc0d10ab2047c00b85a50be2280453b8023027a505ca04843b08b611240918e008be3047c00b80d10ab2169458580d10be249ac57e45f1827a35922d2c11f002e4c3c2ac811f08963bb42bb85a513763a622d2c5590b4a51fa225c5770a0a272208fc57701a2047c09d820707ce070c85f8e70823f112c2bb855901a2008c04583ad023e1414246848b0d3a115c23880d7018a42a419b87ba8bc749aca3e8b148abb008c179c2510aba0eb41b9836f025e0bca225c57701a2112a2f0c9ff163516962ac926b0591157637e834d069e25d499a455b972619245cc42c997da19245f9411f802e047c164435f82f2042470d42c9802e0b241af814f8aee193406885590896186c0a78df916ea1c442ad90e31471156e1d6824911d20a0c2ae8b3c829f19341d680d1029e38942b18b810efa2d241ec834b11d23b2c76d8a45217e474c0f68178829f053c9bb435f8ab20b242bb8eed06be005a232c3ad07b2156c894444b875a084c8ff81e712c50d7e1d6855900460d7c58a84651bf22f3c2d28a3d2386112c5a145a5875a092447482831686157612d942088cb0eb430d855901a2008c2b18b0b17ee1df45a7844ba2523b2c0978237132a439c23a937486bf1564068835f1412053e7418edd023a10ec0bb8489029e11921afce9916150b2600b8e15023f179401183ad023e4cd4948844b13450b162ac8e9b1c250466127813f0591005e00b855902321aa44ed8afb058a192c54c926b154d04668a280170d520464162864d06be261454b435fa70a10ec3ba8aa4858b1aa408c8985002e156454e85591556158c4f242538aba192ca2440178c22005a091c56b0be23bb43838b2b1646176c8738237047628ac09183631bfe)) (q (ReplayFast.packedGroup 6 0x157c089802b048609a483b839504fa057c0f3833701f203142ea85b1019900ae16487210e120d241d685e30abe05dc1608037086610b408983fd01a22d74015423585924874160872102b6178c0688349075a1c9438486611bc621044078235048617dc5ec42358582487440783b50e7a044c1a48f1b20ee04bc01b826904fa08d41fe8d790985056e0ad83f7059100ae2af802b1d36290c18786cf0909056e08983ad0592178c160872506ca18ac121815b025e08dc39080d106921c2417f802f10be14b438085d70c0a2c5448d8b3f126d0bfe390855f01a200dc319916f1dce19dc346874716e200ac74d932f1485056e11b87210abe03441a487091dfe1cf40ad82ff010602141d586750d1a175c302896f162a4cbc424462b85820d24089870920ee513c097873d0e4218ac48fc63305fe1c0401a8ebe8c5703440418085017a03241d58675066e1a342eb827d04b6217c386862a90bf247c2b1893c85ff18cc01b916f05fd0d96160921d0e42157c1a4870908e6210442f836502ef04bc0adc15b02ed217e160834902261c2483b944f025e1cf43198bd904d209f44008a4501f2217a4b1c723000a17b438081431dfe0c8439e8dea91f3446c535908b1dde35723b9c45314711dbe3908f4d0692446c29184a523ea15ec1b946678e1e1c345f44013802612ea239c4730cc30ffc2d3877307fa410445745e385920344397457b84860b043848bd520ba50ec3b744738e420d2438483ff0b4e1dcc6f98667115e2f6470f824327e10b2657c81fd0e120b241f38fa4868f23e425d42c983fa0d1c1d682c908e6022c0a1873d0106021433094088593044c0fe83470c8a2b9c2af867d014e0b244b185050fb217340288599091e1604745851d17450b2608981fd0c8a2b9c60d872b0c9a178c16442dd85ba019c2bd83730dee406c94d46458e3e1ac42f68b0a885f044c38f86b10bda34fc58480250c8a00d42178ee713910abe1f38493055d0d1e583871f022607f435885ed068e2c2e31e8b0988de009a583c13515f52c16591864b163d2bee60d872d1bc641b474d44d99fa2136474847e78fce158c2b38b468da31c3438886d095f307f457bc70907b23e92053c5a70cce029a573c72d0e1a1c4458f870d0e2229d45934ae18e3e1ac45704347868e0fec69e83f90d4219e452bc5030da90d1e1a59337068d156e2f9871f0d6210cc31d4347875a156c7798ecb046e0d1c52b8e9b1c1d295e863864d135b44c43bf43479bc60d1c2038405061e295c0f989ac8ab70eb47658237022634f42328ef315ce00ac57c90c70e522bdc2ad4af995ce2e4c394864b17222bde23a8d8889b30a240be84d8872f28ec155839695e30f54561839695db1a0c283898c8557034c1558ac280ab2e749578a30809b0154026849a95d32f4451f8b4523862bfa570c5ed219e3aa431e4ac383c60f52440cb95061e29721efc70906e61bfc37c86fd069a220469d849f07be35c413e8e8f27ce09ca54cd105077605c251cd3ff14712a2e12893e10dfa0dca536c9e506e517fe2838fb50bfe0ccc7a380a3003e1dd207ac113028603d2523c1930b2129169ed833694730c842a34a2996ce0a3c52e44c3972e0cdc07c84c285f305740b8412785f2049c181827c8e372f4438d8b4490d3191c434495da262257250dc53f229614e2157c0250be60abc4ea42f985f20cda508c69f25612826a3f8bd288e715b423942f5850e0bd414149ff956614f2239c14308e527de1278e5093cb0d343bac2870eea0a0a4bcd1231341229e33e82ff9ffe0bfc33747bb90ae0a3c46d44bd96a2398c525449b8a0a19f426142f585ea0cda21cc0d308721eea239cd4306e110e606980c1066d0f7e06982a91c324a0a093c337024d044e1f881128753448c90f8c2c82332acc29d4113822604641ef88a7076a083c1d484390492028c22384730df20dc464880d712f111ce6488c21093612f221cced70dfe1bf46488473087125e606a849b12f127868738f21087634e24efd2fb1dca0a124c2cc31224630aa4bcc44713092106420892912f215844a549dd81b223d423b848a93ab128c7ff49c98be619da4c2c997130a12f24e3c5ed219d10e6223849b087126ee14789d6931f19e436e4113840a04ec08949859e8e3d524c0c0e71ed10bfe17f82a8875719c433980850c65044e1d583df022525d63848d3d06962f62089c371022605c238dc28f147d18c6505845196ce2c948878c0887631c6c1d840198032472a027c50b0c62174200ccd6d08be1a1c2288b55009e006497780a3018a03cc2548ee292df25bc5ba43c988a60f2411793971d4e120a0aac3ff0e4244941fe815492df158c5c04963975a158c5eb47738e42105a234c3ff092e0ff447a846901b10f262298772842f1c343878b8283fb25d40fe801712c61caa0fec0170be207f41e4872b042e1cba1e4d37f0791085e38786e3138e4c0c9268af083fb0f242b68217028607f42a442178be2005c1e4856d0e561c3c53689e3023a085a1e4c96f026a0f244b7c5f112dd25d600b91450f33306c39543c98be2005c1e4879925ee1caa3ccc565128a1e64536496f8efe0f224b1c005183525765148af6842f085c2a445d38b32174a08fce3d1a92047408f4959810601fc17043518d0a020c03f835105bd1d36281874c890714149be85cd1e22) (ReplayFast.packedGroup 6 0x2ba455985410c5612f41d484850e2e17ea0c9c2510d0e245c1ba413580561fb401583ad055d01b6015857500d900ae1d6802b0d0604d412483e52152219c19386fd069a0ac41da82e282d71a0c3508ff50a060bca09ac16b075a04d4390802b0d061c240c9880f0ea61cfc1b6812f027e0ffc17f8d71006e09a413e4193805604d411a872106921c240c9423587fa0ffc12a416b875a04d41a4872100561c2483b8a8b0486093c11a816a84ab1a0c3508ff514ad08d634188bd101e17dc17f8bd882d704d41d69077048600ac39083490e1205ac0c9cd3726820b220bbcb5522de13020b5c6830d4205aa09ac02b075a00140bb8235117a04d408e8d370a0e17fc57486ad213a1a7209ac235101e04d401583ad02263ed469b831f06661ab454c8a6d01b226542d78193275508d611a811d026a00140bb885e846b04d4089802b075a08d47da8d370a0e1ab454c8a6d0486093c7a38d811256111c38e417780561a0c1d68709058a050c31f8a3902ee22f488d813706e6090c4ca88f904aa12ac3a2832c84ab446c36a86ad0e8247dc0c98d710db905de1d6802b0d06050c51c843b058a04d40bb8d4b000a04dc1b98237090a09545b341778d060f7c350824302d705dc36a4135899600ae38488770055049e2cd8c188057049c1608005005611cc09a811d028605ac0eac94b12522104780416b825e203c1608364826b049c160802b08e6203c3908349075a001477f89190e7a04d40b593fd125221048f193fe82d741dc121834912320b043848bd9132a15ec7774135a0ee090c39083490e121dbc47c402b824e0ff43908005026a047409781430056075411b84390cc205ac12a82dd243e2b5a0eac005026a050c0938721025e00ac08e82c1075a0d241fe8709289e1cf40ea842b04aa0b7445487d710920464491884115ae296c48f86ce8857513c39e8005028604741fe8721085610ec4ff89290bc510ae08984c3050d075608e88db0bc6120a015c00505820d24089870904a21a1c0ea802b0bce20744d088571332241499889a6805700ac30b4135800a0eb4093834907fa1c840899077123208dc09a843902d6095416e921f17f621146128c1115ae418216eca0f17ea3034a128c1e84ab282c6048bef284a30620b5c16b04aa42bc01185e284ab26642f1416b9316178a09ac3ad1dfe1cf43b94127826a08dc093880f04aa0014089816b025e050c4ca8df305b905ae09a8237024e001412a811302d610ac16ec2dd172a2e6c90f8b9e85bb10e416e84ff0b8630bc5fd8b2f15ae42bc38983430c85170e90f8a0f14c64a8c60f44ff964a13642a0443996d62d9c90f8b6e85bb0b745a2442b9bb6049a0b5c135049e090c0938df317aa4a6c85f85771ce104d640d811d026a049c12a8005022605ac30488a908562e1c5c790b316f510ae24182dd08562fec8598c24885710e460f8647085510e60f990b323a6292a215cc1f14b62c7499884d918450b7657f84d915d105ae08e83ad026a203c002811305ba169c053855f02d6174427f843909fa1464852878b115d049e002825508a2049c11b842a824f170c08e8005026a049c42fc48310be22a64f389f32166280a42fc7d71092248c0c08fd1163921265ee90b318011f5e5d58bb5284a2efa241cb4516a242cc5b041278b8604d41d6811d000a15dc093848308761dea2e1c00504aa206c11b84510857170c21587d688a328545b78b2f221e3042215d21f08a210aa3ebc5c30fae42bc505481b875a29b23ebc5c3215e114212ac11304a91dee4ff8ae88d9f4abc611469f860e494233bcf1b05fa057a330c119179a2f1c90f8bd28c572ca490f8b2e87530ea44c2415f8d42057a304cbef178e42cc60c45c396d6283c606910f1651049e265812f027e044c09389e506dd049e39e87d90b860eac35b86b5024e00b46cb45c381063a3c31985c28bc715dc5ae45d7945230a22a0cb2518522d9c8e18a5c83bb15040ee45c797ea2f342b08c1e8b87291413e4235912222a411a83728a8b19d433786b721dd149e06080c51b4113fe29d8ae88733169c9ef86ff0df20e62242c60721ce176461641dd9d760772216c5c703b910ae5078647141510a62d5840080ab2e7c5ca805517350ed635086d9095e19ba1ccc18b253504560f1819c800b001413081fd0cfe04521cac5af2791057e7f68748800b1dec002402b885a476a002c02b02be001434f86791a7e1f2a1b2c399006d0b263418507059d057e01585c30056057c1d682c90996157c089921d0582141c24683990d3a111c2a081091d910b260af802b0732141c34182c906921c243909325267a121c21d84470bee1c0428c80d10e52456438787d685ff021405e850700a10b26015867902be1c843508ff50e921b544838228846b1a8433c86d5048622f40bbc6a10a1613fc77381d90dea3f343a4415f8056056e0fe80c98d4234da015c3ad0e120b241a4802b12c60322066c0d10e55032616483ad00563d342f1855f01a20d241608ef302863bfc1b9873d046e090c2a485450856149c1908ec9085203242af85450df6020c33a86bd211e1bdc28c87490b320334465881b22c62542066c55f0c1100ae164802b28ba0012015c2c907ee0eb416485e30abe1c840bb834902b61c2411a802b005a00bc2fb91da805708d416483ad06920ff4390815b0bc6))) (q (q (ReplayFast.packedGroup 6 0x43b44c7439987321caa164c6a1094e0b241c5439987324c0a1adc00506ca005c1ad83e105e218bc6c583a90d6217b41c58144875319243268a0486b70d9400b867d0c5e0d6c383915f07510d6e2fc864d002e03241ad81451c0a0eb20a2c6b10bda05121d4c01701922b841d4435b802e17e4064867d0c9a129474d887d06b50eb6324864d159a302c506928d17950ea6324864d164e1924326834d15990e6638787110732288a1b2c72f229e157c11b836487431c1c054439b887621921ccc23b26190e5e25280af05931bec16443698cf20da21c9ce951e6a39521c8c33d1bf50cb61ab832c86ef0ffc39081750e9216a44f443758e5e21946cc89e286e73c148e4419388ce064a1b8c3f90bc50dbe326883486db0d9c1b0811d0dce4d34a0b43698d424ac21b2c3b3050e10541af435b8c9a3a64500434f81a22c121a6d2b514c10bc61d982f086970ecc19182868693199c3954339a6061caa196c5f509ed0c860168806863f1c1c7d242f98df61622172c4e705c90bd62f989d4820f149434c405f80be041a179d2fd16fd0bb61f48d8e85bb1c141e540eb81d636ea12fc67904bd0b263fd8462858b257439742c186b645ba158c0d9042205ca157c70f0e1a24f2130c51b1f4505ee1028418829b05340bd4255824a278a128c6a112d1084e1d982130aee0d7a127c181156909261ed829f072109162d582010ba1090e100821105d908d6903801683bb19e450841d58a0627aa0e1c9970915067e358896883170ffc4f4417796c22d142b08b5082eb1adc35a80d8828b1c7c8ad863b03d636fa09fc72f0da21caa09dca3f1496158452d4137a386292a097c56b0791048e47a85d48117022c57f411b96c62f1a045c08b1619044e0c089ec81eb03d45868713165103d638a871717e9006640c8018817b49ec5dd40b997f2308c2b08bd0816f306450581f31729022e2b08b1c80db1a8433c8ff70cde1bd433b402b9406279c2b089f2804b1f4c00b400580561c7c002834b07b234f438483ad11d2119499b89f7225200d42f7855b12ea0e5a002c02b07620eb401580050e3e00941a4827125c24a441608dc700da1a9c9af8db928ba0a0c122823712f2262a036c025069201b4002808b016e0eb401582710e3e371c1608709017a047405c824303aa36aa05cc899005502de015852322360e6a012c3ad016e0f9c0458493004a157401540b78172022c03683ad000a02dc1f290a911220d341a7811d13ee07544078036816f00ac04583ad022602dc8ae85af08de377205bc0b900da0014015871f011602dc08e812f027e07546b780f5101e268a07ac08b075a00ac3848bd90486048a05bc11300da00ac04583ad1532203c05b834f132a03d205bc08b022602dc03683ad00561c7c54c880f06e20dcc39e8243049e26545ea81370b5e046c2228ddc826f291c7e5411b82e22b148b88fef0f1e12fa07ac28305ea0a1c13780c11d6e0be205ccddb0117001403683ad00561c7c045827107fe371c05c811b01ea04740ea839b26be14b208dd15d168216c207ac08b075a02f683b802b04e21c7c6e3811326be0e844ca40b98116487403683ad01ea00aa045c00500da0eb401581131b26022c1f387ed266e10bc50b9395067208dc2a082490236124c012408b811601b41d680050172224408e885e8173044c002806d011600ac6c983ad016e062c318885f023a114405c80bd13ee0ddc11b811b1532268a08dc6fd0dfe273422384750d1a121c4f084f114ca1b345ce40bd817201b4089802b1b261c7c1d683690a4e0bd205cc005011601b4089802b016e062c42f811d15d218c438f83ad0e120dc41b9873d046e093c29381dd014611242af8a1b087605da05bc02b02261912045c3ad028a0eb40a188911a96050c09b8143075a0c84036889100561c7c089870906e20dcc380873d049e35bc293811502363f2c2d884df0ed501b6015806d011637cc234408b805602dc996808a816f00ac0368113092e0ff400289051b2d022e03683ad04c200ac39183490e1209c497081130116371c05b8f1b092e0ff490e819f000a365c05e882b10ae236c4d08961134e404c0c0828f061e38aa05bc5ed0d620e4c69284310a59022e036802b06920eb49488005011615b40a180231316152405c907680db044c05b806d07324cda036c0b707ce00ac38f83ad022642ac09d8175069e01b209ac3431f0502de01587f3000a044c456871f075a02dc3088df3082e169c40780091f96078c94d852b132a0a1a05bcae1016e28c44ec8aef166a2e2c52c8b9c816f04d457084510a82070c11a937d0a0a08449c280b705e908d62bc8a13221e303a0e1ca2f061e102c0d5c1ed26f9064e358946b004e0a64214418b800a00ac1d68251236e4a5439e843b06ee04743bd4135a2ba16ac200851127ed01b6216818b038501562b7873680570ebc01583d90e123fac015834b266e00ac474819300da00ac1a583d9000a044c09a823500aa0eb41b8836f023a08dc76d817d0c1222a40d58c25243e307a11ac19300560d2c1ec8d3d075a11941b88035072e169c6d3419395ee00aa09acef5005501b699d802b80561fb4015921d005604ec002802b1b4604d403683e725fa064c1d6837106ee009437f8339046e08d4250859502fa15041248439243e3f44594424996de299c8808c30846b) (ReplayFast.packedGroup 6 0x1e143e78183092a0ee432b865927ba39120bcd0c11cb1023e10283b302e207ac1e881a1065e3da43ac875b0f821d9c0fb8179010206dc62a892509fe13a4724808f1b8a108c8608dcc82f307dc7b4875b0ece1d641e8820503420c8c18e817928a61d1c156823303a61442119c08f1b6d074e27f878300ba074c0c1903b07720bbc119808f1b810ab610283b31c9105e60fb8f690ec61f6c10283b302f2157c0f583d10b320cbc03f8c55124a131427482ad1cae16fc27942ad86460ecc1028f690ec61f6c3ac87cd0f820c747238e4b084650dc24a86570d1e196427a8e4526fa0ab20fbcf690ebe1e441d981a1080607dc40181cd1c0e3da43af87910342100c401875b0ece1d643e08205076605c40f583d1065e02040db8c55124a13a4708808f1b6a36c421190c11b6514460478dae89ff023c6e7449b8d8213d2218c0e301ce38221e8c08509ca0be60f58c5481970204065893885ab10c450f424987c62482117ce930e5506f634485e7049201c20c7c497031503be2b5870708a608bc28285d5025e4e5c7d2849b0dfe17345bc804d206a06f41f580ef05aa0b3447882f9031e24b2015c3d100550c2e185840489ef278c0a942ada6c60ab2239c07f28f1116602b84590591111e068914e86df111c1b783dd227a0b241038bb0888f089427b8679088e1abc154444789ee3f3c1ee82250106111c28184730312103416444f7a6c64f5a239d13d0f4a08a2223c683044a416c90c436f844a0aa487893d70d4a29ea164c225000a09620ccd155224610ec11b85a4814f029c59782c9014e2cbc1b7889b1179029e0cc80a708762c94252867d10fa4a1c59440a78d7e066405389d1164a129433e93af145a128443e921f165106660cc89d105bb11540f2c36f094a4ebc23941998342115403740a7814e2c74002819914f22c3428c85231e122bfa0ccc1a1165e13dc21d905d094a19f443e8b29088e1d040cc8fd909fd066627b843b283e41740f2866905ba066438092870e0a2c9216ec4f708760b7427f44478cfa129443e8b29165e13dc21d844709ff4a1c59244f7a83e41740f2817d094a19f445d93111dc2451c07980d9000a1adc53c867305120a9482a8ae2814f068405344d99eb62b8a057d0730dfa02ba20cc4190b81130e08e82f2894f129c57f44bd876642b2253c5611619128e3478868894308ec250442d8d9210b432e44a1800a29e2249c0c3018210021e0c7790f82155c26a83c123ad10ce2198b68803b00c400e8258890b1eec4d042478d1217ac123861689071c0c69844498ada1122239c6870bce01c4252854488df1584234c59b08c9113e34089bd27e6113c01b4463971a118a232c51d1145118e22788170ed911463878aa48893041c4b98a5f12a5111e2f3838a888b284c0928bd088732f340928a0e886328fc09289b286a7060455b424186a60902217c23b28c110b6278848f1d7910ae56a8647159d10a65609227153d0c861908036848309044c840138026130220cc1a31eb9105611d83ae87cf1d5c55543e580a609621efc5170d06025c81943d98a0a19f425d849b091e021c2c085d303610f2e36984be8793020c03f82de876b081c7d042ed85da141c1da424f8dee1bec12743b583fa0bb41d8c67d20b50e6604e926485db0bb428282ed009e081ca078398875b09641128fc887330bb4397864d27190d96251803685db17e4027800505da4c3c6f8800505da193470743179ebe3f4a176c1fd009e1cbc2af839901420c5c4d6813d05d90c5e1598acb062e09ec1b2436f8cfa0f74956836e86cb36143f88de4817b2c0c05e412d809e08141b28017075a013c1b28205002e008c1d9812c875f455c30243a98b5a501a096c67d07c60fbc7d284191dd23abc17b83f5075e0ea4018812d114e127c6b343af8cfa3ba477581dd12710eb634583ef1dd23acc05090b5287e042c1d4d3d107161d1c82e43938b5a1ae48ad4375989a3d6463442a7a3e2433c1538036827304e49ab436f894a4e8a10ad12110fe085427e8c9086db0c8c0bdc3e3076605ea1a6cf5b1e163d4a19cc3f507e6324443a86f50d45093e33b81d883bb19f40ba8a26809f001412781fd03ba0ce402792a705e9013e19c81dd03fa013c127815b0c9a008c33e834d28d20a9c95a89b1149249a451e835b8ae211821a6c6490c9a0d3219cc1fd009e093c0ad80230cfa2b34a34871f054a178c1b741dd83fa013c127815b0bf2193432481dd139e280419c846714550ce632685f904764b6c1c9836d1bf1093e1278339009e0d6c0fe815b0c8a193439285f904a644ac08e8125128a282219cc04f0bf219341ad81fd01921914500425588a64e1a127c04f0c9219340fe825503ba032412741dd83fa29dc53981dd1ba509560fe80c9137d093e54084d9049e3f42027d131067251640fe804f0752453c11b82f504aa0dd217ac67d07b60a7c18b809f01320bd403f898715861aa40ba849f0ce50dd6a2c837514410ea60fe89a908ce47a44e5404f8762013c19c83ad075e07f433e837513c604944698af303021cac82a83a926310ec60fe867d094a21f43cc43af93c6219453a811d0a6e10ec2af854913890eb61c889cf249a0dd457e43a9851251a212fc23706e5013e0fe8399009e0a7c7fb83fb07f2127c0b5404f873207f4164804f04be1e62027c04f0a16)) (q (ReplayFast.packedGroup 6 0x7fc24e80850e7e1a0c2d786af03a901463418051094a065404f41d38e12465a0cac3cd0b1a1cfc38481fe813f1a0c04c8051094a29fc1508083013e1a0c2d785032399027e2c881ff0de2465a028c68300a20f1c39f405181061a0c378860d00a2027c25f40518de218340418051013f0fe428140518de24e8c04c86831eea014204cc68307b6027c0e98195227a1fcc1a8832703b20b8c16d8099052e2af428186d883b3074c34183db227a1fcc1a88195013e076414b82cb0551076619383db06a21a0c16f8099124a1b5a0e9c09f093a02140f5831b1f69027e0ec928f0922163c378852903a6027c19041d387b6065434184bf0796074c28141d9872e00140ff40a7814e2c4a0e3cb2f0c8e2c920cfc3f3033d06f612681bc80df0794037404d955601349358a9c822b0094395404da61e0af45638707137e013c0ec8ab5009a054c0e38a8f01520fb450e8f1b150204540c0828f073e38b2026c2bf157e013422982d10ada041a026c2bf157e15ac026939685a30afc55f82d10cfa14142b5834685a3221c15e8ac7009e0afc55f867d0bda14543f585050976127c6cb42bf857a2b1c02780d107cd0af615e888708910af65558abf170a117c012897e83b3071c54781d9158e0fc402741d98a46117c4a9806f08e1071e0e386f50e420bb48bb8ac6838f0b4455f8403110e0dc4077419f8bca19ec0cf90ef0c2504ce3178de2823f147408f402d87d202840e38870803700b4041801b010a096433f8674804300d40108258802b276c00a40e981ca0a4c01f8f76817302f405c40dfa322001454a82bd15ea037c51b82bf01d2119c5dc8133176e4a9c0de4133857a2efc096813281d30afc32b8bbf057a2bd40028a9501be2cec1b98b7322623d3c0ec8407080a2edc0748e910c9a08e43d443739676001454a82bd15ea2efc0968bb703b344c40ec8f4e857f2efc15e85f115e90af65df80d10e561c3c5d040dfa322001454a80df177e07f457a92b501762eda06fc0df07ee2cea06fc3731776037c7a782370476481c5db40df800a2a52022c30f051e195c00b86cb057a1cac34886930dc6474c15f83c3008a037a1b9cba10cae46a41058bbe82670dcc5de81330c9246445df413389b608dc11d8a371b861a141ed8327177604cc902437396e6488c5df837323522bd21b9c64709b608f411c823b046e4a1c2ec890d12220cec38a91e52256108408187510f560dcc59d8fd1080a101c1c0831103461e321b9c695146e0ee4148930506e62eea214c3fd1f9510667e18fd287a705d431243d18cf6416a1d0ce5d08510e3e3de8fd283f31f8c3c981f8861b133424d43099fda4b0a17ccc7f0e7d0bbe381875c8553140c25f423381a251620e3c893038d07ee0c8880883b308dc11a41d59ae207520d5cb51175641645564183a4ae2b520bfc1f308161a7c944417982f2283c0ec8bcd02fe060c0028acf087237f421d8b7d010e06ac0d841838306307c0bc82a883b305fc1198b6b07b6362a0bfc17902fe0014567843904662dac89583f7165105fe4cc81fb03062e6c53181d9061e0c341848005159e05e45078993035a4e6c1b083670dce0474303843b21162fd46069417183e3a3420c8f5d098e05fc3ea41d9830610145cd417983b2060c5cd8179185e438c53141d983060014567823316d62e6c1fb88dd165105e60bc823316d61d740028acf04662dac1ee82ef07ee2ca419d83f90cf21a844cc86ed0dde1d240ec866f09ca0f4c534911c85df08cc5b583fb02f226649b1868505de1bb419383f910ea03143a642ef82f208cc3ae8b6a82f305e40c18b9b10a230bc8718a63055b101c20281ed060e42d495f80ce83ef07dc20342a9941e3bdc5cd42338466283c0028acf067a49341b189571799016e7a78237080a0b5c183828900b508ce1198183173600145678265867a3d3c46b8362846700145678233184e4e6c7a742338466298c0c18265173508ce3438a63000a2b3c19e83b91332113c01886af055209441194265a1c630ba119d101185907de0f6834c83a70a5c16f418383060fbc5b54183800a2b3c0fb8a0f0306074c34483f116520d0c1f09135249a2f320fbc24903a7099450781d3181a06040028f53159d074e0c181f7179a0f840e9867f226907de0bc818303a619fc1f083f1165207dc599858b046644aa132c36d030508ce0c18999023a081443d8c9083ef14bc0fb41d3985a309c2ed83f116520d0c11981d3179a146c5fa423381ea1baa0e9c3a10307060c4cc81d303f7118c613418382f22f340c181f78c5e10e45fa85c71e01074e5318005159e0fc495a8b288307298c0bc83f11652092495a8c2682f3001456740cb93a2049457f40b389be144a02dc68500b500562158ac8800f135c31381fb22fe005400385c908d9023e102831d011e07ac06589068157038c7b18f6a811f02ac04782050766355a055c08f076602ac6bd914302f102ae04783b30e8e02ac6c3861f1b0902ae0f583b30166023c0d08403286e1f1c3e487911e46060c6bf8f1f039e02ac6a3418383063c7c6bf418386f202d40e782651a8e0e3c6b1417989d20be2059c08f07a20ecc6be408f83d6023c1f880ab9fbe02ca047c1eb07a208141d981a1064605c404780ab01c6037407384311cae372403f81b718aa387427484ed1ca6396c21181790f86) (q (ReplayFast.packedGroup 6 0x5940fd81b9133d05960528164837302940d08111209e19444c4416582ca257a078c0a501e223620b2c0a5087102c605280b1117203c41fb88d881e30294002920d111502c6052842b014a02c442a80a500fa01ec078899f2086109c4c440f1814a483446c833b275207ec4c4895f08ce06b438a850f134a42c494383630a32147421d811d0a8e249a058c0a500f201ec20782b326c6029479a92b5046e481c4c440a587ce4dec17780a4815b22fc9068860814b120c38181a1014a02c4056807500f201ec002871903724c240b2823125863efc172832903c238d407884930582003c70b838d095e12a4719857d0b7207e42d0438d83c201e403d86650d4212bc4008e331c5616e44738843061e25c2078c3ff01e10ca63358f1a81e301d406c837900f201ec0f08e2d128203c41c3838510c508c603c807b02ca120c0dc823103c20ca42578e330e8e38e40f59309000a01d404b84b301b20e5c17b83fd1c561b14427899b110a0e4488088d0865306e4241816504621d1c03d80791c720014194884d0ce10ca603c807b0bda06b4a168e2f0c3e38da118d3090e321c0c0f5945f287505960dc871909061c0c0b28f1b0cd64b0c194943a82cb06e41d2816500ee01ec7df81e3074e10020dcc0050e060e340dc8483000a01e403e807b1c623c6c17e8231109a323a118c07d00f201ec71884831dce08c47548e290ee206b438c870300f201f42198e3f0c4639021d2c0050e0606e60dc884d0e7d0e3603b807d00f637641c683a521710e9e1d38dd6874b0e946f0444fa0e60d641fd83d288930014430444792be10e603c807d0b0a147c4a4442b800a222a207d05511b10f9e0028f0d11160fbc90688d887370e6c1ea945887370e6c1eac0d105d90e6e3978233000a0f542b289b5000a39741cd92f084670bb40028233029d0f560d0804f01a251641ea8237000a10ac39543d58342111c027436587aa053a1aad2a1029d0d4e1a98a82869f1cac1a78f3513b5085e0428364831f3d3c5a2415598ee1cfa089c40f06bd02f60fe83f1017a07f42af8155042e00141aa81fd0416157c00b811300fe021443583f70ffe24fc4a188c31e9e011411b883f12e6407c5908936822702f41aa855f03fa1c845b8859900ce082c00b872b0dc21c340d38583031e0fdc5a58d590225085e0fe80bd06aa082c00b88e50e56085c0c7c18f04230844286943286ab082c0028431017a005c0fe843906aa24dc39587b10ccd0d561f3886b0e561ec41aa43e787fe1cac891915513c61c3411b853707ce24245d283a3092e09c46c8827c887310c400b8beb174e214c0a94417802e105a218c44b017b10c405e8de3000a1c941d08017103e08ba05ec1fd086202f400287250742005c891915504161cac4f182370e1a14dc4628ba4886307f4210c005002e251408e84f7128a047400280170842448c11b872b13c610ae4628354884310844a2811d000a005c39589e308a11086002855f002e25cc11b872b045e45141aa4417845e054a1f6c005059d0f9e549945914650f567ad82bc869f2804326834e87a351dc50543cd9412520ca4343cb8c9a05e21e3c06701920f7a1cbcaeb01b20bdc36c43738d0a48ba1b8cf5303463d6a1b5c2e7043a43621a3c68f113e4a1c79086c90a36147c3df431b880a3d3c183823724e20b6a184c05111790bfe6b6846281eb306c07a42cf809a2b5211ac7111e6a08dc11a42c3846e04748e54235846a1caa0a7c2c304ea2afc178814e84eb09d41f882c284eb053c13a8ab9059e2b049ea831a859f053c13a8ab905860c8c316824d0e6509d6161812d04e90b0e8c882cf05862b02167c2cf1576053c33f8347057a51a4144830915823a4417f8a6e8613053c33f82cf157646a41844347859e2aec233814e86131ac4a34846705320c22190c86f029e0b3c4778aba859f0b3c0a791911582192c00b8837157d0b3e8c891e91581053e0a78275a3222b020a7c275059e053c55d870d06420cae2f385548643231c55f42cf802e053c1674275829e2aec386827486374a7c55d42759eae2ae20a7c27503fa21bc476814f157209d4537871120da2afa13ad45d0585053e18d8abf0bca1c9438f82c30cf651a435891fd064208d4012863d08f611f422c82750742053a190c321226229ba0cfc3ef033d0c8616186b125d10c6e4378d548587005c16142ff81a20b0a168c5232116451c24c81b7283d0b3e8f48aba85871cac3878aa2857f08ec16142bd857a2b741678e99057d0b3e167855f05a245845b042d1857a17c456e42cf859e0b446b58b5a85a30afc15e82ec859f1f9c15fd19116c10af615e91a916c10af60689229168d0a864eb89d9142a27045098a0b085e26ca033c0670aee26ba033c2a10aee019a154c3f916990a9606e90d315a10a866f982a1060a1d0c2f142a1882e1bdc2d3858f285a20842e584ab091100a60148ad481f703644cb80fa83a7074c516429780a21df2100c4e921bd079681a8df683b30dac6e541958aae25b204fc1950a165004a0692d9224a027c34087de83ab032c53c41958a16080410889b7224a2baa04fc50b07a1026615283ea80a30144195805101321a0c04f81950d5e0fec0ea82ff0a05075634182ce832b06440ca917483a71284592409f8d0601440e981ff0b1a027c0cac73b0de60f5204fc68303a6) (ReplayFast.packedGroup 6 0x51644d815b0ab205440a2923f146a0e6c5d6415187fa1c84341850708e60ffc45b8823078e03620a2cbfd04662932081cc0705da03440818bb30e5e158c5ed412f96be0a52081c005156a259c5ab40a182061a1c2aa850702a24c9406489b8808b01141ed8921025e301c1fb82ec808b00140508045025f03241fb81fc822b35c47da4045980e0f5402240a18142040e8a28c0b0e1a115408a40a18e0a4d6c6ef4045956a294ca2c8c06804b00946af804480fb1c149038bdf0dfa1bd42f487812682182a022c025008a01f405081030c9a076a081c1a7019a07f40c982b8814302845fe8f0317ad02860f0864d05da028408183f713c6255c58c8b388207193414a40a18c9a0a540f0864d229e08dc53a82ed0abe159c7ad811d24464e5c4628bae80fb25ec6af807d07e2097c00b864d0c9605146014045804a464402280a107de2d62050c1e11e9e08dc1a54045a32200940f08045020608dc17a8b59067a0d8c0818237171625840bf829d014204440978125176a116c22640a19716040c11b82f516b204740bf828903ae19fc17180a113f604944a28bb483af258418383251d222c4c1bb8c0125ca00b44fd417f85ea2d649228c090cfe2584a348179250e10ec0978fbb05c20c1c192817f18020ddc9528b1282ff4b9405089fa825f0474088812525da2ed2022d191004a078402281039e9e2d6479a82c0808b46440f0804518122e2c0818289181e176c11b8663091e1a2c09781990142233c30081d7023a37f45da412f93f604bc5da905924c60b045ac412f8d1615c409784530982152460082cd02fd075e2b88453020e2d52081d19103c201146048237181e2e2c0818b5903ae2c4c46281790c8e450434791390d921b2c21d848f09e20c1c0f241d7867a0d8c08e84071fa207b41b8817d03ae27ea081d191181e07840228c09047208f42ed82b307720fdc589833b22560874081865d20861a4c14887ab0f3e460410f86e106fd087e2ed821e8207303c895833b008a302411c823d0bb6040c10fd35317b9040e026895b0dc2040c212874f0f3a087c9a4918106fd087e10f837e843b191c8a0868f2272227c36485350f7d01160268c0f12b60acc2fc93d502f24c140228b5922720fdc589833b1e6a44ac44f8049043a08fc0818425201d0116344833d1e9e0d8c11b8427023a27ec82c8bb50ae2390a012d1910452009402242c187ee2c4a022cb8b21c62952012c229004a078402283f722a207f41188b0f2262192c601931728b508c647e81fc808b08a401281e1008a293c40a82371e6a0fdc51240458c9a1cac3878a40804b46440f08045004a29546048b59171608ec1878f3527a6487c5898c0f28ba05e2022d19103c2009411891511712253c5a982c123d2300c570804518090b0606880170c9619146014231949e08c4176922328ba2942118c20b1481009640a8237004a29545ac8b8b061e4f4c47e8c0e845307848c883ef0451009640a8237004a08ba114c229102a08dc118402588aa0092118c3f11e9e3cd456d4229845230241f8825f002e192c1188c028573300c325825fa2622c3a114c229025a3b1a118c6b128b6271c1f78ea884530e7c1f7822914aa449c5ac42298c9a453ca2c8237113207e69118a5083c300148c88ab703f207820fdd1e9156107e6002864d0c962abc8a28ab083c346440028ab703c21c3c55041e1800a46443958ab683b7069c395417f823a05fa0dcc51b214246920d7c1af05720aec66941af995a0adc65741ad98c6336415b8ce8833f076c6a8416585fa020c4b5943881e3005c218872881630fcc1c980d880f7019c60c407984be492203bd24d0dd2496a03ac11d0059013603b804d019a1c340d6945d0161013603b804d00ea1c44395864b035a451403c804d00ee01d4388872b0c9606b4326807b0162119c423407980f242240264075809a01ec058807900ea22ac0de9089105d01d61768076809b02c403b8075009a22cc33c81651156488c0784165809a22cc03b809f114a3c0c44e404d8162032403b8165035a488c0588005130602ec026416580ee01ec0588165000a119c026884f256a08d44c14165816201d4476407b80ee01e403d888f0e221cac20280b100f201dc183822911a20c3c3268833248a232203dc07b1d220014906885a81e31f2c0d6407d87e204b203cc07700fa03c40968079126a3c0c109896480f301f403c80050e0a21348af407981e2001403c807b02ca216c42e83430785059603b807d01e204b490b816501e201dc6af81af0e22067c90688d0833f01f403b872b002e192c0cf81ac835f01e403d9055111d059696e807c81e30fc403ec07700fa0344395870f11c501f6224889500ee01f411a88ea80fb01dc44a871100fa41b447d40b180ee029600b80bd0e5d01f603b807900f601f447582ed000a218482a83f7117d01f6224807d101a01e403d9055117e0f7489e407d800a218403e8077014a02b6068822e80fb0014430807d11ce027c475823b0c6a20e203ec237000a218403e807b016223ac11d9043107223dc6e180ac81630014430807716be1c9c46f40a5834201dc02781fd065623aa03bd191088e0f9c48180a5105201e403b81af208e04744bb8e21124e411421540a5814a03c442a80b107ce240c03b807b1276269404f8989212610aa078c0a501e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2f444188bc7079a487c11e834680a3018c0dc87190dea1bb408c80df17a603240288feb178e2d1409b9127147d04de38c86ed0152044477b815a82331c6409b8119184904de03181b90dee4ff41d48719017a04645f3851b0a76049409b8a02823306e403186f727fa07e41d480bd0e3204645fc8c310a3614ec2228137872a045208cc1b901d6018c38c871f02f202f437686f70676227c28d8bfb00a22d4408c8d31026d04664f992dd024a20945c340eb80c615f40dc8719017a1c8457f80a70e321c7c0bc85df0e422c3428d870b02ee37d47d18ae2819303ac9f040638e322a1c0dc871f02f21c84064818f0416046403181e482332a1c7d78b0c80c71c6438f81790192063c10581b9017a1c841048aff1626166c0f08119067a2b8c57f80cb00c611920f0c7190e3e05e4064818f04162a1c0f0420b8bb2177c614420983721c64543833b03c31c2c37540c98dea19f485181e10e322a1c0dc871f02f21c840648b2f17f641e461541e18e322a1c0dc871f02f21c8438586f503c22bfc19d820921622f1a104c67d2145078635f8719150e06e438f81790e421c2c0f08b0d24c22fbc104926313e5082638c8427049201160228b8683c319f438c8a8703721c7c0bc80bd0e421c2c0f08209181211a460c42098cfa1bd485141e18bb23b74012843b03c207942cd925b24c227449ae93ae83cb4d4c58e41e183c24d4452d41e18cfa11ba0dcc7190e3e05e4002814f155a2a7c0dc82cf03ca2b240f08a1f255e054c33e81f908de2ada0fcc6f50dee0e2c3a0905c83c31c6438f8179000a2ab4564888d0e4229e438581e10d160f6c251921f02a608dc0fc41e58e32001454f8aad0a3602f437a88a10a7106e638c8005153e2ab405e86f503ca06e456441e5800a1c64355871f017a1c8438580c902f22a7c556851b14f207940fdc83b15050796556814f26c6270496e8051152249f455b41e195060d0c28d90b083b72fe422290b2814f029c5964177961a22c44e8414da4c6280a05ec719029a078405e81db02761c7c0bc8ad7031e046c323800507421c84045833b108207940ad80df1756487c11b823d068e02e433f81f902ee4a9477b811083f31bd437c91c9053e0e745808d9083cb1c640a680bd031e046c38f817915ae4a1c38c80bd031e046c00283a10e42022c19d871f02f21c2c29890b083c31c6405e81db071204ea0edc719029a2b5c05e818f023600141d0871f26a205e20c7c6f5106102f638c800507421c8405e82ed0efe02ec6f1414d8e42053405e82ed0656378a0a6c719000a0e84390814d094e0cec385818f0236032405c938322560d84299823704762eac51f854b064e0e0a0c7c6f50aa9053638c86f5029a155460c414d81be1c645f3851b0e422c7438f8179000a4a141d0412d85460eaa078c12d1abe02b40968687029a0fbc00b818f256603c20a6c8fd02590426084814c83af03540ee41a787c608247758097222504ce6f1872c825b02b405283b3025a15c4089831e825b04b409981a683ab374439541a7825a4ce2047c08f02f5064e6e8834e831f02f435d40f181e2001438787112606105c56c93c1144505fe389826082971b5c0a5874882b7056c0bf80ad16f505fe8d4815b82b605fc5728005046a2a120bfcb7505da056e8c88b7a81eb0cac01781fd000a027c17f817902b62bfc53c8b2d0bbe03d4586851b1e023e8c0ea936315c5056e340817f02b610ec8d286f5019a186411b8005065600bc0fe809f1e6a0c840a98a91111a2ab428d889f06862a0c9b183fb138235c491b91c082ff0bfc002832b005e07f454f8a3f17a20cec44f93c1150e01445a2415b85fe0cac01781fd013e063c29f923302b64d8c0c9817f1dba2fe20c9cedd1495063e002832b005e07f49f2853882ff3b749e08b5082b70cec4f98e030889054606680d915d60bdc36b402fa3520ff4390832b0d024c9413f83a3137a15fc1fb89df0fa200bc03f808500462da473f8d851cde39f46f2838f041612120a2cbe723822e1a066c6ad18421b52056c0cd0e1e1c340028145015a2a9c8a28aa4815b034439780bd28ba054406680d10e5e02f4386870f0dc60abc1bb80c3015a2e94544924d13d902b6068872f028a0334333855f0159054606680d10e5e0514386870f02a2199c5f085670c2a2e920a8c0d1121608ba0a2c145019a1c3c068872f017a0014386945d154d0516068872f017a5174068872f019a1c3438786e30dbe0d8c2af811d0c0610ec29b8549174902b64b98237015903ae0028a9f049a08dc04f80eb13ce0dbc1289363031d03ae0d08dde809b0134075412f809a10da02fc04d00bd040e02687a081df01347a140a1809a1d2a03ec04d0ea101165fd90e314950096012804500fa4644608407d81921a0c0128045232201f42b88d3480fb25843e584cb12c21f2c6008bb517ba2a1c2b085390876141c50c404580fa4b74022407d808a01f41eb83f1025a2484603407d87e2001455a812d1622301c12489f901de2ffc050807c81df2d7c79a912b05862eca050cb57000a521455a4045808a001405081030d061564077886d0f9607ea077c5590a0e1a0c09784730f960d2400282ed0d06141c23980ef07361f2c89a8aed0ab2051416981f8828b263c210872e825f15640a2815128b21aac51a812f135505465d6812f13e9) (ReplayFast.packedGroup 6 0x33846358959090a17c420c409d9bc6046a04dc73b0e7231446558c6b1a063d640b681a905f1025e0d18c9880ef31443f88c6a801b1bb403b82010e0e002403b86ed001a139c2728748801b02742af80770e0a1c0c00685e109be13b42438a07087605e404b87e10182146c05e40979a5a344c3138097199d003604e855f00ee026c06a86f10b1e0034243843b09de1ce4992870302f21c1c5438025018a02bc0609140818b34ac060c5390fc10036376800c813b01dc06a86ed013a03ac245800d801a1d2204ec4df274d026e06a80c501ae14042bb89dd081101de03b85771a8a1f6404d90130632365a03bc09b060e1c0c04e8d711b2201dc07889472026036c07c80c1020604162028b8e82071c0c2cc83070e0a16d49168103080a2e52081c5990e06191c0bc80270e121c0c3838307080a056c54888ff170e28c45ce8edd2166202c2cf859d051a10fc21e81210516040a060c703060e10145cf40a19522041457740778e0e002404d809d1ae2364418387030e121c1480980f901424354060827904f601dc3a38cbb080a074c5488b95020b4ad451840778e061c1c18386ef0dda1cec39c87090e9218f42d8869d1bce157c0b6807705f203ee202884a80ef1c143818709002a1f8403b83d081831c0c0608d0081431c0c1d180a10183340c67e8747080a34143608b9e81430e8c680409d87fe0304069809b060e1c0c38386f1013a09e413d8947200607ac0f185910142002401280e3080a2e1a071c70700121c2438183fb0e76166c0a780df163a0af49d6871720b2280c6bb811d021e38f2057c7050e06049c5f740a183d6078c38287031952322c6278d2b199a32ec64b80e31ed600fc10d81050eb21d6c3b08f7301421de43aa87dd06f60df43d78521015e03c63838008815f255411f8b9521c6195204ec9470182034c80181eb06be027423f84811886321c6808cf919ee13540ca409d83d6078c38187070e12310c6508c871a02324c67e80e31ed616e43ac875f029e037c3bc81851e5e1ebc0d092690299026e04d83b307e203541978323063a1bb404e80eb015e0034480874881d71bb410040af988633f44c087630fb61d6407380d51a0633e424380af00620574643830d078234142768d00815f1c1438493930ee9027606a84771662281a04dc32f192102669c48366812f09e4681406386e2101a016c33d06c63d3c08e82370059016602c800923222f4202cc00502a600248c881db18450026052800911fa016404c8029000a02b408c8063009e27f2031c725012e018c1298b5f0799025e02789f1152d01668a280a528ba0162004c099015a0bb408f8097001234ba04bc0ad03fa026409b88fd15f5020604180851ffd002608a800907ba089c056809b000a103495d825880b30264176811e8013002408a80ad08ae06440fe808107ba016409c4081813a19f41ee805707322ec415484c0801304540c68081015a0bb409b81fd000a18cc0048237054e1ac42698705032500260788099015a0bb409b8115013607f40758081031a18cc0c483dd0e4a0a9c35b86b50d6205d404b84d300120cb40578eb704f20724681811d027e23341e640af94d203ea004c0970cfa085c13984bf00120a0204dc1fd053e0f7433f809b05c22b2c192824b026602bc042844e82670a7c1ee867f01360b841258acb064a0204099409b80fe025404d844f026706340c483d2822b026405682ed022a047e9aa8132822b045405682dd03f9045608a8427022a04dc05682ed02d6052c39687111bf2047c587416b813202b41768de2827f1c94a1783cd0c96159c60b41158e4a026409b80ad03fa0bb408a814b15c23744396813f285e192c60b414b813202b417682c4827f1c942b383cd027d04de05681fd005204663508ff50cf2052a02cc1b50366016204cd37f01310456056823081d71c1433d917481930ff41ff806702d60f7a04cc0ad009e08c407893550a0a1cb42af896f1c9e1752031c04f03a900a604c805100521bd4376800522923e942828577121e1f641da81d700c5026604c8050817b2fec3238bee81331c841094029805201441c4809909fa143432d409980a200a43a2925480531c840fe80bd00a2019c38c8a870e3e05e4002870b0dda026435f80c914f22b245488029002a4cbc50f868b0b0e07ea064c1fd02f2082c06491e5164903260fe81790416498432381fd0af22bbc347932f250e28b421d842c81331c6439081fd00a20264376813701921a2c2c3873f0222049489584d88193026402880670e321c840fe8a87017a1bb409b80c90a16045421d83b501d5045602886ed1fd61a0c2859125030e04640df92d9281a16a408a411980a21bb40338118826f019c00282cf0c6a214408cc577111103ae6378888819330ac59792b514cd02f622580508133063c0288067000a1c64390871f0e1602640bc8a87153e2bfc9308bc681331c840fe870b0e56014438f871906d20f32031c17501b2433c14c809880a3014405e904a80a31c6437a81b900c607e407580c900a2046438c86f5026e20c45f741378e321c7c9208178823320c4614405181920144075806303f206e438c871f02f21c2c08c924b17f1046638c871f02f2191c2ec833b0e164984957851b149649340cc89f28193014435f81b901d60cec03181f90e321c7c0bc86f51756)) (q (ReplayFast.packedGroup 6 0x3e343ac87c1286e003a023c03318a2000c006847b19e632f400880e51f1a1d643ad87791e5a1d9c2ee8ccf00a6338407486570fde011c69686591a35014e1808cbd001a33cc39d87390456014c07b80f319560b8c63590b71f4e069464c4053810602cc80187a31a5632345548c98808f003467984af01c231aa019cc510006003439d87390c36014c23d820319e600440728f8d0eb61d7c3ca8791285a11e420d80331a820be2019c0330e0e1c2437888f30342011c63581bb036e32ac64c859508260734695922103d63fca029c0030c36122465e800d19e64fb41408e8f19c212dc15a80768083195c0744039862e038201bcc3301d23172010c00d01ca037462f401d801a0a0200dc23b1521004603f8c45009630ea007c4ab1a35000e01c800304ee1bb4377805708f61904078870302f2003c38487050022006c2558739075a19d414c801d18a20b2c6358ccf001a33cc1748d131a36133c3a386391a5632ac0e88628803b0b2c270843b0fc21c243828703002a1cec94b8dfd09860f42008c00308f600e413b87030dda1bbc32080f102f2003c27083050d79003e402882c800f1c1438181c6800700e413b8003000e008c01c800f02ce00441d18fbd0066386a008c16302ce1bbc376873b0c7a0e8c85f9347217e1c1438187070e12079c70d83051f62007409180f30566022c62b802a801f000c003800f023a008c0068cc3198a30f46408ea30eb21f0400887e10a6e332c23f8cc7078220f4666874719a1004637786ed0041003e001811d000e008c37786ed002200840068c8505d230dc01e87030fc2003c23f8c890c4640340bc804f0442442a008c003023a001c01186ef0dda0044010c6410c7a11fc0e040118006001c01c87050e061c1c38480150fc2003c23f816f002200240bc40118c4618746238d07194614d47d784b4801f047401186ef0e061ce4244817309ba03dc007896b0ce2005c0bc86211a5214dc6864003800e000c38187050e12494c00a4003800e00e400687050dde1bb43818707010a11fc13b863d000605840b4801119de321464f87470b9e008467840118072001c042847f04ee000c0b481610dde1bb431e87050e061c1c0088c4d186e30e43a385cf189e008656b809d0b6e153c3268be6802300e4003808508fe11d413b800302d2058402986ef0dda18f430d8023046e3a8c3ac875f1e5a1e4401082b300ba004411282cb006e042c04587470e061c1c38480408117329c1ba8c69034a3252008c0e5001a1cec39c82df19ba33046418c9d01e615a40e7801103d224942a78cde80bb008c006873b0e061c1c39c870905121e6c16f8ccb01e62494020c5cf06ce0e82010c0e502d2058402987050e061c1c384801d074609640ec8219034215a46658c81193613442d983a1013a0bb4895808a80071bbc376863d0c36003438287390e1230d463a8c7918e240b417487591e5a1e6c1318c730432000c90d87870981000e15982cb0fe2000a003c039001a1cec39c800708fe080c6288cf31a4e010401082f920561d643ad876707661de47968097001a33cc0b08c8d04ee333c0b48cab0fea0de407281cf05d2017438380b102ae1ebc07e8c9903b206dc85c81a118d6023467040b18a9e50b46958d1b0e8e40ec6964097801a33cc0b08c8d04ee333c0b48cab05d21bbc376861b0c7a098c00887f70a9e1d1c6954021800e31440068cf301ca080c020847f1a4e00e411b87050e1214dc7c687590eb63cb47928097004209dc7de8ccf0c360ba4027826300223cd40954097800e31441018041001a33cc072847f1a4e3e343ad87950a6e00e404b8fbd0836110204bc73b001a1ce41e4847f1a4e010c101811d18a233cc0728475017a1ddc0d08097191a05cc2a780f71a563fbc0ef80b10f59025e1c38163217e025c65540bd8e76003439c83c901fa22d2003c0390e761ce4628848902da0be400381671919001e689800704ee333a003c00d19e603949e28759078234ac00387471a59021637786ed266500e601c800d0e0a1cec39c8709188633dc02b80bd0446340c9c9847b19f21204042861b0c3e341427083030d7a03142588e1f05bd031667f82b31886003467280e50dde1c1c39c870919f619d41658c6100760f3c2a88c871eb2067c0d08108810b33dc23d808519f103063b18ea2810b003467280e519ee12ac042911119f502f60068284809f0ba46ba902a807300e400687050e761c0c38387390e1233946218d0505d601041428d0304461b0c81691a10eb20acc3e0921b07ca20f4630815519f20adc26e847f19aa33fc17d8537079a2f145e988c105e6013a01cc00d050a02f427087050dde1ce43848223060600e490d82cb095e19d406286bc80730c0c111800d0e0a1cec38187070e721c2406080d504b21e1c1f2803919ca310c6308cd502aa0adc15281a101af002416a40d5801a1cec39c83c905be165c1fd8996818b186c0068ce5188633e467d80410f89030621d91de817b0034382873b0e721c241428637044602f46308ce51886340c81687e10eb611fc3b38cff0a6e05541f282b3203102f611187050e12486c3f786ef0e720b2c2578674815f42d44e0408599ee12dc630407f808200fc658400d80fe00340118d0280ff003404187390dde021433a873b0de6397c011807f0e0609e413d8ccf18a2) (ReplayFast.packedGroup 6 0x3e006816702c633bc2dd8c9e8017158c02140078016000c00687050e061c240038ced1a420054078800f0022006c11d82b51856336c1878e8f073e2e5200dc00d0006002c0038d21001e09dc39d87390072010416d400f800633f4003c00b004200cc00780410e0a1c0c3848037002a03c40bc801b07463cd4003401b81e21c0c3828709002a08ec61583b321c6006a01bc00d19e632f415a8ce0801f00cc010800d0006003c497800b0e761ce401b8403073e3a3c16d803919e632f4670803f05ce1acc7e087b4806f00cc005803700830e8c7474037801a002c39d873900420b6c01c800f197a000c4978f670eb21e9c9f6803680731c1438180f1138500de0068cf3197a3384149803706d6195c69683b9060635cc200403380420034143401b8e0a1c0c384801b17290086005800d04ee008467282771a061b1c38180f10e121c1400a82370e060fdc7a78b6e8043088c00584e2801f003c13b8c42801f002c62880f10e061c140068c410006312c3638c2b0e121cec39c8c3b2712017416d400b801e3144006800300160084007861b0e761ce469080411a5a18dc68984871a0609dc019400b8042003c0018039001618dc6908d2d008300dc65e82771a0500de01f87030e121b1416782eb0e0a1c1c8d0823b001230aa005c00d000600e4497826b0042003c30d87050e1234846898a07090e13243469393204a32f401f902b0eb21d6c3e08755286e346c258803719c2002c0748f21047d00e60078c5080670b8c65e84b1007e40ac68d8f911ef50086007800d19e5003e010800d001e09dc6724021804200340078c41000633b430d8caf1a9a1d8413887dd00650086006800f1882000c67680e70c361cec39c86c119ea18dc6748487004209dc6578d4d007e1d6c818876719d612c462f82e3006e01fc04840378cd63b92010c00d19ca003e30d8003001e008436186c71a4618dc0018d0f090e00344978011007e3d9c818875b1a2e1d9c25880e118cd008630d800f04e20084019c65305da193a010c7e90181004665b827719f9003e0018c4b0d8e186c383800f001231340018c4b0d8e0034382873b0e061ce4384865318561f943e08c4304ee30ec045938908fa0b8c62384b1286e3122007c02300061c0c383855f091611dc56b8b790fb209bc06c4003801a1c1438187070006003c023802100223104626808b050200cc9058c530d862c5461540338006003400780210022310404582810e0a1c0c0788c2b0d8600dc6294011808e003c0108003001a00446778ce7001a32bc30087050e061c1c02940118006003414080330006008400880e5001e3e343b087dd008e1c1438187070072482c02086c3197e343430080538a0a0272020c61b0ca6193c13882ec807300cc00180210022003c38287030e1200543f080f100721b0c1758c2b234208ec0204039801e000c38187050fc21c2400a8033004200e4020d281196100ee32383ca8073003c00187030e0a1f8438480150066011c0108489007200ec0298d0d19ae01043f740538a6e3d6a01dc00d00b900e6001800d004200440728f8d0eb21e9c1b5805d006e338a019c00300420044072800f1f1a1d843ee87b7008e122465c8d090c0200e468c80330076014c3618d290fde387c32b80e919b9014e38287031856065c0688e8f19b900ee30d920b0c9e1b0c69440398006011c65c800f00423424300801101ca3e343ad8795083e110a010c047004212ac68c8047004231340068cef000632e401f902b0eb21f0423d8d110066003c21187c52182186c01b8d28804300e403b8003001e11ec0198053008e008c00687050e061c1c28284fb096e070c01081cb007633a4657803f20622b5c323809c807700840428cb318b6133c01d80ef079e0bac2a68cbf0e8e32ea042c03f20561d643ad87cd0ece038463187c5099e108c30d861f092a3834636403980ee000c00684ab096e32d4675803918c901de03b84ab1891014e37786ed060618ec029407788f6311c21184cf09f6000c61d800d188200cc00784b7186603843b487651e921f348609437092a314c30d865706061af2023c003001a1cec39c847f006601dc2708037008e0b8c16d80f30109022e61d860118890216379873b1b121aa491e404788fe00cc03b8037008e36247724047801e008c03b80470c721c143818707001211fc01980371b120c0c270825b0abe000c278800d0de61cec38486f1050e09c404280f3095e036464886a90b1e078c0128a870aee05b483282a1028a038c2c18c7d034632a2042c70700121c0c03f8a2d0e061c1c0048709143e0cec1bf80838e2e292a03fc00d035e317c62d82b518b900de18184e1001e000c00687050dde1cec38187070e721af4143865700120e1474782db0cea270c25781af18be00dc62d40778dda011c3a4405da7da3a3a029c26704da138a023c47f0066003c001800d0e8e0a1c18086ed0dde18ec011800d0e0a1cec3818739070a02cc74780f305b619c400b8179138606bc0d6861f18d900ce001801c801f003c6288003090200440068cf3197a40ac3ac87c101ca11fc68980330b8a1d1c0638d2d12fa333c1808933016603cc04d82bb18d500ce23f8d130902342c20e8d2b09aa11ac2ab8c8d02ce340a007c6ed1842349c62880030066011c0068cf3197a122468980e5007e))) (q (q (ReplayFast.packedGroup 6 0x15b40068b671416002c5ca8e4f00ce009442c85ce801b004c033856d13161184002800b172a003c006803314b9004e005801300c202dc00584071729004e005800515922e54009801d055a010a00ec0051592282c032801d0027009460c8b6700e62d9c0028ac9005a002c5ca8a5d002600ce8718c2a8027004c0018025178e00a428e801b0b3200cc9ae8ff6806700a4413803e80272d9c0028ac9185200b49e08a5c80170014564898b00d201141f78b670016282c02083e3009a175c1028013183200cc82a813d269d004e10a85a90b560fcc0d380d880170fbc5b3806b00ea01ec01283ef1832068402280051316002c0094075808a01a4001803280e7282ca128bee80d700145649059178d01a6034873505e20fbc2eb8b6714ba0014564817907e22c945f787131852177c48a8fa3227e198c01285190d3501965e381250c1101860028ac900c22d9c0208b95067a10147a7840703da0ef41a682b507d22972030c041172a019c0c883dd008601840328e4f082101861fd83f91316019c02183f7164a001456485ad01b2025454d873080830f8c030804118320db40198d9f0a462f2425c887280c316cc03d405d841a12f202bc0bf1e9d00ce52e8005159230ac2d980331416010c5b3805721c62e5202bc3e3040a0d32019cbc7000a2b2409280328087010c9b14055a322000c0048b8680a7019c0124001800212b2027c001086501360008fa4808f00042d14045800202a2021c00109a501060008fea807f0004a1d403d800234c201cc00126b500de000822c8047000439f402180021c02001c57304aa4c3c01189d3004a00842298571128a050c2a1811d0a32000c343868b0cfa02940098031006e0d9c0e9823b0bfa4d4c5254037875e105401b808303a500de1d7841503a6299419d8896802730a45648a0b16ce204c52e40038042004c4a280230286047417f80028063053c4e08a83284a2ab2009c013076615c401081132269004e5bb84530ae2150c018894502864c3c4e982550282004c2478519023a009401083550b02166c022403188a64ffc1ad8945023a050c987802313a600841238003006227045418a7906a63f42018c023128a050c08e845327fe0d6c12380210006259c48e400385da000c56f8f5b14e1008e987801d800a274c2298571128a150c08386ff05360fbc0188023003a469c5aa873d07f22bc482983371dca0a02018c4530ae2150c37d8945028204c404082a7003a0fec0ba402188a64bc4018845300424ffc1d18571128a2a340a084610a8600741348241028e469c009898d093e3ec40b286708063114c01093ff074615c49788da5128a050409884610a86041c00e8b55133a09a437d91a7058e22d413e4023852e3ea2010c945023a001402a80ad0d0e00845648f5b07ee2d9a010c0ad0cfa01544a2811d000a1a2c3418021004600c47ad823b07ee28ba018c005143e0fc48718a90804700141b38a1f07e20fdc54893bb1d11008604c82ce803b114c284848c80371a843a4401780ea3d6a008c245072e030c1ef80c902bd0036000906f1fd6222483d82430019003e000866c801b17d4018801f15a60a9c1f5400b8ada11842fa8031003e19f4487821103ba05d409680d8800744c41bc81fd0006008ca2d826b06b60022001c00908a615c40838fbc8003000c2838000800f00245d54003800200344f74001800207b42038017000205bc0b483b300061c0c383870902b6001c63d8d1d0022002c42583b5171d001e00b83b3001a007400780070d8e506438287030e1203c45ca84db152100060068007050203c4001800f003a005c01b83a307663e843818001046e006c382870700421822019d2d3178d008618787070e061c241b38a1f153e053c91381f314361b944e0401b8e061c240788a9124262bba000c0170766000c7d083a3003a000400780070e0e006c0048037046e00f4381800d125e1c1401082b3006600fc01c8f35164900fe08e87030e12053c0f980ae8073487c26d86c719923cd4027403798b23292019cf690ec21edc38187070e12056c5488313024a02d417480ab1935008638187090042028411b87030e120c3c9b28a1e80431c143818880803b00340038285074600743818705165e0bb4591401d801a001ca0c87030e123cd41674017801a001c14240018002007400b40018002000c246401d82de310a00bc0170006312c0038c3d00c2003c1748c39009a313c000800d050a12340b38c37039e04bc3a38c52802f003c0018017189500060018c4b001e000400bc6c718a1000639d800d0e72005c0018c4b001e03b400d8c3300ae00740038c3d05d20c543d987670f721f6c01082df1f0e02443fc84c70002314c624861b1c3d00863818709059e1c1c51e8a6701262d7c27c401d8e0a0acc15b82c9187d005e62880170006312c2588c49098e003c0038c3d05d21b1c7c340178962006c02b87050e721c2415983ad003608dc21d80031896003c382870318a21b1c00b8c3121ce30aa00dc0070039003e0078003001a31040068ced19ca05b40b0816919de321464f81cf080a01ca007c00d18ea03c400787030e121c1c0068ce5076603ea007c0f1000600346768c41125e0ed40bd8703020a003467281a1007a3da43ad8f25001e321407f8129002233bc0b78c9f080a01aa008c5610085) (ReplayFast.packedGroup 6 0xe82006c00d0042003c04c8001059e00c4054868b016e009401b85190df610d4009802f091e00d445a80950742054c76e91390876032430b88c5001604d404b4031801e00c2010c00f0132010c05b805312f6060404d80a90a3e458c2cc8fd1012e1c841ff802111ea2382006c00f013205f4022800d029e014c0278fd107fe025a006c043013607cc006404f8afa0672012c591004900de2c98024806b1294012402f8a560092010c0d30851005601a8021059e053c01b8025005e02a41d080951dba10ec0378ee114fa005427886fb12621b2201bc0c9004200dc47e8014806f008401b88fd001500de00180210cfa450421d80950a3a053c05483a10b7900d601082b315c100be43c82d1019210ec22f92870015008604c801900420fc48e1809680430b3c871809a803f34bc064401b81b2037413a40019f6a006c000801f003600048d483270666006c010801b00021c8434180cd03150086002800b00fe01a489380b6803f0b64017401b803601b41b9401b803e006c2a9857100a1007e03691ab265a1ab434e401b8aa601b41d893630d06033436e83ef00360eec4a3401b80da1a0c36e8333265a0fdc00f86ff00360d641ab855307624d8c00280211dfa0a0c01a817103ce054401b805e806b00141f282ff1b95008603680050d061b7419986d5003e1bf41fb91d12322017c041401f80da0ec400f83f7265a138c2a99363000a00d4051873d1cbe28ec15580210ea635c436d874703fe163c5ea804f0d2e121a051c06d019a1b7423983fb1ae100d603683b107ee154c9b1868105fe4244199803701c5007e036801f0d061b7200fc333003e154c03683b126c6028c0028035052e523a041c3fb15d501b61fd83f900da140a010c19b1d3a045c010406d80da001416c83db06a101b61fb8ff50aa600149b180372322017e005807f016e4ad405a4037800a464417f80b7016a02c493180b280433bbc010401b806e138a000d19100be0064041830900be00647fa86a10cf2000419883350671000602f80190762020c02f801900da0014255800107d6020c02f8019049e154c439802902be043400d408380be20dc00c405f80be4cb40a4405f8d5603b4073800b01d20cf402f92c100c9017e07680e9000a039c00586ab265a03242ef85530d7e00fc04080830e2a0cf407580e523ca3d3c202840704ba08f40fa81ef07023a440cb805f0f6903a600286ab01d1039e07686ab000a03c4073809681e30bfc99680c90bbe001419e80f30e2a4f0407880f481e74f0403240f18116039429986ea81db1aac002932d019202640398077067603b400582ff01ea4af403540ef867a0cec03940eda56a01ca075c077067a0dfc03240e9812e0264073d1c300990396026912b00c9038694280c881bf038406f40e387f601440a840e182b63bdc019400d880e026a004c0090019037600487fc801700240054031801200c2053c009014d036e004813a81b300241aa40d58012074a065c009019503460048182819300240bc40c7801206aa062c0092711030e00492568183002438d40bf8012044205ec009109502e60048256816f002444640b5801222ea059c009105502c60048928815f00245fd40ad80122c32055c00916a102a60048aac814b002459a40a180122e7a04fc0091429027600489b281370024548409980122a0a04bc00914f102560048a9e81270024577408d80122bfa045c009147d02160048a668107002452d4081801228c203fc00910ad01ee0048c2480ef0024517407580122dba039c00915c501ae0048b4480d3002446d406780122352032c009145901860048b2e80bb00244ec405b8012275a02cc009149501360048a1e808700244e04041801227ca01cc00913a100ce00489e6803b00245e94019807200240028153003a00640198c2280730bfc01c4019801200643178b9c8073002400c8b9d000a054c0058041047629944bd80388083002400c8b9d00820fbc5b64041800a3d3c0a94039801200140a9801d1426016400c8b9d13420f841f88b2d0676083c1f983ef07ea03645b683bf02fa06046a98024803300e41fb8009000a054c00e8a13165a00649318bd08067076c5e84019801200640198c22807f002419d92c1001500660048b2d0032002c5fc871700ce009428f800502a60cec01c89a106c642c408e8179092e15b4a0483f9121e45b41584019803a00140a98a9b003100e600480331846002400e8a1300ce00945b68181000a3d4c0a940338012497c00ec009003a00cc01c89a1007e0b6417f8d55017203d201fc009003a00e45ce800502a6011c5b6833d00164b0402d8a64803b002401c8b9d000a054c023801c807300240238b6d000a054c124803d007d00ce0048039006609245ce4033801200cc01cc009008e2db40028153007200fe5329127001500e6004800502a6011c5b6805d07d207dc5ce4033884e027c53290e3186100760048b6d1862438c2038a6503da0fa41a640138a460092004c003001100462bb8d60801b0b5438d93bb024a26ec222400b8016262c0098067001a081c01e865f0052007434180390a16208c00892d8803b29740058033172900360058b95141600340358b67001e29740198013141600145648067004a00340358b67178e0494014898b1b36157c71e400d8026019c0128bef0a3e)) (q (ReplayFast.packedGroup 5 0x8dc064921f0015006e00680170066018c035400d8072001400b800c800f008c00b8005001a006400385db00161a1c2ef80c90dce244a003c0170036037c00b801b0066014c05c800726a602341fb8d9d00d5006e00d86e90a360d8c00b81250081006e00b801b024a01049a980cb07ee01bc02d823702fe2314064401b802e14ec29e855f0876006c4a6802a80370014895801b018e0fdc056401b800a005c29e843b0a76157c859801b00da014c282937d0b9a07b42cc8f0703621604043848f0042130200dc017000a42cc21d894d07ee006a011c005002e026c02e815b249e008c0ad8055000a026c28d935307ee024a011c005002e026c05e8f5b0149007e18881f10815005e0238031000a005c04c80a5055a007a010c0a50d16007e8718076802f007c00b868b0d0e004c005833d224e022c7a78237007d005e00b801307d2008a00bcf4f046e012400b802101150126016823700920204010c23b0041012601890e3003e00b411b833d102a00fe00588c500b22044064403180020014167804700ea00b40008005059e3d3c0008005046e0314010c8150015007e02380730042000400f80a1007e002c132835d006100fe03080a1084e015c042401f80e6008400f815b011a09940458e91256a030405d800a803f0084039801f007e00b4040403f8042007c049803f003e01cc01080ef0092019647e8018809300b48808080803f008403980ef00fe14740248083003e470c44f8407019207b41a6873d25c6002c2ed935300b1007e032828f1d1208dc159860f003e0352024c51d0042006433e8049012a0a2482a817d012e00b403280d50bce4b7a04bc4eb1d1204745b28064812b3d3c11b8871240e0352024c0190cfa3cd4748912b0616438c02482890f2e51a4070407f804201cc03f80a71fa23cd4748912b080a101c0808789052501fe039802100fe032404a800b084e1a1c2f292e300ca0a3c96f4095804201cc2ed8083085e01948cd805881070994010407f8c1e177c0bf805907d21a2c21384a3001501ce0108001014a01d40398405060e0c3c03b92a7019d00860108047000a0262010c0050136025c7e8817d1d220a2401081c5078a402a010c0210135013e02790b3015501be7a7804f06cd01b606e836480bf416404f4013800200140094051a256024a026c035097500560ac8748802701341dc8015002618bc04d401380260132027c05b024a01aa021d21f019100e6002809a8063018416780c51e6900be005803b1105009601c8d9d00e5004608e8010801b0034010c04d0002004e87182ce801f00d401b400d808a0084021814f013600342cc92770006) (q (ReplayFast.packedGroup 4 0xd7404580d721660162004c0090b32005c00080b90b02458c247809d00170cf416b91010512006489d8fd9005d00260148017067a1d247a980090016357c0078181013a4404032400f9ea605f401b82e51061002600382d7051200241918007218a1a2c1f0802900020b6c1e48015046e010a004c017000e3d4c0be83f10772002400c8027001e032405c92850049002600b80291ea605f416b87490d1a0ee41ae865727823c8400480c1013a123c4918036802f000400383e300520924023803d07e2002c044808f041e05ec3a48015060e1a3401d86ca8003000400b8047001a01ec00e8007015e42cc08e845d01a1005e1f68075003a017c03a8017005a0fb200bc017001601d400282cf018a3d3a00bc249000d003631780078002005c00383ed01863d6c895807507ee0182003c00d06ba005c00380bd1eb602941fb8050800f005c00d800721c60272003c007003e008417a401f8036005c05f800d000e19f418d805a8037001c33e800d0036005c1ae8125252e3d6c21d8367249a393411b804b0dd20d0419f855f003e01c400582bf087a008c03c806700d203bc03e876907fe0ff40488997251201341ec806c8047157c4a680da80370034003801b004608dc33e82f5011608ec831800a8047006c0068f3507ee0232010c467037a) (ReplayFast.packedGroup 2 0x60edc0004003868a000600180070002001400980090131001e022800680030004004c3ef000d0006000800d057a01ac00b804e80030cf40008363002e001c00880dc8003001c02280010012003c19e9101001600d400c400f802e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31820 : (runProg 6 (evenMask 217) (s31820,get4 s31820 0) p31820).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h76 h84 h95 h100 h102 h107 h110 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u31 := (R u95 Z1553 95)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s31820 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3955,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u76 Z791 76),Z5039,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u95 Z1600 95),Z5821,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨Z2576,(R Z7133 u28 28),Z2576,Z2576⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4300,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z5337,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨(R u100 Z1855 100),Z6182,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u126 Z2809 126),(R (R Z7768 u28 28) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4462,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5473 u107 107),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u100 Z2061 100),(R Z6558 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z609,Z4680,Z609,Z609⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),(R Z5619 u107 107),(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R (R Z1364 u28 28) u31 31) u155 155)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z6844 u28 28) u68 68),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4106,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z825 1),Z5212,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1668 1),Z5847,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2620,(R Z7310 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u102 Z293 102),Z4340,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1060,(R Z5382 u107 107),Z1060,Z1060⟩,⟨(R u102 Z1902 102),(R Z6310 u28 28),(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u127 Z2853 127)⟩,⟨⟨Z450,Z4574,Z450,Z450⟩,⟨Z1217,Z5495,Z1217,Z1217⟩,⟨(R u57 Z2097 57),(R Z6682 u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z652,Z4716,Z652,Z652⟩,⟨Z1427,(R Z5754 u107 107),Z1427,Z1427⟩,⟨(R Z2425 u63 63),Z6894,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4224,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z891 84),(R Z5277 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5986 u68 68),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2663 u116 116),(R Z7386 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4384,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5401,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6402,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,Z2884⟩,⟨⟨(R u76 Z481 76),(R Z4610 u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1245 57),Z5547,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2171,(R Z6749 u68 68),Z2171,Z2171⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z700 u110 110),Z4950,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),Z5774,(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6934,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4263,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z938 u20 20),Z5304,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1756 102),(R Z6062 u28 28),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7510 u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4434 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1127,Z5428,Z1127,Z1127⟩,⟨(R u71 Z2013 71),(R Z6486 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u76 Z575 76),Z4644,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5570,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2243,(R Z6806 u68 68),Z2243,Z2243⟩,Z3357⟩,⟨⟨(R u71 Z742 71),Z5016,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1541 126),(R Z5797 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2524 57),(R Z6995 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4062,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z798,Z5044,Z798,Z798⟩,⟨(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),Z5826,(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7197,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z261,Z4306,Z261,Z261⟩,⟨Z1023,Z5346,Z1023,Z1023⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),Z6206,(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u65 Z415 65),(R Z4556 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1184,(R Z5477 u107 107),Z1184,Z1184⟩,⟨(R u102 (R u100 Z2069 100) 102),Z6614,(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z628,Z4687,Z628,Z628⟩,⟨Z1375,Z5626,Z1375,Z1375⟩,⟨Z2332,(R Z6863 u68 68),Z2332,Z2332⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4115,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z847 65),Z5218,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1692 65),Z5858,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2633,Z7326,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z305 7),Z4346,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1070,(R Z5386 u107 107),Z1070,Z1070⟩,⟨Z1923,Z6338,Z1923,Z1923⟩,Z2857⟩,⟨⟨(R Z462 u12 12),Z4584,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1222,Z5501,Z1222,Z1222⟩,⟨(R u121 Z2126 121),Z6698,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z663,Z4922,Z663,Z663⟩,⟨(R u84 Z1431 84),(R Z5758 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u127 Z2435 127),Z6898,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4232,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z901 84),(R Z5282 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1740 100),(R Z6006 u68 68),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2668,(R Z7447 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z325 71),Z4399,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1107,Z5406,Z1107,Z1107⟩,⟨(R u7 Z1984 7),Z6430,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨Z485,(R Z4615 u107 107),Z485,Z485⟩,⟨(R u121 Z1265 121),(R Z5553 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2188 u110 110),(R Z6764 u68 68),(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R Z704 u110 110),Z4960,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u95 Z1476 95),Z5779,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨Z2489,Z6941,Z2489,Z2489⟩,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4278 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z945 84),Z5313,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1782,Z6086,Z1782,Z1782⟩,⟨Z2758,(R (R Z7595 u28 28) u116 116),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z342 7),Z4446,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),Z5437,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),Z6506,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u76 Z584 76),Z4654,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1319,Z5578,Z1319,Z1319⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6817 u68 68),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3375⟩,⟨⟨(R u71 Z749 71),(R Z5022 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1546 126),(R Z5802 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2541 121),Z7056,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4086 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z802 76),Z5051,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u95 Z1637 95),Z5835,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R Z2607 u116 116),(R Z7251 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R Z270 u38 38),Z4316,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1044,Z5350,Z1044,Z1044⟩,⟨Z1888,Z6246,Z1888,Z1888⟩,Z2828⟩,⟨⟨(R u65 Z424 65),Z4563,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1202,Z5485,Z1202,Z1202⟩,⟨(R u100 Z2073 100),Z6638,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u57 Z3022 57)⟩,⟨⟨Z635,Z4700,Z635,Z635⟩,⟨(R u95 Z1385 95),Z5638,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6885,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4196,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),Z5245,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),Z5869,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2655,Z7337,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z310 7),Z4358,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1075,Z5392,Z1075,Z1075⟩,⟨(R u102 Z1957 102),Z6370,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u127 Z2862 127)⟩,⟨⟨(R u76 Z470 76),(R Z4596 u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u84 Z1226 84),Z5515,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2138,(R Z6715 u68 68),Z2138,Z2138⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4934,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u76 Z1436 76),Z5764,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2449 u107 107),Z6910,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4244,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z905 84),Z5287,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1746,(R (R Z6022 u68 68) u116 116),Z1746,Z1746⟩,⟨(R (R Z2690 u20 20) u36 36),Z7465,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z329 71),Z4411,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1114,Z5412,Z1114,Z1114⟩,⟨(R u7 Z1992 7),Z6446,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2914⟩,⟨⟨Z509,Z4628,Z509,Z509⟩,⟨(R u121 Z1274 121),(R Z5557 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,(R Z6768 u68 68),Z2198,Z2198⟩,Z3321⟩,⟨⟨(R u7 Z714 7),Z4964,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u95 Z1485 95),Z5784,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6953,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3665⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4290,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z952 84),Z5321,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1791,Z6118,Z1791,Z1791⟩,⟨(R Z2767 u125 125),(R (R Z7695 u28 28) u116 116),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4451,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),(R Z5464 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,Z6522,Z2030,Z2030⟩,(R u121 Z2952 121)⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z4663,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1337,(R Z5608 u107 107),Z1337,Z1337⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z6823 u68 68),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3386⟩,⟨⟨Z772,(R Z5026 u107 107),Z772,Z772⟩,⟨(R u127 (R u95 Z1586 95) 127),(R Z5807 u107 107),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R u121 Z2548 121),Z7067,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4098,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,Z5203,Z811,Z811⟩,⟨(R Z1658 u128 128),Z5841,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2612 u116 116),(R Z7297 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u102 Z289 102),Z4332,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1053,Z5377,Z1053,Z1053⟩,⟨Z1897,(R Z6286 u116 116),Z1897,Z1897⟩,Z2848⟩,⟨⟨(R u65 Z431 65),Z4567,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1209 84),Z5490,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2083,Z6658,Z2083,Z2083⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z646,Z4704,Z646,Z646⟩,⟨(R u84 Z1422 84),Z5644,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2401,Z6889,Z2401,Z2401⟩,Z3495⟩⟩,⟨⟨⟨Z35,Z4203,Z35,Z35⟩,⟨Z873,Z5271,Z873,Z873⟩,⟨Z1706,(R Z5970 u68 68),Z1706,Z1706⟩,⟨Z2659,Z7342,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z316 7),Z4363,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1082,Z5397,Z1082,Z1082⟩,⟨(R u102 Z1969 102),Z6386,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u127 Z2868 127)⟩,⟨⟨(R u76 Z477 76),(R Z4602 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1235,Z5543,Z1235,Z1235⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6720 u68 68),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R u126 Z3204 126)⟩,⟨⟨Z686,Z4946,Z686,Z686⟩,⟨Z1447,Z5769,Z1447,Z1447⟩,⟨Z2463,Z6920,Z2463,Z2463⟩,Z3551⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4254,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z915,Z5293,Z915,Z915⟩,⟨(R u100 Z1752 100),Z6042,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2735,(R Z7481 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z333 71),Z4415,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1123,(R Z5422 u107 107),Z1123,Z1123⟩,⟨(R u7 Z1997 7),Z6466,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z2928 u128 128)⟩,⟨⟨Z519,Z4640,Z519,Z519⟩,⟨(R u121 Z1280 121),Z5564,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2210 u171 171),(R Z6794 u68 68),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3351⟩,⟨⟨(R u71 Z733 71),Z4989,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1533 126),(R Z5791 u107 107),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u57 Z2509 57),Z6976,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3694⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4295,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1001 84),Z5325,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1817 u107 107),Z6138,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2800 126),Z7729,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4458,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),Z5468,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6542 u28 28),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z4668,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1341,Z5613,Z1341,Z1341⟩,⟨(R u76 Z2287 76),(R Z6838 u68 68),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3422⟩,⟨⟨(R Z780 u12 12),Z5033,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u127 (R u95 Z1594 95) 127),(R Z5812 u107 107),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨Z2560,Z7077,Z2560,Z2560⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3967,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z795 76),Z5040,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1606,Z5823,Z1606,Z1606⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7164,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4302,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z5338,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R (R u100 Z1865 100) u116 116),Z6186,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7809,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4463,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1174 71),(R Z5474 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2062 100),(R (R Z6562 u28 28) u116 116),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z620,Z4683,Z620,Z620⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5620 u107 107),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z6845 u28 28) u68 68),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4108,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z840 65),(R Z5213 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),Z5848,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2623,Z7317,Z2623,Z2623⟩⟩,⟨⟨Z294,Z4342,Z294,Z294⟩,⟨Z1062,(R Z5383 u107 107),Z1062,Z1062⟩,⟨(R u102 Z1903 102),Z6322,(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z2854⟩,⟨⟨Z457,Z4580,Z457,Z457⟩,⟨(R u84 Z1219 84),Z5496,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2115 121),Z6686,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3059 121)⟩,⟨⟨Z653,Z4722,Z653,Z653⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5755 u107 107),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R Z2427 u63 63),Z6895,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4227,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z892 84),(R Z5278 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5990 u28 28) u68 68),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2664 u116 116),(R Z7424 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4388 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5403,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6406,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,Z2885⟩,⟨⟨(R u76 Z482 76),(R Z4612 u107 107),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u57 Z1248 57),Z5548,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2183 u110 110),(R Z6751 u68 68),(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u127 (R u95 Z3255 95) 127)⟩,⟨⟨(R Z701 u110 110),Z4952,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5775,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z6936 u28 28),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4264,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z940 u20 20),Z5305,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1757 102),Z6074,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7516,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4435 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1128,Z5429,Z1128,Z1128⟩,⟨(R u71 Z2016 71),Z6490,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u76 Z578 76),Z4650,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5572,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2245,(R (R Z6808 u28 28) u68 68),Z2245,Z2245⟩,Z3359⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z5017,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u126 Z1542 126),(R Z5798 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2525 57),(R Z6997 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4064,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z799,Z5045,Z799,Z799⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5829,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2593,(R Z7217 u28 28),Z2593,Z2593⟩⟩,⟨⟨Z264,Z4307,Z264,Z264⟩,⟨Z1027,Z5347,Z1027,Z1027⟩,⟨(R (R u100 (R Z1869 u68 68) 100) u116 116),Z6222,(R (R u100 (R Z1869 u68 68) 100) u116 116),(R (R u100 (R Z1869 u68 68) 100) u116 116)⟩,(R u126 (R u102 Z2818 102) 126)⟩,⟨⟨(R u65 Z418 65),Z4560,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1191,(R Z5478 u107 107),Z1191,Z1191⟩,⟨(R u102 Z2070 102),(R Z6622 u116 116),(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3018⟩,⟨⟨Z629,Z4688,Z629,Z629⟩,⟨(R u95 Z1378 95),Z5630,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2334,(R Z6866 u68 68),Z2334,Z2334⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4116,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),Z5219,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),Z5860,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2635 u179 179),Z7332,(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R u7 Z306 7),Z4347,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1072,(R Z5387 u107 107),Z1072,Z1072⟩,⟨(R u102 Z1951 102),(R Z6342 u116 116),(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z2858⟩,⟨⟨(R Z464 u12 12),(R Z4590 u107 107),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1223,Z5503,Z1223,Z1223⟩,⟨(R u121 Z2128 121),(R Z6702 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4929,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u76 Z1432 76),(R Z5759 u107 107),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u127 Z2437 127),(R Z6899 u116 116),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4236,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z902 84),(R Z5283 u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1741 100),(R Z6010 u68 68),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2671,(R Z7452 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z326 71),Z4400,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1108,Z5408,Z1108,Z1108⟩,⟨(R u7 Z1986 7),Z6434,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨Z486,(R Z4616 u107 107),Z486,Z486⟩,⟨(R u121 Z1268 121),(R Z5554 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2193,(R Z6765 u68 68),Z2193,Z2193⟩,Z3317⟩,⟨⟨Z705,Z4961,Z705,Z705⟩,⟨Z1478,Z5780,Z1478,Z1478⟩,⟨Z2498,Z6942,Z2498,Z2498⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4280 u107 107),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z947 84),Z5317,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1787 u36 36),(R Z6094 u116 116),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2761,(R Z7641 u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z343 7),Z4447,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),Z5439,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),Z6510,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u76 Z585 76),Z4655,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1328,Z5579,Z1328,Z1328⟩,⟨(R u100 Z2279 100),(R Z6818 u68 68),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3382⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z5023 u107 107),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1547,(R Z5803 u107 107),Z1547,Z1547⟩,⟨(R u121 Z2542 121),(R Z7058 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4088 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z803 76),Z5052,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u95 Z1638 95),Z5838,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R Z2608 u116 116),(R Z7253 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R Z271 u38 38),Z4318,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1046,(R Z5373 u107 107),Z1046,Z1046⟩,⟨(R Z1893 u38 38),(R Z6254 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z2829⟩,⟨⟨(R u65 Z427 65),Z4564,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1203 u20 20),Z5486,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u100 Z2074 100),(R Z6646 u116 116),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u57 Z3032 57)⟩,⟨⟨Z638,Z4701,Z638,Z638⟩,⟨(R u95 Z1386 95),Z5640,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6886,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4199,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),(R Z5268 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),(R Z5954 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2656,Z7338,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z312 7),Z4359,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1076,Z5393,Z1076,Z1076⟩,⟨(R u102 Z1960 102),Z6374,(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z2864⟩,⟨⟨Z472,(R Z4598 u107 107),Z472,Z472⟩,⟨(R u84 Z1227 84),Z5517,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2140,(R Z6716 u68 68),Z2140,Z2140⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨Z679,Z4935,Z679,Z679⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5765,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2454,(R Z6915 u116 116),Z2454,Z2454⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4246,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z906 84),Z5289,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u102 (R u100 Z1749 100) 102),(R Z6026 u68 68),(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨(R (R Z2691 u20 20) u36 36),Z7469,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z330 71),Z4412,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1116,Z5413,Z1116,Z1116⟩,⟨(R u7 Z1993 7),Z6450,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2920⟩,⟨⟨Z512,Z4631,Z512,Z512⟩,⟨(R u121 Z1276 121),Z5560,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2200,(R (R Z6769 u28 28) u68 68),Z2200,Z2200⟩,Z3322⟩,⟨⟨(R u7 Z716 7),Z4975,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u95 Z1487 95),Z5786,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R Z2505 u128 128),Z6956,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3670⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4291,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z969,Z5322,Z969,Z969⟩,⟨(R u100 Z1792 100),Z6122,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R Z2769 u125 125),Z7717,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4452,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1158 71),Z5465,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6526 u116 116),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z4664,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1338,Z5610,Z1338,Z1338⟩,⟨(R u76 Z2284 76),(R Z6826 u68 68),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3388⟩,⟨⟨Z774,(R Z5027 u107 107),Z774,Z774⟩,⟨(R u127 (R u95 Z1588 95) 127),(R Z5808 u107 107),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R u121 Z2550 121),Z7070,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4100,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),Z5204,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,Z5843,Z1659,Z1659⟩,⟨Z2613,Z7301,Z2613,Z2613⟩⟩,⟨⟨Z290,(R Z4334 u107 107),Z290,Z290⟩,⟨Z1054,Z5378,Z1054,Z1054⟩,⟨(R u102 Z1898 102),Z6298,(R u102 Z1898 102),(R u102 Z1898 102)⟩,(R Z2850 u63 63)⟩,⟨⟨Z436,Z4568,Z436,Z436⟩,⟨Z1212,Z5491,Z1212,Z1212⟩,⟨(R u57 Z2086 57),(R Z6666 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3046 121)⟩,⟨⟨Z647,Z4711,Z647,Z647⟩,⟨(R u76 Z1423 76),Z5645,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2402,Z6890,Z2402,Z2402⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4204,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z882,Z5273,Z882,Z882⟩,⟨Z1712,(R Z5974 u68 68),Z1712,Z1712⟩,⟨(R Z2660 u116 116),Z7352,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4364,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1088,Z5398,Z1088,Z1088⟩,⟨(R (R u102 Z1971 102) u110 110),Z6390,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R u127 Z2869 127)⟩,⟨⟨(R u76 Z478 76),(R Z4603 u107 107),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u57 Z1239 57),Z5544,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6725 u68 68),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R u126 Z3206 126)⟩,⟨⟨Z689,Z4947,Z689,Z689⟩,⟨Z1464,Z5770,Z1464,Z1464⟩,⟨Z2472,(R Z6922 u28 28),Z2472,Z2472⟩,Z3613⟩⟩,⟨⟨⟨Z88,Z4255,Z88,Z88⟩,⟨Z917,Z5296,Z917,Z917⟩,⟨(R u100 Z1753 100),Z6046,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2738,Z7482,Z2738,Z2738⟩⟩,⟨⟨Z334,Z4416,Z334,Z334⟩,⟨Z1124,Z5423,Z1124,Z1124⟩,⟨(R u71 Z2007 71),Z6474,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨(R u76 Z522 76),Z4641,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1282,Z5566,Z1282,Z1282⟩,⟨(R Z2212 u171 171),(R Z6795 u68 68),(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3352⟩,⟨⟨(R u71 Z736 71),(R Z5012 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1535 126),(R Z5793 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2512 57),(R Z6980 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4296,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1007 84),Z5334,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u100 Z1845 100),Z6150,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u126 Z2803 126),(R Z7750 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z386 u68 68),Z4459,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u71 Z1167 71),Z5469,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 (R u100 Z2057 100) 102),(R Z6546 u28 28),(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z4675,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1355,Z5615,Z1355,Z1355⟩,⟨(R u100 (R u76 Z2288 76) 100),(R (R Z6841 u28 28) u68 68),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3425⟩,⟨⟨(R Z783 u12 12),Z5034,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z5814 u107 107),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨Z2563,Z7078,Z2563,Z2563⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4056,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z796 76),Z5042,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),Z5824,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7176,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4303,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),Z5342,(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨(R u100 (R Z1866 u68 68) 100),Z6190,(R u100 (R Z1866 u68 68) 100),(R u100 (R Z1866 u68 68) 100)⟩,⟨(R u126 Z2813 126),Z7812,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4464,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5475 u107 107),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u102 (R u100 Z2067 100) 102),(R Z6566 u28 28),(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z621,Z4684,Z621,Z621⟩,⟨(R u95 Z1372 95),(R Z5622 u107 107),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z6846 u28 28) u68 68) u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4112,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),Z5214,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1677 1),Z5850,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2629,Z7320,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z302 7),Z4343,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1064,(R Z5384 u107 107),Z1064,Z1064⟩,⟨(R u102 Z1905 102),Z6330,(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z2855⟩,⟨⟨Z459,Z4582,Z459,Z459⟩,⟨(R u84 Z1220 84),Z5497,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2117 121),Z6690,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3071⟩,⟨⟨Z654,Z4723,Z654,Z654⟩,⟨(R u84 Z1429 84),(R Z5756 u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2429,Z6896,Z2429,Z2429⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4228,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z894 84),(R Z5279 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1738 u36 36) u38 38),(R Z5998 u68 68),(R (R Z1738 u36 36) u38 38),(R (R Z1738 u36 36) u38 38)⟩,⟨Z2665,Z7429,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z322 71),Z4392,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1103,Z5404,Z1103,Z1103⟩,⟨Z1977,Z6418,Z1977,Z1977⟩,Z2888⟩,⟨⟨Z483,(R Z4613 u107 107),Z483,Z483⟩,⟨(R u57 Z1253 57),Z5549,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2185 u110 110),(R Z6752 u68 68),(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u127 (R u95 Z3256 95) 127)⟩,⟨⟨(R Z702 u110 110),Z4956,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u95 Z1474 95),Z5776,(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨Z2485,Z6939,Z2485,Z2485⟩,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4274,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z942 u20 20),Z5308,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1765,Z6078,Z1765,Z1765⟩,⟨Z2748,(R Z7520 u116 116),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z340 7),(R Z4436 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1129,Z5433,Z1129,Z1129⟩,⟨(R u71 Z2018 71),(R Z6494 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u76 Z579 76),Z4651,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5574,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2248,(R Z6812 u68 68),Z2248,Z2248⟩,Z3372⟩,⟨⟨(R u71 Z746 71),Z5018,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1544 126),(R Z5799 u107 107),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2535 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4071,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z800,Z5048,Z800,Z800⟩,⟨(R u95 Z1633 95),Z5830,(R u95 Z1633 95),(R u95 Z1633 95)⟩,⟨Z2596,Z7223,Z2596,Z2596⟩⟩,⟨⟨Z268,Z4308,Z268,Z268⟩,⟨Z1030,Z5348,Z1030,Z1030⟩,⟨(R (R u100 (R Z1870 u68 68) 100) u116 116),(R Z6226 u116 116),(R (R u100 (R Z1870 u68 68) 100) u116 116),(R (R u100 (R Z1870 u68 68) 100) u116 116)⟩,Z2825⟩,⟨⟨(R u65 Z421 65),Z4561,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1196,(R Z5479 u107 107),Z1196,Z1196⟩,⟨(R u102 Z2071 102),Z6626,(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u57 Z3020 57)⟩,⟨⟨Z631,Z4695,Z631,Z631⟩,⟨(R u95 Z1379 95),Z5634,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2336,(R Z6868 u68 68),Z2336,Z2336⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4192,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),Z5220,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1695 65),Z5864,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2651,(R Z7333 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z308 7),Z4348,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1073,(R Z5388 u107 107),Z1073,Z1073⟩,⟨(R u102 Z1953 102),Z6354,(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u127 Z2859 127)⟩,⟨⟨(R u76 Z467 76),(R Z4592 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1224,Z5504,Z1224,Z1224⟩,⟨(R Z2131 u107 107),(R Z6710 u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4931,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5762,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u127 Z2441 127),Z6900,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4239,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z903 84),Z5285,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z1743 102),(R Z6014 u68 68),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2677,Z7463,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z327 71),Z4403,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1110,Z5409,Z1110,Z1110⟩,⟨(R u7 Z1987 7),Z6438,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨Z491,Z4624,Z491,Z491⟩,⟨(R u121 Z1270 121),(R Z5555 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2194,(R Z6766 u68 68),Z2194,Z2194⟩,Z3318⟩,⟨⟨(R u7 Z707 7),Z4962,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1481,Z5781,Z1481,Z1481⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z6944 u116 116),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4284,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u84 Z948 84),(R Z5318 u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1788 u36 36),Z6098,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2764,Z7642,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z344 7),Z4448,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),Z5440,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z6514,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u76 Z588 76),Z4658,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1331,Z5582,Z1331,Z1331⟩,⟨(R u76 Z2281 76),(R (R Z6819 u28 28) u68 68),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3384⟩,⟨⟨Z758,(R Z5024 u107 107),Z758,Z758⟩,⟨(R u95 Z1580 95),(R Z5804 u107 107),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R u121 Z2544 121),Z7062,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4092,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z804,Z5054,Z804,Z804⟩,⟨(R u95 Z1640 95),Z5839,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R Z2610 u116 116),(R Z7288 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z287,Z4319,Z287,Z287⟩,⟨Z1049,Z5375,Z1049,Z1049⟩,⟨(R Z1894 u38 38),Z6278,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z2832⟩,⟨⟨(R u65 Z428 65),Z4565,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1205 u20 20),Z5488,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u100 Z2075 100),Z6650,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u57 Z3033 57)⟩,⟨⟨Z641,Z4702,Z641,Z641⟩,⟨Z1391,Z5641,Z1391,Z1391⟩,⟨(R (R Z2346 u110 110) u125 125),Z6887,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4200,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z859,Z5269,Z859,Z859⟩,⟨(R u65 Z1703 65),(R Z5958 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2657,Z7340,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z314 7),Z4360,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1077,Z5394,Z1077,Z1077⟩,⟨(R u102 Z1962 102),Z6378,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u127 Z2865 127)⟩,⟨⟨Z473,(R Z4599 u107 107),Z473,Z473⟩,⟨Z1228,Z5519,Z1228,Z1228⟩,⟨Z2145,(R Z6717 u68 68),Z2145,Z2145⟩,(R Z3120 u128 128)⟩,⟨⟨Z680,(R Z4943 u107 107),Z680,Z680⟩,⟨(R u84 Z1438 84),Z5766,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2459,Z6916,Z2459,Z2459⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4247,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z908,Z5290,Z908,Z908⟩,⟨(R u102 (R u100 Z1750 100) 102),Z6030,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R (R Z2692 u20 20) u36 36),Z7470,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z331 71),Z4413,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1119,Z5415,Z1119,Z1119⟩,⟨(R u7 Z1995 7),(R Z6454 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z2925 u116 116) u128 128)⟩,⟨⟨(R Z514 u12 12),Z4632,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1277 121),Z5562,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2206,(R Z6772 u68 68),Z2206,Z2206⟩,Z3325⟩,⟨⟨(R u7 Z720 7),Z4976,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1498 u125 125),(R Z5789 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z6957 u116 116),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3689⟩⟩,⟨⟨⟨Z194,Z4292,Z194,Z194⟩,⟨(R u84 Z997 84),Z5323,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u100 Z1794 100),Z6126,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2770 u125 125),Z7722,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z4454,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),Z5466,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6530,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u76 Z595 76),Z4666,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1339,Z5611,Z1339,Z1339⟩,⟨(R u100 Z2285 100),(R Z6828 u68 68),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3390⟩,⟨⟨Z778,Z5030,Z778,Z778⟩,⟨(R u127 (R u95 Z1589 95) 127),(R Z5809 u107 107),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R u121 Z2551 121),Z7075,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4103,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),Z5205,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1663 1),Z5844,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2617,Z7302,Z2617,Z2617⟩⟩,⟨⟨(R u102 Z291 102),(R Z4335 u107 107),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1056,Z5379,Z1056,Z1056⟩,⟨(R u102 Z1899 102),Z6302,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R Z2851 u63 63)⟩,⟨⟨Z440,Z4571,Z440,Z440⟩,⟨(R u84 Z1213 84),Z5492,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2089 57),Z6674,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3048 121)⟩,⟨⟨Z649,Z4714,Z649,Z649⟩,⟨Z1424,Z5648,Z1424,Z1424⟩,⟨Z2406,(R Z6891 u28 28),Z2406,Z2406⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4216,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z884,Z5274,Z884,Z884⟩,⟨Z1720,(R Z5978 u68 68),Z1720,Z1720⟩,⟨(R Z2661 u116 116),(R Z7358 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4370,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5399,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z6394 u116 116),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,Z2874⟩,⟨⟨(R u76 Z479 76),(R Z4604 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1242 57),Z5545,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6728 u68 68),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R u126 Z3208 126)⟩,⟨⟨Z690,Z4948,Z690,Z690⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),Z5771,(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6926,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4259,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z932,Z5301,Z932,Z932⟩,⟨(R u100 Z1754 100),Z6054,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7505,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z335 7),Z4430,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1125,Z5424,Z1125,Z1125⟩,⟨(R u71 Z2010 71),Z6478,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z2930 u116 116) u128 128)⟩,⟨⟨(R Z545 u107 107),Z4642,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1288,Z5567,Z1288,Z1288⟩,⟨(R Z2213 u171 171),(R Z6803 u68 68),(R Z2213 u171 171),(R Z2213 u171 171)⟩,Z3353⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z5014,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u126 Z1536 126),(R Z5794 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2515 57),(R Z6990 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4298,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z5335,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R u100 Z1846 100),Z6158,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R (R Z7752 u28 28) u116 116),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨Z387,Z4460,Z387,Z387⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5470,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u102 Z2058 102),(R Z6550 u28 28),(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u121 Z2962 121)⟩,⟨⟨Z599,Z4676,Z599,Z599⟩,⟨Z1361,(R Z5617 u107 107),Z1361,Z1361⟩,⟨Z2295,(R (R Z6842 u28 28) u68 68),Z2295,Z2295⟩,Z3427⟩,⟨⟨(R u76 Z785 76),Z5036,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u127 (R u95 Z1597 95) 127),Z5817,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨Z2564,Z7079,Z2564,Z2564⟩,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4060,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z797 76),Z5043,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),Z5825,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7178 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z247,Z4304,Z247,Z247⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),Z5345,(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u116 116),(R Z6194 u28 28),(R (R u100 (R Z1867 u68 68) 100) u116 116),(R (R u100 (R Z1867 u68 68) 100) u116 116)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7845,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4554 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1182,(R Z5476 u107 107),Z1182,Z1182⟩,⟨(R u102 (R u100 Z2068 100) 102),Z6602,(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z625,Z4686,Z625,Z625⟩,⟨(R u95 Z1373 95),(R Z5623 u107 107),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R (R Z2321 u61 61) u173 173),(R (R Z6847 u28 28) u68 68),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4114,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),Z5216,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),Z5855,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,(R Z7322 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z304 7),Z4344,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1067,(R Z5385 u107 107),Z1067,Z1067⟩,⟨Z1911,Z6334,Z1911,Z1911⟩,(R u127 Z2856 127)⟩,⟨⟨Z460,Z4583,Z460,Z460⟩,⟨(R u84 Z1221 84),Z5500,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2119 121),(R Z6694 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3079⟩,⟨⟨Z657,Z4724,Z657,Z657⟩,⟨(R u76 Z1430 76),(R Z5757 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u127 Z2430 127),Z6897,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4231,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z897,(R Z5280 u107 107),Z897,Z897⟩,⟨(R u102 (R u100 Z1739 100) 102),(R Z6002 u68 68),(R u102 (R u100 Z1739 100) 102),(R u102 (R u100 Z1739 100) 102)⟩,⟨Z2667,(R Z7446 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z324 71),Z4396,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1105,Z5405,Z1105,Z1105⟩,⟨(R u7 Z1981 7),Z6422,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2897⟩,⟨⟨Z484,(R Z4614 u107 107),Z484,Z484⟩,⟨(R u57 Z1254 57),(R Z5552 u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2187 u110 110),(R (R Z6754 u28 28) u68 68),(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u127 (R u95 Z3257 95) 127)⟩,⟨⟨(R Z703 u110 110),(R Z4957 u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u95 Z1475 95),Z5777,(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨Z2487,Z6940,Z2487,Z2487⟩,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4276,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z944 84),Z5310,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1779,Z6082,Z1779,Z1779⟩,⟨Z2757,Z7587,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z341 7),Z4443,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),(R Z5434 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),Z6502,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u76 Z582 76),Z4652,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5575,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2254,(R Z6815 u68 68),Z2254,Z2254⟩,Z3373⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z5019,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u126 Z1545 126),(R Z5800 u107 107),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2538 121),Z7038,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4084,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z801 76),Z5049,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u95 Z1635 95),Z5833,(R u95 Z1635 95),(R u95 Z1635 95)⟩,⟨Z2605,Z7247,Z2605,Z2605⟩⟩,⟨⟨(R Z269 u38 38),Z4315,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1032,Z5349,Z1032,Z1032⟩,⟨Z1871,Z6234,Z1871,Z1871⟩,Z2826⟩,⟨⟨(R u65 Z422 65),Z4562,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1197,Z5482,Z1197,Z1197⟩,⟨(R u102 Z2072 102),Z6634,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u57 Z3021 57)⟩,⟨⟨Z632,Z4696,Z632,Z632⟩,⟨(R u95 Z1384 95),Z5636,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6884,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4195,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z853 65),Z5233,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1698 65),Z5866,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2652,Z7336,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z309 7),Z4356,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1074,Z5391,Z1074,Z1074⟩,⟨(R u102 Z1954 102),Z6358,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u127 Z2860 127)⟩,⟨⟨(R u76 Z469 76),(R Z4594 u107 107),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1225 84),Z5506,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2136,(R Z6713 u68 68),Z2136,Z2136⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4933,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1435 84),Z5763,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u127 Z2443 127),Z6902,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4243,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z904 84),Z5286,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1744 102),(R Z6018 u68 68),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R Z2689 u20 20) u36 36),Z7464,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z328 71),Z4404,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1113,Z5410,Z1113,Z1113⟩,⟨(R u7 Z1990 7),(R Z6442 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨Z493,Z4625,Z493,Z493⟩,⟨(R u121 Z1271 121),(R Z5556 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,(R Z6767 u68 68),Z2196,Z2196⟩,Z3319⟩,⟨⟨(R u7 Z710 7),Z4963,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u95 Z1484 95),Z5783,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6945,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4288,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z950 84),Z5320,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1790 u36 36),Z6110,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2766 u125 125),(R (R Z7650 u28 28) u116 116),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z4450,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),Z5441,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2024,Z6518,Z2024,Z2024⟩,(R u121 Z2951 121)⟩,⟨⟨(R u76 Z591 76),Z4660,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1336,Z5584,Z1336,Z1336⟩,⟨(R u100 Z2282 100),(R Z6822 u68 68),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3385⟩,⟨⟨Z768,(R Z5025 u107 107),Z768,Z768⟩,⟨(R u127 (R u95 Z1583 95) 127),(R Z5805 u107 107),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R u121 Z2547 121),Z7064,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4096,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z808,Z5198,Z808,Z808⟩,⟨Z1646,Z5840,Z1646,Z1646⟩,⟨Z2611,Z7295,Z2611,Z2611⟩⟩,⟨⟨(R u102 Z288 102),Z4330,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1051,Z5376,Z1051,Z1051⟩,⟨(R Z1895 u38 38),Z6282,(R Z1895 u38 38),(R Z1895 u38 38)⟩,(R Z2847 u63 63)⟩,⟨⟨(R u65 Z430 65),Z4566,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1207 u20 20),Z5489,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2076,Z6654,Z2076,Z2076⟩,(R u57 Z3034 57)⟩,⟨⟨Z644,Z4703,Z644,Z644⟩,⟨Z1421,Z5643,Z1421,Z1421⟩,⟨(R Z2347 u125 125),Z6888,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4202,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z864,Z5270,Z864,Z864⟩,⟨(R u65 Z1704 65),(R Z5962 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,(R Z7341 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z315 7),Z4362,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1079,Z5395,Z1079,Z1079⟩,⟨(R u102 Z1963 102),Z6382,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u127 Z2866 127)⟩,⟨⟨Z476,(R Z4600 u107 107),Z476,Z476⟩,⟨Z1232,(R Z5542 u107 107),Z1232,Z1232⟩,⟨Z2151,(R Z6719 u68 68),Z2151,Z2151⟩,(R Z3121 u116 116)⟩,⟨⟨Z683,Z4945,Z683,Z683⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5768,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2461,Z6917,Z2461,Z2461⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4248,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z909,Z5292,Z909,Z909⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6038,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨Z2719,Z7474,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z332 71),Z4414,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1121,Z5421,Z1121,Z1121⟩,⟨(R u7 Z1996 7),Z6462,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨(R Z515 u12 12),Z4636,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1279 121),Z5563,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,(R (R Z6783 u28 28) u68 68),Z2207,Z2207⟩,Z3326⟩,⟨⟨(R u7 Z723 7),Z4977,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1530 126),(R Z5790 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2507,(R Z6972 u28 28),Z2507,Z2507⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4294,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z998 84),Z5324,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u100 Z1797 100),(R Z6130 u28 28),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2771 u125 125),Z7723,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z369 71),Z4455,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5467,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R Z2055 u36 36),(R Z6538 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4667,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1340,Z5612,Z1340,Z1340⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z6836 u68 68),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3413⟩,⟨⟨(R Z779 u12 12),Z5032,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z5811 u107 107),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨Z2556,Z7076,Z2556,Z2556⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4104,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),Z5206,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),Z5845,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,Z7303,Z2619,Z2619⟩⟩,⟨⟨(R u102 Z292 102),(R Z4336 u107 107),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1058,Z5380,Z1058,Z1058⟩,⟨(R u102 Z1900 102),Z6306,(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z2852⟩,⟨⟨Z446,Z4572,Z446,Z446⟩,⟨(R u84 Z1215 84),Z5494,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2095 57),Z6678,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z651,Z4715,Z651,Z651⟩,⟨(R u84 Z1425 84),Z5650,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2408,Z6893,Z2408,Z2408⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4220 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z887 u20 20),Z5275,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1732,(R Z5982 u68 68),Z1732,Z1732⟩,⟨(R Z2662 u116 116),Z7377,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4371,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5400,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6398,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,Z2878⟩,⟨⟨(R u76 Z480 76),(R Z4608 u107 107),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u57 Z1244 57),Z5546,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6730 u68 68),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z692,Z4949,Z692,Z692⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),Z5772,(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6928,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4260,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,Z5303,Z935,Z935⟩,⟨(R u102 Z1755 102),Z6058,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7506,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z336 7),Z4431,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1126,Z5425,Z1126,Z1126⟩,⟨(R u71 Z2012 71),Z6482,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u76 Z573 76),Z4643,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1296,Z5568,Z1296,Z1296⟩,⟨Z2242,(R Z6805 u68 68),Z2242,Z2242⟩,Z3355⟩,⟨⟨(R u71 Z740 71),Z5015,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1539 126),(R Z5796 u107 107),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2518 57),Z6991,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4299,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5336,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u100 Z1849 100),(R Z6162 u116 116),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u126 Z2807 126),(R (R Z7757 u28 28) u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4461,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),Z5471,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u102 Z2059 102),(R Z6554 u28 28),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u121 Z2963 121)⟩,⟨⟨Z603,Z4679,Z603,Z603⟩,⟨(R (R (R Z1363 u28 28) u31 31) u155 155),(R Z5618 u107 107),(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R (R Z1363 u28 28) u31 31) u155 155)⟩,⟨Z2310,(R (R Z6843 u28 28) u68 68),Z2310,Z2310⟩,Z3428⟩,⟨⟨Z788,Z5037,Z788,Z788⟩,⟨(R u127 (R u95 Z1598 95) 127),Z5820,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨Z2570,Z7081,Z2570,Z2570⟩,(R Z3938 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31820 ok31820)
