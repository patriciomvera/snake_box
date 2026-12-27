import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s33684 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 999903580276637708) (lf 90117)) (node (lf 53330676293649) (lf 1008892084880850972) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235342531) (lf 1035953265466703926) (lf 15235342531) (lf 15235342531)) (node (lf 1108012517094375590) (lf 1130500273828397082) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 106507) (lf 1116987274648551468) (lf 855785094336987158) (lf 106507)) (node (lf 11208532105) (lf 810742494550982700) (lf 11208532105) (lf 11208532105)) (node (lf 99739700883462732043010058) (lf 954873080621727816) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121147495) (lf 138003608895536) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570224147) (lf 1116998268757737483) (lf 8781415882289246978086) (lf 5570224147)) (node (lf 12819243183) (lf 981879283881033772) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 8412697199984778100822) (lf 1744981) (lf 1744981)) (node (lf 3162383) (lf 666607518621007880) (lf 3162383) (lf 3162383))) (node (node (lf 50029725442067) (lf 1026943869403299936) (lf 999910180701945918) (lf 50029725442067)) (node (lf 2039993) (lf 8412697181293080428596) (lf 2039993) (lf 2039993)) (node (lf 123710025195735) (lf 1130512367248523272) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522881) (lf 7305793433487435923464) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1138823) (lf 85765531074571) (lf 6272586620770541846548) (lf 1138823)) (node (lf 2617548835) (lf 864776898818342940) (lf 2617548835) (lf 2617548835)) (node (lf 125907571875973) (lf 900825487046672448) (lf 125907571875973) (lf 125907571875973)) (node (lf 13355938164155175485482) (lf 134702523744288) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 112711552966797) (lf 1026919677798285323) (lf 7305631313796454940698) (lf 112711552966797)) (node (lf 7181017131) (lf 954857684640120876) (lf 7181017131) (lf 7181017131)) (node (lf 13758980293) (lf 1117002666804592712) (lf 13758980293) (lf 13758980293)) (node (lf 25233924214) (lf 1130512370872401982) (lf 25233924214) (lf 25233924214))) (node (node (lf 10182981046450943836164) (lf 109960223506504) (lf 999907980068044838) (lf 10182981046450943836164)) (node (lf 1450159) (lf 918833285130797108) (lf 1450159) (lf 1450159)) (node (lf 16577716439) (lf 9150593986731289870426) (lf 16577716439) (lf 16577716439)) (node (lf 3244315) (lf 999883788798607368) (lf 3244315) (lf 3244315))) (node (node (lf 18143888236557) (lf 1117018060974129252) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592311) (lf 1116991671688314932) (lf 4362592311) (lf 4362592311)) (node (lf 15101321377) (lf 1103478675124649996) (lf 15101321377) (lf 15101321377)) (node (lf 3375445) (lf 6493920523659648335884) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1409392645) (lf 1026906486276390940) (lf 7305658332095684329492) (lf 1409392645)) (node (lf 55528894341157) (lf 9150503880653881835548) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 8043744292016778559552) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407076245678) (lf 1130514568150859812) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695889) (lf 116557292929078) (lf 999907979262738458) (lf 1695889)) (node (lf 3020251173) (lf 7527172396562072010796) (lf 3020251173) (lf 3020251173)) (node (lf 13893198023) (lf 8486511192379956658252) (lf 13893198023) (lf 13893198023)) (node (lf 210015244697662) (lf 134703462809670) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 117110136283269) (lf 1026937272333533268) (lf 882798992432857130) (lf 117110136283269)) (node (lf 3691405347) (lf 8486367063997741006900) (lf 3691405347) (lf 3691405347)) (node (lf 16711852233) (lf 123153758896224) (lf 16711852233) (lf 16711852233)) (node (lf 3260711) (lf 6272640657369000624136) (lf 3260711) (lf 3260711))) (node (node (lf 103914654638221) (lf 8456585227) (lf 103914654638221) (lf 103914654638221)) (node (lf 1581121) (lf 1008916274136809526) (lf 1581121) (lf 1581121)) (node (lf 7047258211) (lf 1130494775867523092) (lf 7047258211) (lf 7047258211)) (node (lf 3375457) (lf 7231817308207136849932) (lf 3375457) (lf 3375457)))) (node (node (node (lf 188423) (lf 900814492802809900) (lf 999907978860085268) (lf 188423)) (node (lf 125906229502117) (lf 8486484144393913319452) (lf 125906229502117) (lf 125906229502117)) (node (lf 1477237857281687620) (lf 1026926276613275712) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 2023651) (lf 1130500274902138922) (lf 2023651) (lf 2023651))) (node (node (lf 3288473609) (lf 918839882200645643) (lf 7305766425083811184672) (lf 3288473609)) (node (lf 846773498580123788) (lf 918828890439909420) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1728595) (lf 9150566961834990714964) (lf 1728595) (lf 1728595)) (node (lf 3350935) (lf 6272523563778688778248) (lf 3350935) (lf 3350935))) (node (node (lf 12416458903) (lf 1035945568885194763) (lf 122058945527876) (lf 12416458903)) (node (lf 9002857884217955877012) (lf 9150503893848021368884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 120410684874907) (lf 1130485978969063432) (lf 120410684874907) (lf 120410684874907)) (node (lf 3359031) (lf 7305703361494888349704) (lf 3359031) (lf 3359031))) (node (node (lf 4228112407) (lf 7084360458003596869660) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933595480224) (lf 116556688949302) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61029942616103) (lf 134702523662358) (lf 61029942616103) (lf 61029942616103)) (node (lf 3482023) (lf 747674510937079820) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155659) (lf 3441023) (lf 7453376395475658784780) (lf 155659)) (node (lf 10625756967207516225552) (lf 1116978477548355612) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 46734412161093) (lf 126450951569462) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273498697) (lf 1130511268944838682) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1155211) (lf 98959670804491) (lf 7305766419586253045782) (lf 1155211)) (node (lf 12416589989) (lf 7822230229749414133804) (lf 12416589989) (lf 12416589989)) (node (lf 120410416455883) (lf 9150548940839411433544) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523800663) (lf 138001461477438) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013707411) (lf 105562445430848) (lf 891813892429758502) (lf 12013707411)) (node (lf 16040452267) (lf 1008900881645305900) (lf 16040452267) (lf 16040452267)) (node (lf 1531270608053633044) (lf 1008923972731666518) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293455) (lf 6272568599774962565128) (lf 3293455) (lf 3293455))) (node (node (lf 85232590831888008332066826) (lf 123154362876000) (lf 1071961172301643838) (lf 85232590831888008332066826)) (node (lf 172627486720042) (lf 981883683269722164) (lf 172627486720042) (lf 172627486720042)) (node (lf 8265145767599913156766) (lf 138003608567816) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3211591) (lf 8781532959386884407304) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204363) (lf 900805696441352220) (lf 7305604288900155785236) (lf 1204363)) (node (lf 6644097059) (lf 8265042150715703230492) (lf 6644097059) (lf 6644097059)) (node (lf 125908377182341) (lf 8265060184905422045248) (lf 125908377182341) (lf 125908377182341)) (node (lf 827469) (lf 1103490771094913056) (lf 827469) (lf 827469))) (node (node (lf 7527046286980976582794) (lf 98965375500340) (lf 7010510430214329516058) (lf 7527046286980976582794)) (node (lf 7181000739) (lf 1026915279751790636) (lf 7181000739) (lf 7181000739)) (node (lf 14832738501) (lf 954875278302806092) (lf 14832738501) (lf 14832738501)) (node (lf 2105595) (lf 134702925938750) (lf 2105595) (lf 2105595))) (node (node (lf 14295408787) (lf 1026932874287022156) (lf 8781559997477323096102) (lf 14295408787)) (node (lf 106114751766673) (lf 1008905279020384308) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076798001593970114710) (lf 1035947768177016922) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3440925) (lf 7010483398720960593928) (lf 3440925) (lf 3440925))) (node (node (lf 1279039888305635340) (lf 125353654730852) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 69823350956087) (lf 918839882200645686) (lf 69823350956087) (lf 69823350956087)) (node (lf 2105569) (lf 1130507969470382092) (lf 2105569) (lf 2105569)) (node (lf 3490133) (lf 7305577262904345001996) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630683653) (lf 85769020735499) (lf 828759098391920660) (lf 4630683653)) (node (lf 12148056227) (lf 8412670146501176623132) (lf 12148056227) (lf 12148056227)) (node (lf 127007083520195) (lf 9150548936441364922432) (lf 127007083520195) (lf 127007083520195)) (node (lf 17181819056) (lf 1130496976098770982) (lf 17181819056) (lf 17181819056))) (node (node (lf 1302663) (lf 123151745204235) (lf 738678306798600224) (lf 1302663)) (node (lf 3020201997) (lf 8486403088396713525292) (lf 3020201997) (lf 3020201997)) (node (lf 16040714439) (lf 9150611993433217990732) (lf 16040714439) (lf 16040714439)) (node (lf 2105569) (lf 134703731245130) (lf 2105569) (lf 2105569))) (node (node (lf 10256632915856606773254) (lf 1035944469373550603) (lf 909828291610361904) (lf 10256632915856606773254)) (node (lf 12148170899) (lf 7896107282434980642868) (lf 12148170899) (lf 12148170899)) (node (lf 1843401) (lf 1035953267077333092) (lf 1843401) (lf 1843401)) (node (lf 3195179) (lf 7231871349203642138632) (lf 3195179) (lf 3195179))) (node (node (lf 6936696433977169445004) (lf 6641602571436743295004) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 175926222913568) (lf 109959619084342) (lf 175926222913568) (lf 175926222913568)) (node (lf 7047258149) (lf 138001058529300) (lf 7047258149) (lf 7047258149)) (node (lf 3514795) (lf 6272613637970259607564) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 954857688331354156) (lf 122055723646996) (lf 1237127)) (node (lf 1368103) (lf 8486511165991677591580) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 1116998268758081600) (lf 13490512009) (lf 13490512009)) (node (lf 2056403) (lf 1130512369530224682) (lf 2056403) (lf 2056403))) (node (node (lf 11879456909) (lf 963875882433953856) (lf 882793494874718240) (lf 11879456909)) (node (lf 3288719403) (lf 8412670155297269645356) (lf 3288719403) (lf 3288719403)) (node (lf 5839151171) (lf 9150593983432754987092) (lf 5839151171) (lf 5839151171)) (node (lf 3383707) (lf 7305541231908302716936) (lf 3383707) (lf 3383707))) (node (node (lf 10805747849) (lf 1008926169741606923) (lf 108864000032838) (lf 10805747849)) (node (lf 11437512784544503578662) (lf 8265096207105371308084) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224362949183415074970) (lf 1130493675550572552) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3359035) (lf 882806691161735176) (lf 3359035) (lf 3359035))) (node (node (lf 14966595743) (lf 7896017197248293535772) (lf 14966595743) (lf 14966595743)) (node (lf 4765294659) (lf 117654858416182) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 1103490770423824406) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473779) (lf 7453250294686092181516) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 548883) (lf 116557292929035) (lf 999910177346502668) (lf 548883)) (node (lf 12953329821) (lf 7822284264148849655836) (lf 12953329821) (lf 12953329821)) (node (lf 97926090784102505085681668) (lf 8456585270) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1621361843598311496) (lf 134705073831962) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 1155085) (lf 900818886352863243) (lf 891795196571336726) (lf 1155085)) (node (lf 828759099600830600) (lf 8412526040109193527340) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 981897982156300426) (lf 981894678385999944) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7986667575) (lf 138002266783818) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 981894679258415176) (lf 1071957877524906022) (lf 14161240211)) (node (lf 8781505959783715651750) (lf 9150611975841031946284) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510330671253) (lf 1026938371241181270) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227925) (lf 7453160220494521352200) (lf 3227925) (lf 3227925))) (node (node (lf 120407194820755) (lf 1117015860944044043) (lf 122058944872516) (lf 120407194820755)) (node (lf 12953559221) (lf 9150593965840568942644) (lf 12953559221) (lf 12953559221)) (node (lf 1004422578034032798) (lf 1103463281961631756) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3342663) (lf 909801898499457032) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597587) (lf 954848892238331932) (lf 7010483405318030360596) (lf 1597587)) (node (lf 15235063971) (lf 9150485866255372320796) (lf 15235063971) (lf 15235063971)) (node (lf 8412670170696942895236) (lf 7896161332227578953792) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826438324327) (lf 138003608764448) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 385055) (lf 98964502642699) (lf 999892586099720218) (lf 385055)) (node (lf 95669055742090) (lf 7379562415175108132908) (lf 95669055742090) (lf 95669055742090)) (node (lf 1695823) (lf 8412679180088710447180) (lf 1695823) (lf 1695823)) (node (lf 2105565) (lf 1130512371275055172) (lf 2105565) (lf 2105565))) (node (node (lf 12147990677) (lf 1117004867103031372) (lf 909828291207708714) (lf 12147990677)) (node (lf 1581233) (lf 98964502659124) (lf 1581233) (lf 1581233)) (node (lf 1761493) (lf 119855224012890) (lf 1761493) (lf 1761493)) (node (lf 3211553) (lf 999887087333539848) (lf 3211553) (lf 3211553))) (node (node (lf 103914654638235) (lf 1117019160485757030) (lf 103914654638235) (lf 103914654638235)) (node (lf 69823216672799) (lf 1008911876090232886) (lf 69823216672799) (lf 69823216672799)) (node (lf 7181492323) (lf 134705073717260) (lf 7181492323) (lf 7181492323)) (node (lf 3424599) (lf 8781316788803793485836) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000375941) (lf 1116978478823964700) (lf 891813891221798932) (lf 10000375941)) (node (lf 125906229436579) (lf 8043744272225569259548) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466154191170060422) (lf 981890280339488832) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 679987) (lf 1103486373450989606) (lf 679987) (lf 679987))) (node (node (lf 1695903) (lf 126453166161974) (lf 828755800662294560) (lf 1695903)) (node (lf 103915460059301) (lf 7822338316140471222316) (lf 103915460059301) (lf 103915460059301)) (node (lf 1843407) (lf 1035940072937799756) (lf 1843407) (lf 1843407)) (node (lf 3187075) (lf 16846143592) (lf 3187075) (lf 3187075))) (node (node (lf 84023517546408279781031942) (lf 1117009263874179083) (lf 882802290967740464) (lf 84023517546408279781031942)) (node (lf 169328347856916) (lf 900818888634728500) (lf 169328347856916) (lf 169328347856916)) (node (lf 1794139) (lf 1117019159479009382) (lf 1794139) (lf 1794139)) (node (lf 3244337) (lf 8781397851398063046664) (lf 3244337) (lf 3244337))) (node (node (lf 8117414155484147122316) (lf 7527046286976412385308) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691389089) (lf 1035940071326974006) (lf 106115691389089) (lf 106115691389089)) (node (lf 125909316706469) (lf 134705073782804) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457383) (lf 7305631306099873546252) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1188959098322862084) (lf 1008900880973791243) (lf 7305604289999667413014) (lf 1188959098322862084)) (node (lf 10847144912192639614982) (lf 1026906484061798428) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490495625) (lf 8412634141893413404744) (lf 13490495625) (lf 13490495625)) (node (lf 1728691) (lf 1130534359763107882) (lf 1728691) (lf 1728691))) (node (node (lf 1319057) (lf 1026926277485690944) (lf 7010510435711887654948) (lf 1319057)) (node (lf 3154468903) (lf 954857687458938924) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 9150611997831264501844) (lf 14698586323) (lf 14698586323)) (node (lf 3260681) (lf 8781280757807751200776) (lf 3260681) (lf 3260681))) (node (node (lf 1515669) (lf 1035947770391609434) (lf 14899675240) (lf 1515669)) (node (lf 12953526453) (lf 954862085505450036) (lf 12953526453) (lf 12953526453)) (node (lf 14832853197) (lf 1103478674856214536) (lf 14832853197) (lf 14832853197)) (node (lf 3506491) (lf 101164197412872) (lf 3506491) (lf 3506491))) (node (node (lf 12819095703) (lf 810733701947621404) (lf 12819095703) (lf 12819095703)) (node (lf 6644359235) (lf 1026940568519524406) (lf 6644359235) (lf 6644359235)) (node (lf 127008828350631) (lf 138003608682518) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408249) (lf 7305703363693911605260) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1138821) (lf 774704900767711243) (lf 5682272796012252938260) (lf 1138821)) (node (lf 12953329809) (lf 8412580074508629049372) (lf 12953329809) (lf 12953329809)) (node (lf 125907840311491) (lf 7896107289032050409536) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181459531) (lf 1130493677161185312) (lf 7181459531) (lf 7181459531))) (node (node (lf 81000834017446539126980612) (lf 963869282075574283) (lf 6272613645666841002010) (lf 81000834017446539126980612)) (node (lf 101166882275464) (lf 810742499382820908) (lf 101166882275464) (lf 101166882275464)) (node (lf 42336231399437) (lf 1026930673317609544) (lf 42336231399437) (lf 42336231399437)) (node (lf 136356019618006) (lf 16845832296) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 46732801122323) (lf 109958276907015) (lf 7305793449980110340134) (lf 46732801122323)) (node (lf 11215908654132681342992) (lf 1116987273641803820) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1540295949585891398) (lf 1117010363385987158) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3277079) (lf 6125012661583527231496) (lf 3277079) (lf 3277079))) (node (node (lf 981870491076804746) (lf 1035953267681312868) (lf 1071965570348154950) (lf 981870491076804746)) (node (lf 12685058205) (lf 9150611980239078457396) (lf 12685058205) (lf 12685058205)) (node (lf 23623114784) (lf 1130491476795719692) (lf 23623114784) (lf 23623114784)) (node (lf 3244363) (lf 5903624713299868942348) (lf 3244363) (lf 3244363)))) (node (node (node (lf 872488965) (lf 981870490002604060) (lf 720657311219318804) (lf 872488965)) (node (lf 12013887651) (lf 8043699236229295472668) (lf 12013887651) (lf 12013887651)) (node (lf 56629748359235) (lf 8486457142587358347328) (lf 56629748359235) (lf 56629748359235)) (node (lf 13503516619794991923246) (lf 1130500274499485732) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187979) (lf 105562444922934) (lf 7305766421785276301338) (lf 1187979)) (node (lf 26941055131685) (lf 8412580083304722071596) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695947) (lf 8265123241897275113548) (lf 1695947) (lf 1695947)) (node (lf 1810621) (lf 1130534361507938372) (lf 1810621) (lf 1810621))) (node (node (lf 14295670933) (lf 963886874261880843) (lf 7453340383171314171946) (lf 14295670933)) (node (lf 3691421747) (lf 7896071253637961613364) (lf 3691421747) (lf 3691421747)) (node (lf 1761481) (lf 9150612004428334268512) (lf 1761481) (lf 1761481)) (node (lf 3227941) (lf 7010501413119470108680) (lf 3227941) (lf 3227941))) (node (node (lf 121506572230797) (lf 126452293746699) (lf 121506572230797) (lf 121506572230797)) (node (lf 12886466718) (lf 1116998268757737526) (lf 12886466718) (lf 12886466718)) (node (lf 15504007363) (lf 1130534357749841932) (lf 15504007363) (lf 15504007363)) (node (lf 3440987) (lf 6125012663782550487052) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221666949) (lf 94561624227851) (lf 999903580813508628) (lf 13221666949)) (node (lf 12148056197) (lf 9150548916650155622428) (lf 12148056197) (lf 12148056197)) (node (lf 57729259987013) (lf 1008911878103760960) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007267) (lf 134705073930278) (lf 2007267) (lf 2007267))) (node (node (lf 1140957193) (lf 8456159243) (lf 855785095008075808) (lf 1140957193)) (node (lf 103915728511117) (lf 8412634126500250615852) (lf 103915728511117) (lf 103915728511117)) (node (lf 1843401) (lf 9150548947436481200212) (lf 1843401) (lf 1843401)) (node (lf 3260675) (lf 5534653800828964536328) (lf 3260675) (lf 3260675))) (node (node (lf 963857191810515078) (lf 981902375839809622) (lf 909831590682116158) (lf 963857191810515078)) (node (lf 103915996881045) (lf 7896125296833490157620) (lf 103915996881045) (lf 103915996881045)) (node (lf 1558295504352788506) (lf 1103458883646619656) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391797) (lf 7453250292487068925960) (lf 3391797) (lf 3391797))) (node (node (lf 2214846487) (lf 8486276978811053899804) (lf 2214846487) (lf 2214846487)) (node (lf 106115288670369) (lf 1008922871206674486) (lf 106115288670369) (lf 106115288670369)) (node (lf 134155788124324) (lf 1130493676490096662) (lf 134155788124324) (lf 134155788124324)) (node (lf 3244399) (lf 828753600296828940) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1188989885118226438) (lf 1035922479140667403) (lf 828753600967917590) (lf 1188989885118226438)) (node (lf 15503581351) (lf 1035913684658733084) (lf 15503581351) (lf 15503581351)) (node (lf 58829979623499) (lf 8412670170690432434248) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007253) (lf 1103490772168654896) (lf 2007253) (lf 2007253))) (node (node (lf 1812111379) (lf 105560230330375) (lf 101166076461092) (lf 1812111379)) (node (lf 7449468967) (lf 963864885371519020) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 1035944470984310868) (lf 14430134467) (lf 14430134467)) (node (lf 3195149) (lf 7231790284410349322248) (lf 3195149) (lf 3195149))) (node (node (lf 1515657) (lf 1117012562409111563) (lf 882809987549134910) (lf 1515657)) (node (lf 16711622837) (lf 963869283418030132) (lf 16711622837) (lf 16711622837)) (node (lf 15101304989) (lf 1103486371437723656) (lf 15101304989) (lf 15101304989)) (node (lf 3375425) (lf 7453340364479616499720) (lf 3375425) (lf 3375425))) (node (node (lf 1318945) (lf 900805692213346332) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 1026943867054456886) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 1130491477735243802) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506553) (lf 122058139861004) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 855760901994168332) (lf 155653)) (node (lf 10625612834976808796176) (lf 1026906483658768412) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235375299) (lf 125351439925302) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720617126) (lf 138001058578458) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 221195) (lf 1116987273641295883) (lf 891813891356016662) (lf 221195)) (node (lf 12416589991) (lf 7084360466799689891884) (lf 12416589991) (lf 12416589991)) (node (lf 99740291179273090748661770) (lf 8412679177889687191624) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147479) (lf 134701986414640) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570256915) (lf 1116998270033264704) (lf 828759099599880230) (lf 5570256915)) (node (lf 16040468655) (lf 9150566939844758159404) (lf 16040468655) (lf 16040468655)) (node (lf 46734814781461) (lf 9150566962934502342742) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211535) (lf 5682272789415183171592) (lf 3211535) (lf 3211535))) (node (node (lf 6107144219) (lf 1026943867054456843) (lf 909831585313407038) (lf 6107144219)) (node (lf 4228276267) (lf 8486484157588052852788) (lf 4228276267) (lf 4228276267)) (node (lf 122610245099727) (lf 1103492968507588616) (lf 122610245099727) (lf 122610245099727)) (node (lf 3547567) (lf 7453367386077380771848) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204359) (lf 85771235541020) (lf 828747003763834900) (lf 1204359)) (node (lf 2885984291) (lf 7527172387765978988572) (lf 2885984291) (lf 2885984291)) (node (lf 125908377247941) (lf 7822338327135587500096) (lf 125908377247941) (lf 125908377247941)) (node (lf 876645) (lf 138001058627616) (lf 876645) (lf 876645))) (node (node (lf 6346382602072256233604) (lf 1026919680415924276) (lf 7453205266386399789082) (lf 6346382602072256233604)) (node (lf 3154468899) (lf 963864884029079596) (lf 3154468899) (lf 3154468899)) (node (lf 14832738507) (lf 109959619362888) (lf 14832738507) (lf 14832738507)) (node (lf 25233924200) (lf 1130514569895690302) (lf 25233924200) (lf 25233924200))) (node (node (lf 10182981059645553156114) (lf 954875280248963148) (lf 891803992664358950) (lf 10182981059645553156114)) (node (lf 12953460911) (lf 954862082686631988) (lf 12953460911) (lf 12953460911)) (node (lf 14967038103) (lf 1026940568922259546) (lf 14967038103) (lf 14967038103)) (node (lf 3277083) (lf 6125039683181291503624) (lf 3277083) (lf 3277083))) (node (node (lf 15944730714125) (lf 1117018059967332363) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592303) (lf 98964503085108) (lf 4362592303) (lf 4362592303)) (node (lf 17248821471) (lf 1130500272888872972) (lf 17248821471) (lf 17248821471)) (node (lf 3391829) (lf 828743704692031500) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483134469) (lf 1035913685262712860) (lf 747678908983590932) (lf 2483134469)) (node (lf 55528894275589) (lf 918820094346887196) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217785703672605851654) (lf 8265105220901695832128) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2105583) (lf 134705073913892) (lf 2105583) (lf 2105583))) (node (node (lf 1302667) (lf 117656804573238) (lf 999910178286026778) (lf 1302667)) (node (lf 26941055082509) (lf 7822320301741961707564) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 1008918473831350348) (lf 14966972619) (lf 14966972619)) (node (lf 210015244632126) (lf 138001997692998) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 7822230220957683957892) (lf 1026937269984591883) (lf 891806191687614506) (lf 7822230220957683957892)) (node (lf 417827) (lf 864790091615698996) (lf 417827) (lf 417827)) (node (lf 1745097) (lf 1117015861346893920) (lf 1745097) (lf 1745097)) (node (lf 3309863) (lf 6494001586253917896712) (lf 3309863) (lf 3309863))) (node (node (lf 121506840682637) (lf 9329164394) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356162593) (lf 1026930672914726966) (lf 35738356162593) (lf 35738356162593)) (node (lf 6778806341) (lf 1130496974890811412) (lf 6778806341) (lf 6778806341)) (node (lf 3408225) (lf 7305604284502109274124) (lf 3408225) (lf 3408225)))) (node (node (node (lf 319495) (lf 918828891043889196) (lf 891794097059708948) (lf 319495)) (node (lf 125905692565637) (lf 9150566931048665137180) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512069) (lf 1035933474525855808) (lf 13490512069) (lf 13490512069)) (node (lf 2023635) (lf 138001058709546) (lf 2023635) (lf 2023635))) (node (node (lf 3288604689) (lf 918839886428602432) (lf 999903581618815008) (lf 3288604689)) (node (lf 846771849111306380) (lf 7896161321232462676012) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5839167571) (lf 981901275455766612) (lf 5839167571) (lf 5839167571)) (node (lf 3449251) (lf 6493884492663606050824) (lf 3449251) (lf 3449251))) (node (node (lf 1319063) (lf 1117010364392734806) (lf 107764488405060) (lf 1319063)) (node (lf 9002857885867424645268) (lf 918833288486420532) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956933029675210) (lf 1130488177992351752) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408183) (lf 7453277314084833198088) (lf 3408183) (lf 3408183))) (node (node (lf 10805829787) (lf 7379508363183486566428) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933327044768) (lf 981902372551442486) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 57731273252903) (lf 138001058545686) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359091) (lf 828755799320117260) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286731) (lf 3506559) (lf 999907978323214348) (lf 286731)) (node (lf 10805829789) (lf 85770363125788) (lf 10805829789) (lf 10805829789)) (node (lf 55530505183301) (lf 1117019159478976566) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500755017) (lf 1103490770692259866) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1269899) (lf 98965375074356) (lf 7305793441184017317910) (lf 1269899)) (node (lf 11879620745) (lf 7896017206044386557996) (lf 11879620745) (lf 11879620745)) (node (lf 120410282221763) (lf 963880279876485192) (lf 120410282221763) (lf 120410282221763)) (node (lf 8523800631) (lf 134703329247300) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161191059) (lf 918844284206678088) (lf 909828290939273254) (lf 14161191059)) (node (lf 12819226791) (lf 1008900882987483180) (lf 12819226791) (lf 12819226791)) (node (lf 186922681532436) (lf 8486529212276024311894) (lf 186922681532436) (lf 186922681532436)) (node (lf 3326223) (lf 828744803935240200) (lf 3326223) (lf 3326223))) (node (node (lf 87421711769747) (lf 123152416636939) (lf 7453376426261984362564) (lf 87421711769747)) (node (lf 172627486720026) (lf 8412724202890844700724) (lf 172627486720026) (lf 172627486720026)) (node (lf 1008928926708973726) (lf 134699302060040) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3227975) (lf 7453376393276635529224) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335435) (lf 900805696709787676) (lf 7453178241490100633620) (lf 1335435)) (node (lf 11208532131) (lf 8412616103305648078876) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167502018) (lf 8412634137495366893632) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 827437) (lf 1130512368859136032) (lf 827437) (lf 827437))) (node (node (lf 253969) (lf 1116991672695062580) (lf 7305658335394219212826) (lf 253969)) (node (lf 90068884478223274941366282) (lf 1035922479140749356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758931085) (lf 9150539935839179931724) (lf 13758931085) (lf 13758931085)) (node (lf 2056413) (lf 138001460822078) (lf 2056413) (lf 2056413))) (node (node (lf 99516339626131) (lf 1035940071326973963) (lf 122056931606566) (lf 99516339626131)) (node (lf 12953460909) (lf 1026919677798301748) (lf 12953460909) (lf 12953460909)) (node (lf 15101255893) (lf 9150621008329054142554) (lf 15101255893) (lf 15101255893)) (node (lf 3490077) (lf 7231844327605877866504) (lf 3490077) (lf 3490077))) (node (node (lf 1279038238836817932) (lf 126452897759334) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4228309039) (lf 954868679756480566) (lf 4228309039) (lf 4228309039)) (node (lf 1843361) (lf 1103490769752735756) (lf 1843361) (lf 1843361)) (node (lf 3539285) (lf 7453151215494289850380) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9463472261) (lf 85771235967004) (lf 7305703368091958116372) (lf 9463472261)) (node (lf 15369281699) (lf 954848890023739420) (lf 15369281699) (lf 15369281699)) (node (lf 127008023044291) (lf 963875881829974080) (lf 127008023044291) (lf 127008023044291)) (node (lf 974931) (lf 1130500274633703462) (lf 974931) (lf 974931))) (node (node (lf 1433735) (lf 125351036895243) (lf 828753601639006240) (lf 1433735)) (node (lf 97318390292645) (lf 900814490588217388) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 1026932873683042380) (lf 16040845519) (lf 16040845519)) (node (lf 2105537) (lf 138002266128458) (lf 2105537) (lf 2105537))) (node (node (lf 10256777031044682629126) (lf 116555346771979) (lf 101166881767472) (lf 10256777031044682629126)) (node (lf 98968060313746) (lf 8265042163909842763828) (lf 98968060313746) (lf 98968060313746)) (node (lf 2040033) (lf 1117018059967381604) (lf 2040033) (lf 2040033)) (node (lf 3244331) (lf 7305658325498614562824) (lf 3244331) (lf 3244331))) (node (node (lf 8117288054694580748428) (lf 774704901438930972) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691421881) (lf 954875276826345526) (lf 106115691421881) (lf 106115691421881)) (node (lf 57731139018789) (lf 1103486372243030036) (lf 57731139018789) (lf 57731139018789)) (node (lf 3539297) (lf 6493974566855176880140) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1368199) (lf 963864887586111532) (lf 1071938082557460500) (lf 1368199)) (node (lf 30239724199971) (lf 1008892085552283676) (lf 30239724199971) (lf 30239724199971)) (node (lf 13490512009) (lf 105561572851776) (lf 13490512009) (lf 13490512009)) (node (lf 2056371) (lf 1130514568553513002) (lf 2056371) (lf 2056371))) (node (node (lf 1187981) (lf 981890281211904064) (lf 999907979665391648) (lf 1187981)) (node (lf 3288719399) (lf 8486457131592242069548) (lf 3288719399) (lf 3288719399)) (node (lf 5839151123) (lf 1008922873220038740) (lf 5839151123) (lf 5839151123)) (node (lf 3178761) (lf 7453115184498247565320) (lf 3178761) (lf 3178761))) (node (node (lf 1319061) (lf 1026940571136852058) (lf 1071965575314260038) (lf 1319061)) (node (lf 11437512784544503578646) (lf 8412670159695316156468) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224371956382669815962) (lf 1130494775062216712) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3391803) (lf 891813890416492552) (lf 3391803) (lf 3391803))) (node (node (lf 10671579287) (lf 8043591149838238384156) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 1117010363385823286) (lf 5033730115) (lf 5033730115)) (node (lf 108203214755541699262988326) (lf 1130512368188047382) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3506547) (lf 999892585160196108) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548899) (lf 123154362793995) (lf 909804097522712588) (lf 548899)) (node (lf 15100813469) (lf 7896071240443822080028) (lf 15100813469) (lf 15100813469)) (node (lf 97926681079912863791333380) (lf 136347898544182) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1621361843598295112) (lf 138003608715290) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 42334217805837) (lf 954862086109429812) (lf 122055857864726) (lf 42334217805837)) (node (lf 101166882275492) (lf 8486313016404165951532) (lf 101166882275492) (lf 101166882275492)) (node (lf 981896882577490058) (lf 8412724213885960978504) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16712130791) (lf 16443490488) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 1008916276754251848) (lf 7231979452087373643814) (lf 7748434236364146507923)) (node (lf 1450033) (lf 1026915281496997932) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 1035945569153761366) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162391) (lf 999881589775319048) (lf 3162391) (lf 3162391))) (node (node (lf 711654513434574986) (lf 1117015862219309152) (lf 1071964470836527172) (lf 711654513434574986)) (node (lf 12953559213) (lf 1008905281033994292) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 1130484879725854732) (lf 1843297) (lf 1843297)) (node (lf 3457353) (lf 1071931485487693832) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597603) (lf 963856091224653852) (lf 7231844334202947633172) (lf 1597603)) (node (lf 11476983971) (lf 900805695837372444) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172896167501956) (lf 8043735284817523802176) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61030076833871) (lf 1130534359092019232) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 647199) (lf 98965375664180) (lf 855785094605422618) (lf 647199)) (node (lf 94569476931722) (lf 7527136367765052981292) (lf 94569476931722) (lf 94569476931722)) (node (lf 5302214727) (lf 8486466156383682871372) (lf 5302214727) (lf 5302214727)) (node (lf 2105533) (lf 134705074176068) (lf 2105533) (lf 2105533))) (node (node (lf 14295474325) (lf 112158642372619) (lf 122058140106794) (lf 14295474325)) (node (lf 1450129) (lf 7379562419573154644020) (lf 1450129) (lf 1450129)) (node (lf 16711950551) (lf 1117012562812010586) (lf 16711950551) (lf 16711950551)) (node (lf 3244321) (lf 720650714149552136) (lf 3244321) (lf 3244321))) (node (node (lf 86322065875085) (lf 1117019159478976523) (lf 86322065875085) (lf 86322065875085)) (node (lf 96114251527134608588390430) (lf 1026926274868150326) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15504023779) (lf 138003608600588) (lf 15504023779) (lf 15504023779)) (node (lf 3490135) (lf 5682272791614206427148) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074117765) (lf 85771236130844) (lf 909828289731313684) (lf 11074117765)) (node (lf 12148121765) (lf 8265105201110486532124) (lf 12148121765) (lf 12148121765)) (node (lf 8486466157489772093574) (lf 8412724209487914467392) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1666396739890462770) (lf 1130507971215212582) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695919) (lf 9329000502) (lf 765699904562872352) (lf 1695919)) (node (lf 95119232770189) (lf 7896125292435443646508) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679561) (lf 1117004865827848268) (lf 1679561) (lf 1679561)) (node (lf 3195139) (lf 138004683014254) (lf 3195139) (lf 3195139))) (node (node (lf 10671546515) (lf 1117009265149542484) (lf 891809490222497840) (lf 10671546515)) (node (lf 1387137825643986964) (lf 9150485879449511854132) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 190221619183690) (lf 126452293779558) (lf 190221619183690) (lf 190221619183690)) (node (lf 3260721) (lf 828755799051681800) (lf 3260721) (lf 3260721))) (node (node (lf 8117414157133615890572) (lf 7822194192156302082076) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 141300197744825) (lf 112157300195382) (lf 141300197744825) (lf 141300197744825)) (node (lf 134155788370116) (lf 1130534358286712852) (lf 134155788370116) (lf 134155788370116)) (node (lf 3309929) (lf 7453205258689818394636) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9740205138888510980100) (lf 1026915282100977708) (lf 7010483406417541988374) (lf 9740205138888510980100)) (node (lf 10847144912193109417990) (lf 9150611967044938924060) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1646729) (lf 918844282260521032) (lf 1646729) (lf 1646729)) (node (lf 9224480056518695862450) (lf 138001058758704) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1450129) (lf 1035933476472012864) (lf 7305658340891777351716) (lf 1450129)) (node (lf 4228243499) (lf 8265105209906579554348) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 1026937271729553492) (lf 14295916739) (lf 14295916739)) (node (lf 3293449) (lf 5682263782215928414216) (lf 3293449) (lf 3293449))) (node (node (lf 12416458889) (lf 119855827992666) (lf 130856783380590) (lf 12416458889)) (node (lf 136902151184565) (lf 8043744285419708792884) (lf 136902151184565) (lf 136902151184565)) (node (lf 14832853149) (lf 1130500272620437512) (lf 14832853149) (lf 14832853149)) (node (lf 3522875) (lf 1071957875511640072) (lf 3522875) (lf 3522875))) (node (node (lf 14966579351) (lf 9150395794262824747036) (lf 14966579351) (lf 14966579351)) (node (lf 6644392003) (lf 1035947767908483126) (lf 6644392003) (lf 6644392003)) (node (lf 135805726941383) (lf 134700241584150) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424633) (lf 855785093665898508) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204357) (lf 774704907143184412) (lf 7305586274501646270484) (lf 1204357)) (node (lf 15101075617) (lf 8486367050803601473564) (lf 15101075617) (lf 15101075617)) (node (lf 125908377182403) (lf 8265042170506912530496) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181459499) (lf 1130494776672829472) (lf 7181459499) (lf 7181459499))) (node (node (lf 95118293082253) (lf 981883680853491723) (lf 828750302701420570) (lf 95118293082253)) (node (lf 101166882259080) (lf 864785690750533676) (lf 101166882259080) (lf 101166882259080)) (node (lf 5167996941) (lf 9150611991234194735176) (lf 5167996941) (lf 5167996941)) (node (lf 2039929) (lf 138004682702958) (lf 2039929) (lf 2039929))) (node (node (lf 29139004465157) (lf 109960223342664) (lf 999906880556400678) (lf 29139004465157)) (node (lf 1369129474381430800) (lf 94566456573996) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1540295949585891350) (lf 117656200757334) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3293463) (lf 828747002958528520) (lf 3293463) (lf 3293463))) (node (node (lf 981871590588432522) (lf 1035953265466703883) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12684992669) (lf 1026919679543509044) (lf 12684992669) (lf 12684992669)) (node (lf 23623114784) (lf 1130493675819008012) (lf 23623114784) (lf 23623114784)) (node (lf 3293515) (lf 6051198665889813790732) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409359877) (lf 1008892084880637963) (lf 6272631656766815633428) (lf 1409359877)) (node (lf 15235113123) (lf 8412634117704157593628) (lf 15235113123) (lf 15235113123)) (node (lf 47834058006599) (lf 954868681233039424) (lf 47834058006599) (lf 47834058006599)) (node (lf 13503584176538181550126) (lf 138001058660388) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1187975) (lf 109960223064118) (lf 7453340374375221149722) (lf 1187975)) (node (lf 26941055131661) (lf 8486367059599694495788) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695943) (lf 981896876067078220) (lf 1695943) (lf 1695943)) (node (lf 1153058959936684220) (lf 1130514570432561222) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 99516339626117) (lf 981901273039798283) (lf 999903582289903658) (lf 99516339626117)) (node (lf 434227) (lf 8043645206227906461748) (lf 434227) (lf 434227)) (node (lf 2040023) (lf 1026943868799320160) (lf 2040023) (lf 2040023)) (node (lf 3162407) (lf 7231862342004387381256) (lf 3162407) (lf 3162407))) (node (node (lf 88521223348365) (lf 126453166358630) (lf 88521223348365) (lf 88521223348365)) (node (lf 105565935485086) (lf 918844280247222326) (lf 105565935485086) (lf 105565935485086)) (node (lf 15504007331) (lf 1130485979774369812) (lf 15504007331) (lf 15504007331)) (node (lf 3490139) (lf 6272586616372495335436) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221798021) (lf 94567328563244) (lf 7305793440084505690132) (lf 13221798021)) (node (lf 15369412773) (lf 963856090620674076) (lf 15369412773) (lf 15369412773)) (node (lf 40136939708425) (lf 8486529200181396406336) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007251) (lf 138003608813606) (lf 2007251) (lf 2007251))) (node (node (lf 2214731789) (lf 9329164342) (lf 891813892027105312) (lf 2214731789)) (node (lf 103915460010125) (lf 8486421102795223040044) (lf 103915460010125) (lf 103915460010125)) (node (lf 1646737) (lf 963886876946251860) (lf 1646737) (lf 1646737)) (node (lf 3285391) (lf 5682227753418909384712) (lf 3285391) (lf 3285391))) (node (node (lf 10805764245) (lf 1008923973335646294) (lf 122058542874686) (lf 10805764245)) (node (lf 9002857885867424759972) (lf 8265060178308352278580) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510733373595) (lf 1130480481410842632) (lf 121510733373595) (lf 121510733373595)) (node (lf 3424565) (lf 999892584891760648) (lf 3424565) (lf 3424565))) (node (node (lf 4228128799) (lf 774704904928591900) (lf 4228128799) (lf 4228128799)) (node (lf 7121298999747529801888) (lf 1026937269984591926) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1892455) (lf 1130494776001740822) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 7305658327697637818380) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1187977) (lf 1035922481624170540) (lf 7305658333195195957270) (lf 1187977)) (node (lf 1035923583015338118) (lf 1116978477548781596) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829174300739) (lf 8486457146985404858440) (lf 58829174300739) (lf 58829174300739)) (node (lf 2007221) (lf 1130512369932877872) (lf 2007221) (lf 2007221))) (node (node (lf 5570207763) (lf 105560230330379) (lf 7305766427282834440228) (lf 5570207763)) (node (lf 7449600047) (lf 963864886713696300) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 1117009263874359380) (lf 14430134419) (lf 14430134419)) (node (lf 3244301) (lf 7305577260705321746440) (lf 3244301) (lf 3244301))) (node (node (lf 828750302433935496) (lf 1117012563684425818) (lf 999907981678657598) (lf 828750302433935496)) (node (lf 1581241) (lf 9150548929844295155764) (lf 1581241) (lf 1581241)) (node (lf 14832804045) (lf 1130507969201946632) (lf 14832804045) (lf 14832804045)) (node (lf 3408193) (lf 999903580008202248) (lf 3408193) (lf 3408193))) (node (node (lf 53328528793629) (lf 918820090991263772) (lf 53328528793629) (lf 53328528793629)) (node (lf 15235326147) (lf 1035951066443415606) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846534) (lf 1130493676758532122) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3539321) (lf 101164465848332) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 7305793435686459179020) (lf 286725)) (node (lf 10625756950164884652048) (lf 1035913683047727132) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1613893) (lf 1117018059967332406) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 1103486372645683226) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 352267) (lf 1116987274916986924) (lf 122058139942934) (lf 352267)) (node (lf 11879637129) (lf 7379508371979579588652) (lf 11879637129) (lf 11879637129)) (node (lf 99740291233317385855918090) (lf 8486466154184659615816) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121147447) (lf 1130534360165761072) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 105562176995392) (lf 855785095410728998) (lf 10134659219)) (node (lf 11745452199) (lf 981879285223211052) (lf 11745452199) (lf 11745452199)) (node (lf 186922681647172) (lf 981902374967394390) (lf 186922681647172) (lf 186922681647172)) (node (lf 3244303) (lf 5903633718300100444168) (lf 3244303) (lf 3244303))) (node (node (lf 6107160603) (lf 1035951068658057312) (lf 122058542219326) (lf 6107160603)) (node (lf 4228210715) (lf 981883681927544884) (lf 4228210715) (lf 4228210715)) (node (lf 122610245099679) (lf 1130514566271811592) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195205) (lf 999906878543134728) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335431) (lf 864776894657298443) (lf 7010456383720266088468) (lf 1335431)) (node (lf 2886000675) (lf 7822320292945868685340) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289221) (lf 7896125303430559924288) (lf 117111747289221) (lf 117111747289221)) (node (lf 876621) (lf 1103486373048336416) (lf 876621) (lf 876621))) (node (node (lf 7526974222789667537028) (lf 1035926877187244043) (lf 7305649328194964455450) (lf 7526974222789667537028)) (node (lf 58827026554915) (lf 981879282806997036) (lf 58827026554915) (lf 58827026554915)) (node (lf 13758980237) (lf 8265096220299510841420) (lf 13758980237) (lf 13758980237)) (node (lf 1153058410315284664) (lf 134705074126910) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537312403) (lf 981896874993221643) (lf 8781541983078813581350) (lf 10537312403)) (node (lf 12953460909) (lf 963869282075590708) (lf 12953460909) (lf 12953460909)) (node (lf 14430036119) (lf 9150612001129799385178) (lf 14430036119) (lf 14430036119)) (node (lf 3375389) (lf 6493974564656153624584) (lf 3375389) (lf 3375389))) (node (node (lf 18143888187405) (lf 1117018061242564708) (lf 18143888187405) (lf 18143888187405)) (node (lf 8523358271) (lf 1116991672091082804) (lf 8523358271) (lf 8523358271)) (node (lf 15101321377) (lf 134702523580428) (lf 15101321377) (lf 15101321377)) (node (lf 3424597) (lf 7010429357724455305228) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630618117) (lf 1035913683047514123) (lf 6494019607249497178132) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 8043735265026314502172) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821732469624815622) (lf 8412679173491640680512) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958065) (lf 138003608797220) (lf 1958065) (lf 1958065))) (node (node (lf 1433739) (lf 119856096297014) (lf 1071978767440527386) (lf 1433739)) (node (lf 3288703013) (lf 7896107278036934131756) (lf 3288703013) (lf 3288703013)) (node (lf 16040714443) (lf 8486529206778466173004) (lf 16040714443) (lf 16040714443)) (node (lf 2105593) (lf 1130534361642156102) (lf 2105593) (lf 2105593))) (node (node (lf 1237015) (lf 1026937272601968724) (lf 8781541985277836836906) (lf 1237015)) (node (lf 417811) (lf 9150449850652492824628) (lf 417811) (lf 417811)) (node (lf 2040021) (lf 1035953265735155812) (lf 2040021) (lf 2040021)) (node (lf 3326247) (lf 828753600028393480) (lf 3326247) (lf 3326247))) (node (node (lf 103914386137229) (lf 136348502573176) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926223028272) (lf 109958276907062) (lf 175926223028272) (lf 175926223028272)) (node (lf 6778806309) (lf 1130500273425743892) (lf 6778806309) (lf 6778806309)) (node (lf 3440993) (lf 7453178237092054122508) (lf 3440993) (lf 3440993)))) (node (node (node (lf 581639) (lf 918828891312324652) (lf 8781541973183208931348) (lf 581639)) (node (lf 125906229436549) (lf 981870489130188828) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512069) (lf 9150620994035402981440) (lf 13490512069) (lf 13490512069)) (node (lf 2023603) (lf 1130507971483648042) (lf 2023603) (lf 2023603))) (node (node (lf 9731940489) (lf 954868679756480519) (lf 855771897110446112) (lf 9731940489)) (node (lf 846773498580074636) (lf 8043735273822407524396) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6107603027) (lf 8412724220483030745172) (lf 6107603027) (lf 6107603027)) (node (lf 3514795) (lf 828739306377019400) (lf 3514795) (lf 3514795))) (node (node (lf 1237129) (lf 1117010363385823243) (lf 909835988728627270) (lf 1237129)) (node (lf 30239992635415) (lf 7896161325630509187124) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675162) (lf 1103469878763061256) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3424567) (lf 792708308187611144) (lf 3424567) (lf 3424567))) (node (node (lf 10805829783) (lf 7527082315773431414812) (lf 10805829783) (lf 10805829783)) (node (lf 9445602263833815416992) (lf 1008923970718318646) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61029808136231) (lf 1130507970141470742) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391859) (lf 7010528436916257636364) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548875) (lf 3539327) (lf 891789699013197836) (lf 548875)) (node (lf 12953329823) (lf 7379562406379015110684) (lf 12953329823) (lf 12953329823)) (node (lf 55531042054213) (lf 126452293746742) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500738633) (lf 1130512368456482842) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1400971) (lf 864790088797028363) (lf 882787997316579350) (lf 1400971)) (node (lf 12416491657) (lf 8043591158634331406380) (lf 12416491657) (lf 12416491657)) (node (lf 8043708269824413548682) (lf 8486484168583169130568) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986798679) (lf 134703463465030) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111059) (lf 954873081225707592) (lf 122058140074022) (lf 10403111059)) (node (lf 16040452263) (lf 8486529189186280128556) (lf 16040452263) (lf 16040452263)) (node (lf 14295916741) (lf 1026938369899003990) (lf 14295916741) (lf 14295916741)) (node (lf 3178773) (lf 7231799291609604079624) (lf 3178773) (lf 3178773))) (node (node (lf 120407194837147) (lf 123154631311456) (lf 8781541999571487998020) (lf 120407194837147)) (node (lf 172627486654490) (lf 8486511179185817124916) (lf 172627486654490) (lf 172627486654490)) (node (lf 1008928926708908190) (lf 1103512759717183496) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260743) (lf 999907978054778888) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597579) (lf 954848891969896476) (lf 6272613642368306118676) (lf 1597579)) (node (lf 11476967587) (lf 8486403079600620503068) (lf 11476967587) (lf 11476967587)) (node (lf 7822338331541218279556) (lf 8486421113790339317824) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 630829) (lf 1130514567882424352) (lf 630829) (lf 630829))) (node (node (lf 385041) (lf 1116991671687872523) (lf 999890387076431898) (lf 385041)) (node (lf 783720904639398026) (lf 94565113970732) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14832738445) (lf 954875279644983372) (lf 14832738445) (lf 14832738445)) (node (lf 2056381) (lf 1130534361105285182) (lf 2056381) (lf 2056381))) (node (node (lf 117108525670547) (lf 112159515033676) (lf 7010555475006696325162) (lf 117108525670547)) (node (lf 11879686289) (lf 98963160481844) (lf 11879686289) (lf 11879686289)) (node (lf 14430150857) (lf 1035947769519194202) (lf 14430150857) (lf 14430150857)) (node (lf 3522845) (lf 7305631303900850290696) (lf 3522845) (lf 3522845))) (node (node (lf 1279039888305586188) (lf 126450951569419) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8523341879) (lf 963875879145439286) (lf 8523341879) (lf 8523341879)) (node (lf 1859683) (lf 1130512367516958732) (lf 1859683) (lf 1859683)) (node (lf 3359063) (lf 999880490532110348) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000343173) (lf 1116978478555529244) (lf 792714905257377812) (lf 10000343173)) (node (lf 99517413499043) (lf 9150539909450900865052) (lf 99517413499043) (lf 99517413499043)) (node (lf 7896134315035445444742) (lf 8265123235300205346880) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 974899) (lf 134702523793446) (lf 974899) (lf 974899))) (node (node (lf 1695879) (lf 125353654517814) (lf 7305658338692754096160) (lf 1695879)) (node (lf 103915728511147) (lf 9150485875051465343020) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695949) (lf 1035940071595622476) (lf 1695949) (lf 1695949)) (node (lf 17248821441) (lf 1130534361910591562) (lf 17248821441) (lf 17248821441))) (node (node (lf 10256777044239291965458) (lf 116557561544788) (lf 999903582692556848) (lf 10256777044239291965458)) (node (lf 1482805) (lf 8412616116499787612212) (lf 1482805) (lf 1482805)) (node (lf 2040009) (lf 125352782151780) (lf 2040009) (lf 2040009)) (node (lf 3178801) (lf 7453232278088559411208) (lf 3178801) (lf 3178801))) (node (node (lf 8117414157133615939732) (lf 7084324429206577840156) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691421857) (lf 963882476215304246) (lf 106115691421857) (lf 106115691421857)) (node (lf 6778560549) (lf 1130507970007253012) (lf 6778560549) (lf 6778560549)) (node (lf 3391845) (lf 7010483400919983849484) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1630343) (lf 981879286095626284) (lf 5903651740395191353366) (lf 1630343)) (node (lf 10846928735012479320070) (lf 1008892086894460956) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1646789) (lf 1116998269160849472) (lf 1646789) (lf 1646789)) (node (lf 1859795) (lf 138003608846378) (lf 1859795) (lf 1859795))) (node (node (lf 1187977) (lf 1008911878707740736) (lf 891800694129475616) (lf 1187977)) (node (lf 4228259887) (lf 954857686116761644) (lf 4228259887) (lf 4228259887)) (node (lf 6107586627) (lf 8486529211176512684116) (lf 6107586627) (lf 6107586627)) (node (lf 3211529) (lf 999876092217098248) (lf 3211529) (lf 3211529))) (node (node (lf 12416360585) (lf 1035947770123173978) (lf 122059348181066) (lf 12416360585)) (node (lf 11437512780695877238806) (lf 954862084163272756) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305051) (lf 1103475376321282056) (lf 15101305051) (lf 15101305051)) (node (lf 3440955) (lf 909828288926007304) (lf 3440955) (lf 3440955))) (node (node (lf 12819095707) (lf 8412526031313100505116) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 117656200593462) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 1130514567211335702) (lf 131407143526599) (lf 131407143526599)) (node (lf 3252619) (lf 765688909446594572) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726475) (lf 122055186776076) (lf 77978150488493595035746308)) (node (lf 106113677893777) (lf 8043645193033766928412) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907571876035) (lf 7527172407557188288576) (lf 125907571876035) (lf 125907571876035)) (node (lf 7449960523) (lf 137999044902938) (lf 7449960523) (lf 7449960523))) (node (node (lf 80999653353768227677749252) (lf 954862082686615563) (lf 1071939182069088278) (lf 80999653353768227677749252)) (node (lf 96768164659336) (lf 810742498040643628) (lf 96768164659336) (lf 96768164659336)) (node (lf 981897982089117834) (lf 1008916274808094792) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712130775) (lf 16846143672) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 1026930675263766600) (lf 999903582021468198) (lf 1220629)) (node (lf 11215908654132681342992) (lf 1035922479409578028) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1761367) (lf 9150621006130030886998) (lf 1761367) (lf 1761367)) (node (lf 3211543) (lf 675614717875765256) (lf 3211543) (lf 3211543))) (node (node (lf 8043492070650799079562) (lf 123154363039840) (lf 909835983359918150) (lf 8043492070650799079562)) (node (lf 12953559197) (lf 8486529193584326639668) (lf 12953559197) (lf 12953559197)) (node (lf 2883681) (lf 1130485979237498892) (lf 2883681) (lf 2883681)) (node (lf 3162443) (lf 5534689831825006821388) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7158066364012550996100) (lf 963856087935844363) (lf 7305631310497920057364) (lf 7158066364012550996100)) (node (lf 12013854883) (lf 7822338307344378200092) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 8265096213702441074752) (lf 1630279) (lf 1630279)) (node (lf 61030076833839) (lf 1130494776941264932) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 647215) (lf 105562176487478) (lf 891813891624452122) (lf 647215)) (node (lf 95668988559498) (lf 7822284272944942678060) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449731147) (lf 963882477557563468) (lf 7449731147) (lf 7449731147)) (node (lf 2007261) (lf 138003609059396) (lf 2007261) (lf 2007261))) (node (node (lf 12147925125) (lf 112159515197516) (lf 101166479114282) (lf 12147925125)) (node (lf 12953460881) (lf 7527136372163099492404) (lf 12953460881) (lf 12953460881)) (node (lf 1843415) (lf 8486529217773582450784) (lf 1843415) (lf 1843415)) (node (lf 3277089) (lf 8781370829800298774536) (lf 3277089) (lf 3277089))) (node (node (lf 103914386186389) (lf 1117019160754192486) (lf 103914386186389) (lf 103914386186389)) (node (lf 105565935485086) (lf 1035933474257109046) (lf 105565935485086) (lf 105565935485086)) (node (lf 15369789635) (lf 134699570495500) (lf 15369789635) (lf 15369789635)) (node (lf 3359067) (lf 7305586270103599759372) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221601413) (lf 810742494416699403) (lf 101165002719252) (lf 13221601413)) (node (lf 11611185285) (lf 8412679153700431380508) (lf 11611185285) (lf 11611185285)) (node (lf 8486466157489704943750) (lf 8486511185782886891584) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2023669) (lf 1130512369261789222) (lf 2023669) (lf 2023669))) (node (node (lf 7600842271574581133446) (lf 136348502523958) (lf 7305703374689027883040) (lf 7600842271574581133446)) (node (lf 103915460059277) (lf 8043699245025388494892) (lf 103915460059277) (lf 103915460059277)) (node (lf 1843405) (lf 112158642618444) (lf 1843405) (lf 1843405)) (node (lf 3227907) (lf 138004682096744) (lf 3227907) (lf 3227907))) (node (node (lf 14429642899) (lf 116556688949259) (lf 882809992917844030) (lf 14429642899)) (node (lf 169328347742228) (lf 900818889976905780) (lf 169328347742228) (lf 169328347742228)) (node (lf 190221619183642) (lf 1117019159881777254) (lf 190221619183642) (lf 190221619183642)) (node (lf 3309873) (lf 7010528434717234380808) (lf 3309873) (lf 3309873))) (node (node (lf 1302559) (lf 7895981168451274506268) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 112158642372662) (lf 106115691323553) (lf 106115691323553)) (node (lf 134155788370084) (lf 1130488178931875862) (lf 134155788370084) (lf 134155788370084)) (node (lf 3342697) (lf 720652913172807692) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9740205138888510980100) (lf 1026915282369413164) (lf 7305631311597431685142) (lf 9740205138888510980100)) (node (lf 88859811120685952352403462) (lf 1026906485403975708) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 918844283602698312) (lf 1663051) (lf 1663051)) (node (lf 2040053) (lf 1103486374122078256) (lf 2040053) (lf 2040053))) (node (node (lf 1204243) (lf 1035933474257109003) (lf 7010528450110397169700) (lf 1204243)) (node (lf 7449468971) (lf 8412679162496524402732) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 1035944469642133588) (lf 14295916691) (lf 14295916691)) (node (lf 3326217) (lf 5903624711100845686792) (lf 3326217) (lf 3326217))) (node (node (lf 1319049) (lf 119853881704459) (lf 130854232637544) (lf 1319049)) (node (lf 1515701) (lf 8265105214304626065460) (lf 1515701) (lf 1515701)) (node (lf 15101305045) (lf 134702523547656) (lf 15101305045) (lf 15101305045)) (node (lf 3244351) (lf 7231979435594699227144) (lf 3244351) (lf 3244351))) (node (node (lf 14966841503) (lf 810733703289798684) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 119853881704502) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941351) (lf 137998776467478) (lf 135805726941351) (lf 135805726941351)) (node (lf 3449251) (lf 891813890684928012) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 810733698323546123) (lf 675621314945531924) (lf 1335429)) (node (lf 8265006124671624773776) (lf 864776897476165660) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125907840344261) (lf 8412616123096857378880) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181262891) (lf 1130496975696117792) (lf 7181262891) (lf 7181262891))) (node (node (lf 112710479126669) (lf 981883684142137396) (lf 7010483408616565243930) (lf 112710479126669)) (node (lf 1400875) (lf 900814488306368556) (lf 1400875) (lf 1400875)) (node (lf 5167947789) (lf 1026930674659786824) (lf 5167947789) (lf 5167947789)) (node (lf 206716307161192) (lf 1130511271360757822) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 46732801187861) (lf 109960491778120) (lf 882796793409601574) (lf 46732801187861)) (node (lf 11879702701) (lf 1116987274044571692) (lf 11879702701) (lf 11879702701)) (node (lf 12618104419007622332438) (lf 8412724223781565628506) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162395) (lf 7305604282303086018568) (lf 3162395) (lf 3162395))) (node (node (lf 1286173) (lf 125353386131556) (lf 1286173) (lf 1286173)) (node (lf 864795044384964764) (lf 9150620987438333214772) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101321437) (lf 1130494775330652172) (lf 15101321437) (lf 15101321437)) (node (lf 3342667) (lf 6124985642184786214924) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483101701) (lf 1026906486007955484) (lf 6493992585651732906004) (lf 2483101701)) (node (lf 1351717) (lf 8486421093999130017820) (lf 1351717) (lf 1351717)) (node (lf 56630151028807) (lf 9150539929242110165056) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911055) (lf 1130507971080994852) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302673) (lf 109960491499574) (lf 7305793443383040573466) (lf 1302673)) (node (lf 3288703019) (lf 864785693569187884) (lf 3288703019) (lf 3288703019)) (node (lf 1827023) (lf 981896877409255500) (lf 1827023) (lf 1827023)) (node (lf 210015244697710) (lf 134705074192454) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 117108525670533) (lf 981901276328181844) (lf 855777394668585002) (lf 117108525670533)) (node (lf 3557187619) (lf 8265006135112823734324) (lf 3557187619) (lf 3557187619)) (node (lf 16711950549) (lf 9150621011627589025888) (lf 16711950549) (lf 16711950549)) (node (lf 3211559) (lf 7453223270889304653832) (lf 3211559) (lf 3211559))) (node (node (lf 103914654638229) (lf 136347495776267) (lf 103914654638229) (lf 103914654638229)) (node (lf 105565935485086) (lf 954873077803057206) (lf 105565935485086) (lf 105565935485086)) (node (lf 1035953273856082082) (lf 1130488178797658132) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3539291) (lf 828747003226963980) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1105927) (lf 864785695783780396) (lf 882786897804951572) (lf 1105927)) (node (lf 15369281669) (lf 8265123215508996046876) (lf 15369281669) (lf 15369281669)) (node (lf 57729259986953) (lf 1026926275271098432) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007219) (lf 137999850209318) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 900825487650652224) (lf 122058140024864) (lf 3288473613)) (node (lf 846773498580123812) (lf 918828889097732140) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1843345) (lf 8265123246295321624660) (lf 1843345) (lf 1843345)) (node (lf 3293443) (lf 5903588682303826657288) (lf 3293443) (lf 3293443))) (node (node (lf 12416376981) (lf 1008923970718318603) (lf 104465953521726) (lf 12416376981)) (node (lf 9002857885867424759956) (lf 8412634130898297126964) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610245066907) (lf 1130484879457419272) (lf 122610245066907) (lf 122610245066907)) (node (lf 3506485) (lf 828759097586614280) (lf 3506485) (lf 3506485))) (node (node (lf 2080595991) (lf 9150359765465805717532) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595545776) (lf 1035944469373550646) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029942616163) (lf 1130496975025029142) (lf 61029942616163) (lf 61029942616163)) (node (lf 3309935) (lf 7453232280287582666764) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1646729) (lf 94567060553772) (lf 999890386807996438) (lf 1646729)) (node (lf 11879637157) (lf 85770363551772) (lf 11879637157) (lf 11879637157)) (node (lf 58829979639883) (lf 954873079279550536) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023543) (lf 1130514568956166192) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 105562445267008) (lf 828755801064947750) (lf 1812127763)) (node (lf 11879702699) (lf 8412697176895033917484) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 116556689129556) (lf 14698569923) (lf 14698569923)) (node (lf 3260685) (lf 7453151213295266594824) (lf 3260685) (lf 3260685))) (node (node (lf 1269787) (lf 119855223881739) (lf 891817186803892286) (lf 1269787)) (node (lf 16711688377) (lf 963869284760207412) (lf 16711688377) (lf 16711688377)) (node (lf 14832803997) (lf 1103489669972656136) (lf 14832803997) (lf 14832803997)) (node (lf 3440961) (lf 855758702970912776) (lf 3440961) (lf 3440961))) (node (node (lf 53328528777233) (lf 954848888547098652) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624729795) (lf 123152416636982) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846502) (lf 1130494776270176282) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3187075) (lf 7305766414088694906892) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 548869) (lf 3408255) (lf 882782499758440460) (lf 548869)) (node (lf 87046201075363972919820304) (lf 85769020948508) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 42336097181763) (lf 125352782102582) (lf 42336097181763) (lf 42336097181763)) (node (lf 66527500755045) (lf 1130507970409906202) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 614411) (lf 94567329153068) (lf 101165136936982) (lf 614411)) (node (lf 12416508041) (lf 7527082324569524437036) (lf 12416508041) (lf 12416508041)) (node (lf 99740291233317385788735498) (lf 963880278534307912) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523800679) (lf 134702926594110) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 105561572507659) (lf 882806693175001126) (lf 10403094675)) (node (lf 12819226795) (lf 8412724198492798189612) (lf 12819226795) (lf 12819226795)) (node (lf 186922681647124) (lf 8412724221582542372950) (lf 186922681647124) (lf 186922681647124)) (node (lf 3260687) (lf 6124994647185017716744) (lf 3260687) (lf 3260687))) (node (node (lf 6107127827) (lf 1035951066443415563) (lf 1071978769856446526) (lf 6107127827)) (node (lf 3422904347) (lf 9150566944242804670516) (lf 3422904347) (lf 3422904347)) (node (lf 1008928926708973774) (lf 134705073684488) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3162439) (lf 882780300735184904) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597575) (lf 864776899690758172) (lf 7231817312605183361044) (lf 1597575)) (node (lf 3422871587) (lf 7896107269240841109532) (lf 3422871587) (lf 3422871587)) (node (lf 125907840311429) (lf 8043699256020504772672) (lf 125907840311429) (lf 125907840311429)) (node (lf 876589) (lf 1130507970812559392) (lf 876589) (lf 876589))) (node (node (lf 7527046280383705464964) (lf 1035926879670681652) (lf 828753601236353050) (lf 7527046280383705464964)) (node (lf 7181033515) (lf 1008900880973873196) (lf 7181033515) (lf 7181033515)) (node (lf 112713566560397) (lf 8412670172889455689804) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056411) (lf 138003609010238) (lf 2056411) (lf 2056411))) (node (node (lf 12147925139) (lf 981896878281670732) (lf 909818391173873702) (lf 12147925139)) (node (lf 1450157) (lf 981883680853508148) (lf 1450157) (lf 1450157)) (node (lf 122609976533143) (lf 1026940570264436826) (lf 122609976533143) (lf 122609976533143)) (node (lf 3391773) (lf 828750301493461000) (lf 3391773) (lf 3391773))) (node (node (lf 1279039888305635348) (lf 125352782102539) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 35738356211759) (lf 900825483422728246) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843421) (lf 138001058463756) (lf 1843421) (lf 1843421)) (node (lf 3473749) (lf 7231790286609372577804) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2483200005) (lf 1035913685531148316) (lf 828755799856988180) (lf 2483200005)) (node (lf 11611185315) (lf 8265096193911231774748) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821735768159698950) (lf 963875880487796800) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2105521) (lf 1130534359360454692) (lf 2105521) (lf 2105521))) (node (node (lf 1695883) (lf 123154362794038) (lf 7305649331493499338784) (lf 1695883)) (node (lf 3288702989) (lf 8412616112101741101100) (lf 3288702989) (lf 3288702989)) (node (lf 14966972615) (lf 1026932872340865100) (lf 14966972615) (lf 14966972615)) (node (lf 17249018049) (lf 138003609108554) (lf 17249018049) (lf 17249018049))) (node (node (lf 47832446984211) (lf 1035944471588290644) (lf 909820590197129258) (lf 47832446984211)) (node (lf 12148170915) (lf 864790092957876276) (lf 12148170915) (lf 12148170915)) (node (lf 16711950537) (lf 9150621013826612281444) (lf 16711950537) (lf 16711950537)) (node (lf 3162411) (lf 7010510420318724866056) (lf 3162411) (lf 3162411))) (node (node (lf 121506572181645) (lf 136348771008632) (lf 121506572181645) (lf 121506572181645)) (node (lf 175926223028256) (lf 1117002666804314166) (lf 175926223028256) (lf 175926223028256)) (node (lf 7047258181) (lf 134702523645972) (lf 7047258181) (lf 7047258181)) (node (lf 3490145) (lf 999883789067042828) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1122439) (lf 954857684640038923) (lf 909808495569223700) (lf 1122439)) (node (lf 8412526040113556504708) (lf 8412724189696705167388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646791) (lf 1035933475868033088) (lf 1646791) (lf 1646791)) (node (lf 2056419) (lf 1130511270018580522) (lf 2056419) (lf 2056419))) (node (node (lf 10805715085) (lf 954868679756480523) (lf 7305793446681575456800) (lf 10805715085)) (node (lf 1433647) (lf 8265096202707324796972) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 1008922871877861460) (lf 6107619411) (lf 6107619411)) (node (lf 3547567) (lf 7231754255613330292744) (lf 3547567) (lf 3547567))) (node (node (lf 1515671) (lf 117656804900950) (lf 122059079745606) (lf 1515671)) (node (lf 34638307581975) (lf 8043735278220454035508) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029609626) (lf 1130491476527284232) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522871) (lf 855785093397463048) (lf 3522871) (lf 3522871))) (node (node (lf 12819112095) (lf 7822230220953321111580) (lf 12819112095) (lf 12819112095)) (node (lf 1597507) (lf 1026938369496236086) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 1103489670912180246) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424627) (lf 7305676342096147333132) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286739) (lf 112159246352395) (lf 8781541968785162420236) (lf 286739)) (node (lf 10805813393) (lf 7527136358968959959068) (lf 10805813393) (lf 10805813393)) (node (lf 55531042086981) (lf 136347495776310) (lf 55531042086981) (lf 55531042086981)) (node (lf 1621353597059760200) (lf 1130514567479771162) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1663115) (lf 900818890580885556) (lf 999907978994302998) (lf 1663115)) (node (lf 12416589961) (lf 8264952087519248678956) (lf 12416589961) (lf 12416589961)) (node (lf 927853687049044106) (lf 9150566955237920948296) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7986798647) (lf 138001998348358) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 963880280480464968) (lf 101166210678822) (lf 12013756563)) (node (lf 16040583343) (lf 1026915280154820652) (lf 16040583343) (lf 16040583343)) (node (lf 14295802005) (lf 9150611998930776129622) (lf 14295802005) (lf 14295802005)) (node (lf 3195157) (lf 7305586267904576503816) (lf 3195157) (lf 3195157))) (node (node (lf 120407060603027) (lf 1117015861950873696) (lf 909834883848290372) (lf 120407060603027)) (node (lf 172626681348122) (lf 1008905279691817012) (lf 172626681348122) (lf 172626681348122)) (node (lf 1008928926440472734) (lf 1130534357481406472) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3293511) (lf 8781541966586139164680) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335443) (lf 954848888546885643) (lf 828750302298767380) (lf 1335443)) (node (lf 12013838499) (lf 900805694495195164) (lf 12013838499) (lf 12013838499)) (node (lf 8412634141899923931268) (lf 918839884214009920) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1957999) (lf 134705073881120) (lf 1957999) (lf 1957999))) (node (node (lf 647185) (lf 1116991672963498036) (lf 7305676349792728727578) (lf 647185)) (node (lf 783720904639398026) (lf 94566456148012) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 990904631520952460) (lf 8265105227498765598796) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2105589) (lf 1103490773510832196) (lf 2105589) (lf 2105589))) (node (node (lf 117110136283283) (lf 1117004865827602443) (lf 855785095679164458) (lf 117110136283283)) (node (lf 12953460881) (lf 1116991671687888948) (lf 12953460881) (lf 12953460881)) (node (lf 16711868629) (lf 1117012562409242714) (lf 16711868629) (lf 16711868629)) (node (lf 3178785) (lf 7453205256490795139080) (lf 3178785) (lf 3178785))) (node (node (lf 88521223397517) (lf 126453166194790) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823216672815) (lf 981890277923356726) (lf 69823216672815) (lf 69823216672815)) (node (lf 6913040483) (lf 1130514566540247052) (lf 6913040483) (lf 6913040483)) (node (lf 3408215) (lf 666609717644263436) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221568645) (lf 1116978477548142603) (lf 855785094202769428) (lf 13221568645)) (node (lf 125905692565667) (lf 954848891365916700) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486430125394151096454) (lf 8412697187890150195264) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811091) (lf 138001058676774) (lf 811091) (lf 811091))) (node (node (lf 1433759) (lf 126452897726518) (lf 747685506053357600) (lf 1433759)) (node (lf 97318390292621) (lf 900814491930394668) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695945) (lf 9150621000632472748108) (lf 1695945) (lf 1695945)) (node (lf 3162371) (lf 16443490408) (lf 3162371) (lf 3162371))) (node (node (lf 10256777044239291965446) (lf 1117009264881107028) (lf 7305793455477668479024) (lf 10256777044239291965446)) (node (lf 169328347856932) (lf 8486403092794760036404) (lf 169328347856932) (lf 169328347856932)) (node (lf 1117015867253227720) (lf 1117018060370149476) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3211569) (lf 747672311913824264) (lf 3211569) (lf 3211569))) (node (node (lf 8117414157133615939724) (lf 7379472334386467536924) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691389105) (lf 1026932871938015286) (lf 106115691389105) (lf 106115691389105)) (node (lf 13134550210374361710628) (lf 1130514567077117972) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3424615) (lf 7231844329804901122060) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1122313) (lf 1008900883591462956) (lf 7010456384819777716246) (lf 1122313)) (node (lf 10847144907794593103878) (lf 8486529180390187106332) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490495625) (lf 8265060189303468556360) (lf 13490495625) (lf 13490495625)) (node (lf 1859763) (lf 138000118644778) (lf 1859763) (lf 1859763))) (node (node (lf 11879587985) (lf 1026926274868150283) (lf 828753601907441700) (lf 11879587985)) (node (lf 7449485359) (lf 9150539918246993887276) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 1026937270387376212) (lf 14430150867) (lf 14430150867)) (node (lf 3227913) (lf 630578721601978376) (lf 3227913) (lf 3227913))) (node (node (lf 1220745) (lf 1035947767908483083) (lf 111063023288394) (lf 1220745)) (node (lf 12953526453) (lf 9150539922645040398388) (lf 12953526453) (lf 12953526453)) (node (lf 14832853205) (lf 1130496974085505032) (lf 14832853205) (lf 14832853205)) (node (lf 3473723) (lf 122058139828232) (lf 3473723) (lf 3473723))) (node (node (lf 14966579355) (lf 8486313007608072929308) (lf 14966579355) (lf 14966579355)) (node (lf 5570617411) (lf 1008926169741606966) (lf 5570617411) (lf 5570617411)) (node (lf 131407143526567) (lf 134705073799190) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375481) (lf 7010555458514021908492) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1106053) (lf 136348502523915) (lf 1071978766501003276) (lf 1106053)) (node (lf 123708011454621) (lf 8265006121918684200988) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111747289283) (lf 7822320312737077985344) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449960491) (lf 1130534358689366042) (lf 7449960491) (lf 7449960491))) (node (node (lf 81000833945388945089052676) (lf 963869285364187188) (lf 6125039693076896153626) (lf 81000833945388945089052676)) (node (lf 101166211170440) (lf 9150395803058917769260) (lf 101166211170440) (lf 101166211170440)) (node (lf 1679437) (lf 1008916276150272072) (lf 1679437) (lf 1679437)) (node (lf 16577781975) (lf 16443179112) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004465171) (lf 1035937874518523976) (lf 855775195645329446) (lf 29139004465171)) (node (lf 1369121227842879504) (lf 9150620983040286703660) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 47834326425623) (lf 1035945570495938646) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227927) (lf 5903651732698609958920) (lf 3227927) (lf 3227927))) (node (node (lf 981871590655615114) (lf 123153758814219) (lf 8781560015069509140550) (lf 981871590655615114)) (node (lf 12685058221) (lf 1026919678201331764) (lf 12685058221) (lf 12685058221)) (node (lf 23623114784) (lf 1130488178260787212) (lf 23623114784) (lf 23623114784)) (node (lf 3195211) (lf 5682263784414951669772) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1089541) (lf 981870486713761803) (lf 7453205263087864905748) (lf 1089541)) (node (lf 15235080355) (lf 7896125283639350624284) (lf 15235080355) (lf 15235080355)) (node (lf 47833655337027) (lf 8412670166292385923136) (lf 47833655337027) (lf 47833655337027)) (node (lf 69826438324303) (lf 1130496975964553252) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 81605370723245044590002182) (lf 105557411676171) (lf 122058139975706) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 7896071249239915102252) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 963882478899740748) (lf 7449731143) (lf 7449731143)) (node (lf 2007229) (lf 134703328591940) (lf 2007229) (lf 2007229))) (node (node (lf 14295408773) (lf 963886877550231636) (lf 7305766430581369323562) (lf 14295408773)) (node (lf 1466419) (lf 7822284277342989189172) (lf 1466419) (lf 1466419)) (node (lf 16711868617) (lf 1026943867457142880) (lf 16711868617) (lf 16711868617)) (node (lf 3178789) (lf 828752500516749320) (lf 3178789) (lf 3178789))) (node (node (lf 103914386186381) (lf 126452897923174) (lf 103914386186381) (lf 103914386186381)) (node (lf 12886466734) (lf 105560230330422) (lf 12886466734) (lf 12886466734)) (node (lf 15369789603) (lf 137998105378828) (lf 15369789603) (lf 15369789603)) (node (lf 3391835) (lf 675616916899020812) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074183301) (lf 810742500255236140) (lf 7305766418486741418004) (lf 11074183301)) (node (lf 15369347237) (lf 963856089278496796) (lf 15369347237) (lf 15369347237)) (node (lf 1646665) (lf 1008911876761583680) (lf 1646665) (lf 1646665)) (node (lf 2056437) (lf 1130514568285077542) (lf 2056437) (lf 2056437))) (node (node (lf 1187857) (lf 136348770959414) (lf 792721502327144480) (lf 1187857)) (node (lf 97318390243469) (lf 8265060173910305767468) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679505) (lf 8412679184486756958292) (lf 1679505) (lf 1679505)) (node (lf 3252619) (lf 5460866824533992112136) (lf 3252619) (lf 3252619))) (node (node (lf 14429708439) (lf 116557561708628) (lf 891817192172601406) (lf 14429708439)) (node (lf 103915996995733) (lf 7822338320538517733428) (lf 103915996995733) (lf 103915996995733)) (node (lf 190221619118106) (lf 136347898544234) (lf 190221619118106) (lf 190221619118106)) (node (lf 3375413) (lf 7305676339897124077576) (lf 3375413) (lf 3375413))) (node (node (lf 2214846491) (lf 8412490002516081475612) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744801) (lf 981901273039798326) (lf 141300197744801) (lf 141300197744801)) (node (lf 1099004218327990436) (lf 1130491477466808342) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457387) (lf 7010501415318493364236) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1188989884648439812) (lf 1035922481355735084) (lf 720658410730946582) (lf 1188989884648439812)) (node (lf 15503515811) (lf 9150620974244193681436) (lf 15503515811) (lf 15503515811)) (node (lf 50032947060803) (lf 8265096218100487585864) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007269) (lf 1130507971886301232) (lf 2007269) (lf 2007269))) (node (node (lf 1543675923) (lf 1035933476740448320) (lf 7010555471708161441828) (lf 1543675923)) (node (lf 4228243495) (lf 8486466138791496826924) (lf 4228243495) (lf 4228243495)) (node (lf 14698602707) (lf 9150621005030519259220) (lf 14698602707) (lf 14698602707)) (node (lf 3178765) (lf 6124985639985762959368) (lf 3178765) (lf 3178765))) (node (node (lf 1515681) (lf 119856096428122) (lf 7305793463174249873470) (lf 1515681)) (node (lf 16711622837) (lf 8412679166894570913844) (lf 16711622837) (lf 16711622837)) (node (lf 15101305037) (lf 138001058430984) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 7305766411889671651336) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627843104918) (lf 864776894657511452) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624713411) (lf 119855223881782) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 1130534358420930582) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473785) (lf 909828289194442764) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1597573) (lf 810733704162213916) (lf 6125012668180596998164) (lf 1597573)) (node (lf 1335331) (lf 9150449837458353291292) (lf 1335331) (lf 1335331)) (node (lf 125908377215173) (lf 900825485704495168) (lf 125908377215173) (lf 125908377215173)) (node (lf 61030076604459) (lf 1130500274231050272) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293049477) (lf 1008905281637974068) (lf 7231844337501482516506) (lf 95118293049477)) (node (lf 3154485291) (lf 918828887084285996) (lf 3154485291) (lf 3154485291)) (node (lf 1495237412451287052) (lf 1035937872572366920) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 206716307161192) (lf 1103490773108179006) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10182836931262867980292) (lf 1117002667811340360) (lf 7453376409769309945894) (lf 10182836931262867980292)) (node (lf 12953460911) (lf 864790088797044788) (lf 12953460911) (lf 12953460911)) (node (lf 14967038151) (lf 1008926170412744794) (lf 14967038151) (lf 14967038151)) (node (lf 3195163) (lf 7453178234893030866952) (lf 3195163) (lf 3195163))) (node (node (lf 18143888236565) (lf 125353654567012) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 1035926878798266420) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 1130496974353940492) (lf 1843423) (lf 1843423)) (node (lf 3391821) (lf 6272559594774731063308) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630585349) (lf 1026906483658555403) (lf 828753600833699860) (lf 4630585349)) (node (lf 55528894275619) (lf 918820093004709916) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687899719) (lf 954868682575216704) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911023) (lf 1103490771363348516) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433745) (lf 112159514787894) (lf 7453376403172240179226) (lf 1433745)) (node (lf 24741897609229) (lf 864785694911365164) (lf 24741897609229) (lf 24741897609229)) (node (lf 1958095) (lf 8412724216084984234060) (lf 1958095) (lf 1958095)) (node (lf 1720444884563640382) (lf 138003609075782) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 117110136348821) (lf 1008922873824018516) (lf 7305793452179133595690) (lf 117110136348821)) (node (lf 450611) (lf 8412580087702768582708) (lf 450611) (lf 450611)) (node (lf 1843413) (lf 1117015860944126048) (lf 1843413) (lf 1843413)) (node (lf 3227943) (lf 738665112659066888) (lf 3227943) (lf 3227943))) (node (node (lf 121506840682645) (lf 136348770959466) (lf 121506840682645) (lf 121506840682645)) (node (lf 12819218590) (lf 963880277192015926) (lf 12819218590) (lf 12819218590)) (node (lf 1876069) (lf 1130491477332590612) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 7010456379322219577356) (lf 3318163) (lf 3318163)))) (node (node (node (lf 73735) (lf 900814492534374444) (lf 7453376399873705295892) (lf 73735)) (node (lf 99517413499013) (lf 8412697168098940895260) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259970569) (lf 9150611986836148224064) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056439) (lf 1130534359494672422) (lf 2056439) (lf 2056439))) (node (node (lf 2214731785) (lf 900825487919087680) (lf 101165808025632) (lf 2214731785)) (node (lf 792728653582860428) (lf 9150503889449974857772) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1008919579920498832) (lf 8412697198885266473044) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3318163) (lf 6124949611188743929864) (lf 3318163) (lf 3318163))) (node (node (lf 1237141) (lf 1035945571099918422) (lf 891820490707484740) (lf 1237141)) (node (lf 9002839869819446395028) (lf 918833287144243252) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610245001371) (lf 1103464381204840456) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522869) (lf 7231916385199915925512) (lf 3522869) (lf 3522869))) (node (node (lf 4228112411) (lf 810733698457960476) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595545760) (lf 116555346772022) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 61029942616135) (lf 1130500273559961622) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342703) (lf 999890386136907788) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1138699) (lf 94567328989228) (lf 747680008495218710) (lf 1138699)) (node (lf 12416508069) (lf 1116978477951549468) (lf 12416508069) (lf 12416508069)) (node (lf 58829979607107) (lf 9150539933640156676168) (lf 58829979607107) (lf 58829979607107)) (node (lf 8523817079) (lf 134705074012208) (lf 8523817079) (lf 8523817079))) (node (node (lf 3422740499) (lf 1116998269764829248) (lf 7305676356389798494246) (lf 3422740499)) (node (lf 11879702695) (lf 8486484153190006341676) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 1117009264277127252) (lf 14698569875) (lf 14698569875)) (node (lf 3293453) (lf 999880490263674888) (lf 3293453) (lf 3293453))) (node (node (lf 1946378259) (lf 119856096591962) (lf 8781541996272953114686) (lf 1946378259)) (node (lf 16711688377) (lf 8265123228703135580212) (lf 16711688377) (lf 16711688377)) (node (lf 14832738461) (lf 1103490769484300296) (lf 14832738461) (lf 14832738461)) (node (lf 3506497) (lf 8781505937789120135176) (lf 3506497) (lf 3506497))) (node (node (lf 53330676293661) (lf 981870486713974812) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161600707) (lf 1117015860944044086) (lf 14161600707) (lf 14161600707)) (node (lf 1071983720075411622) (lf 1130496975293464602) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3219847) (lf 7453340366678639755276) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p33684 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47847064e5d9caa177c72e46e98dd2200c36052d780a6028a96ac7ff0e914a4e949873ea5a7018c95a52d1a3c23b1a956c4c725594b3e0eb81a1259b02dc04b92cb8e021ff437b52c98112012c051525b8972496a963c4b5096e3aea370c791016e1b8438546df8e761d0c36886df0dd61e3c94252c58e0a02da961c0b70e021c1436886d70dd61e2c942d28500e94b0605b84430e0a4afe3f6878aa57b1d0c3df878ea5774a2c18b52b980c6019472a52b7843e0ad295ac22504dd496e04486a724b54a3e9478740a56707d474052ad8d4e4ab2958c02f05694abe92c8e1ea55b149c2c852a9a552387a955ce7d23c239ea954c6a723923a02929c08b24a54a9e2d0858ca54b02dc38086d10e9a0c5a951c4b5096e4a8676391e11d7d4a7e038800302914a763ff874ea537023c94cc4b901a94a4694880b6a52f1fb438b52958e2e4a4e3f68704a5231c1c947d1d902914a2e36f8754a50b001c2215267810602146ff52579c760ae4731524f8ffa1c4a926c061007a037c904c071016e3a6e92686ea8e47187c76346db8fb61c8a194c6a90c91081e3568207250a022436d832906163a6c16e823305690ca636d82070d5a0ca40ea92571c660f5416e8e85860e0efa194c3291d0a3a6e93383b686531b6c72f92850112081c15b86ad06260b7418382b5005e49dc70b808306524a2c0718e3324123a6a194c307250a022415a8025065212c492780d4a5170bac0318eb924a11b6e92786da9d730f041db46db8db60c2c1df46dba50a081c16b8e852516363c07082d31ce2397c11280630db6067493d8e1700a60ca404480a505d2021415b83b707820c543a686d1095612943678eb91d9a00fc1f5817f00294a360ee8148a4b306bc93d46db8db649626e9c0710076374a36dd285040e0b4c73882d71d0a0ba436d83b6a5170a3474d52898ffa1cea943c7ff0e3d4a16103928506024a1c92783baa50f081c93392858d5a0b84172808d060e4a02194c2070d5a02e405e80bf07760ca407582e125070b94940c22d056949fe3fe878687ab079c18083d50775081e1038e9aa4fb080c05b924d0e5d49ee35392758116065a103d2752412081c7429279879e0eda92ec6d10dd601c2904c1e707a20eea103d25d1ce2081c15c8e47057636e4029808924ea38cc93c819d2412028a93cd24f05d20eec36dc3c10db549de0f691b0a4eb081c92e8e71017e031417383011d0a0ae415d8e471b72014c051819d076e0f041e88e330db7038c92b82030e6a1b6c3a9831aa4e709b4938c7190fb61d02937c14900e249b638987fd0dd549ae3ff870ea4d30cc41f25267879e3a6a92ec08d24b9499625e80d4a4b712942484207876e3b4c927925b0d4e0f0493280bf018a034c17383011d0a081c8e48e32a4cb493c1df52638e36089413692618dbe1d0a92fc743016e1b7c38452538d4e494a92ec3070561496e92b92599c663a6c1e883b6a4af075435381d703b2385c6fb808b24a54956112826ca4a704340cd5251862a02dc3a6924d8ffa1c02103c6a701c60c543a986db0e6a3b4c2c68593040e067492681971c2d493e0fa8ed2a49b06740cf81a11ba636e4925c0510145492606480cb077d482605e80bf077d46c635387678116066a1dcc67f23610ede1dc80cf076d1b9e3738766846f48243b44235846a08dc339409d872a15fc04e52478a0e49163d486a10dcb1b943fc5243a45e4852920c67f246e48be9178802a47f0e2c3288554a47b1a04305869ca477060c0d352398f520cec372875d06a148de33f86c0a3fb47f43b4523586a248ce3f8875990021d62918c7f10d4148be37487ef0d4148b62718506a4571a3421f8518a45304541a852278cea1b14352522590061ba43ab8350a44719441a852218cfe1a8290fc1ff0b2d48763748778a4371dfc90cc6e50f8e165a90bc4e50aa9485634586c0a4270f1c1b587790ec320143b052118b2a1e8c40087c2a41f07fc1e3520d841e04cc0e6475b89ce1552371c75b078e1b8c3be520b900648264028756a40f0ce41a852058ae21aea3f3c7e70ca51e963fa87a48f6b1ed44028724a407043c33952018f4247fe40287b4a3fb20143f751fb8dc61d941b551f98a321e843d6c8050f5947de39491f58fea1d6a191c3350646035204ec215013a073a8ddc6670cb246ea8f9c3950d750ab618382aca3e30c1415751ef8d3a47b62ca91eb8fe61fd43e251e98cee174a8f3c68b07520da28f2c4e30a09478e00d803108590b4611682d10559168e1fe85a2a3c3023c26083fd0929477e33d836f07220d6a8eec3170e761ff43a651db8f1a47663ed87188463031c0668034845f08bc1188672a3af01b4260844ca3ab1a542c351d3899603528e8c1e90b11473e05d80c90439168e04784c1091916762d1859d0d75473633d825b0bb1470e04783f72385472e25d858b80da118c1fa844e8b0f162c0688586a39307a42d291c7897a16328e2c067097611a422751c3894212e424651c1897611a422651bf84ca094401a51bd8afe0e6c35d51bb872a46e62bf86baa36f0c2415851b584660ab23e6c8010f9946ce2fb919ea3631a7c8d7c6bf235b1fbc8d5c805100546a634186a0a34f04440ca51a58d0a1a828d1c4f309ea00d28d0c33f07420e228c3d18722f6179488a519f84660c1413d519d89ce154a8cdc43f08c1) (ReplayFast.packedGroup 6 0x4d04929921d1bca1be471381d900c239dc71d86ad0d561a9c0cd8197005e008c018810703a61d3c732874725d23ab497084b1096a4d1624a8ea2a5c30ba404292e0a5d312fc07580d48e8f39dc73282e9010a038c71d86a701a612547518747061a394c11292e88e8f39dc73282e9010a038c3a38eac8e9f494c6f281d901c60184353870d056a028406982e7061212447568ea3010e1d1e25a92a48df338ec90e8e770d4e078c0cd819724b200bc083819d1b52373404080dd0082025437c86f70ffe1ff43a78747268a0ad41738316a68b36a40408e771cca0ba415582250446394c71e827f1d114d0e15a8e64a43b38ec35686a70d5248748ef83e103c6066c92c802f05c20ad499dc3090c91369e35486ad07060d0c7038da723bd4cce58d83a5157938ee356808d01120b8443f4383835e38ec99a8383066206bc71d9335267538ee71d91df064a487658d83ad1559477e8ef83a1075a31aa8efcc11074a2eda71dc6670cae38ec14485d51c7a3aac8ef921d0b92300a90ec313067e1da41c551df86620c9c55e4769878a48743b44e3b9c760c9458d91df155938ee71d8bb718d6477e1d68e889c773a243bcc3a5074230421c1c1ed063d0d16919834e86874ccc1a141af835e4ccc1c1431f86620eea14fc6890d8106be8ef831f068a1da44028779035e39dc14f82891c7a0f1471d429f863e3a220d7d1df063e381c9298de5056e1c34732829f068a1da4402875705720aec6d4933d1b9a03dc0d7933786760d3a8efc31f068a1da44028757056e0cfc1c193330e1a399414f91df1ca63a2413f82831c7a0ae473b51dfa6660adc3868e65010a3a248ef82b9057e39dc6d4828f1af64cdc9a0c1ef1d4d4cde07492531bca022c353819b24b2008c0188e2703b2493425880d5092a0c0c996cea3096a3ab2386c08b0e19477e744808b056e38f41a7828d051235ec73b91df1b520aec732822d0565477e070933f24a6379499e8dcd01ee4c14996934087070c7c7038343a5de380a18fc2b70d5a1aa41cf8383063e0cfc1d683a1138631ac1a18dff05620bf46d3c37b07b90d0e4e1839f056e19ac9a491df17460d0c386c2b3056200bc06791b08687195c3338e37048217546a6431f87060e7c1a28769100a1d5c15b86ad0d520d0c60883a51b4e1c340458bb707ba0c7c1588e628e1b0adc6ff870d011a087c1594da78cae199c5db9337069e08f49a1434387060e7c1a18da6868b0d141cf8383071e0d0c19f8da786761c3460883a51b4e4cdc5db4da781161ab432b86a70cd61aa45db8b2d07be0d740f1810703351c3615b86a71bfe023415982b1003a00cc1168233017e034c17382fd061212546fd8dfd1c02385c70782c300c609b404384b51b2e1d0c05387bf092e1e6c24183eb095638221c1c29f0706369c60883a5268a380c386827f0512358c6fe8e0100be038492a86d18da21cea9a5c45f007e01d29a2cdfb1c0638ee32b86670baa2edc6018241266d369e1c183ad074231ac1bd8e0287070e0c1cf9345075a0e84635934906f61ab435483df03c649646d382bf1c754d2635686a9268e08f41be836f1aae2e8c1a7875f0f061fec8d2534587060e7c60883a5268a08f49a48bb7266e0df4607834f0cfe1c3a9a4c6ad0d524d229a2c6ad0d524d149a4cbb7268f0cc41ee53458cd64d148ef8bb6a68b304432b8667165a2edc1be8c0f0cfe4ce49a1c2410baa300a99cc34f0e1f1d7c3c187fb0d410d161c5838d068a0cfc19d829f035f1c3c0d793331ac6380c386c28f051a380415c8dfa835f0adc7038d7b267236a49298de501ca4b240d78e2703b24cf46e6806102921c4c38c87fd0fb61c343a0934124aa011c72982811c794ce615f82bb1c7a0a2c73b470fa672381c9a18e2703c649646d480d90e1d4d0e06f870ea4a707ac929470fa67e017c15b80710dd61bb43fe87ff0e761c3c92a8e53268236a415f82bb1c7a09f473b534181161a9c99e8dcd023e06740cb8199017a006c051533d81161a9c99e533f81161a9c01c803b1b52373499ec1070366066299cd33526664ce499dc3bb03ea384a99cce03266f0dbc5965333a66a07b499983baa66b0c3c1808328a6670cc40f68329061e0efa998c33f075a0e2a997c4ab014d200e4028803246d4cb638787ff0dd94cae6ff861f1c1d4ca635391c8a64f4bbc18986ad0d520ca418783b7077e079c1f253258cce197c991c6010c814c8625f80d4a63f0ba41758e48a63b01846b78e6f1cd2117403c531b81ca4b22986c10724ed492e05e80c324954be619d92f89b7b052407e80f71b79366e9868d9b1b3d4c669799317807201c298ac6a71cd6478473453138072025a988c7ed0e7d4c3e0a48ddca61b0b0c15d8e36a6171ccc984c7ed0ddd4c1e0cf8202a60b018c97153038d4e12d425b8e5723c23952980c061016e4a540a852ff8d4e14542c88e5aa5fb02dc97dc7010da31b443a6831aa5f30d3c11b838aa5ef20143b452f58bc2179476146d78ea21b5c37780708fb31cfc36b87d90c714bce353808f23c212442528daca5e3038c0708d66a5df0dec1db52ed869e4bae919869ea53b4a7437c52e985564b9e3a4929da53a0c5a972c6a723923a526cdc2b91b354b8e01d8070a46b48d434f52e181c64a9296fc1e7077d4b7672b85e51d754b6e3ff86f8a5b31a9c6fe8e0f0bca)) (q (ReplayFast.packedGroup 6 0x6843fe93131b521bac03992d7007a38f26e0c1d507561b5c06f93848daf0eac0a3827101be033c6fe8e5301fa4d0c9a78d9d033a067c6e0924b0dae4a3e1c28e488757051c13893031bfa394c727928f07551b5e15b805f26d60b4c7258e3505da00f436b83148ea74c243a843aba68636740a38dfd04e2037c0ea80cf0186080c39a83ab070a1f6c724875305624dac15b83151c954d0e0a38dfd010609c406f81d5019e030c0d082030e6a0e143ed8e490dfa0ac415b803901294c0e0fc814701be075406880cf0192017c35686ab0d520d9c7038e892686020c07e9303033a073c9cc820307c21ccc39a936b0fda1f6c73286d50dde1c5c38382f1029602dc28a939b00e6005422b843b07ce1134750539b807a0a2471e530386ce4e6a138c3c104e20edc981836727324e6e9a19313028e381c07e808303f205140fb80df03aa0344061805f0d4e4e7c03986eb0ffa1b3c389801502960f9c28a84950b0e3a8c2c9939aa73f02f40618037007200fc6d493a11d394e6e0a38e070106037c0ea805f00e61bac37787fd0fda1b3c3998015040a0fac9d18e9ca687033c061821f044a4d0a989c1f9028a051c0fb86a708ae4c4c74e845b1d42147c9cd5313828e381c07e808303f205140fb80df03aa034405e805f273e052c38987fd0dee1cbc9d182050b26137c24b84ab262636a29d1c0bd0186067c0d08dcd1b5201449d0c4ab01494e7e353939ea733051c1db83671c0e03f40fc814503ee037c0ea805f0d4e06749cc82050e661fb438b814b273f14549cdc59f0b0d4e6635686ab03f2051c0e783b706ce381c07e814503ee075406880bd00be1a9c2c985870a2a052c38987fd0dd64e6422b851f1d42116c74e84ab09bd4e6606f939780be01e298fc2050a2a164c2c35303878209c41db83a11ca54a3e0cf81711b8109c606f814703aa017c94782711bfa020c9ad87130e321ff43ed86eb0e0e4c0c05b931f1c6a4dc601e8070a63f037c05e80c300be01c401b80391b3a4b5c0518e4b05a64c7a98bc03927354c0e06880cf0d4e199c32f93031cbe396c32081f51ca64e043bc847d1cae4784300427181be051c0ea939d262e38041388dfb26c64e5c6ff427181be051c0ea80d1019e017c110926f253e0be43df8e170e8609c298bc1d5273a4dc406f805f26b61c4c3fe86eb27324c5c6d1539d81be0bac937539980be07549ad87190fb61d0438987fd0dd6037c06880cf273249bc03882f9000a00f4723827184e2176c320539b83420252723ce7126c6391a9ccc1d501be4e5e178926ea51f4a3c35686ab03f2051c0e7937180be07549cb935b0e261ff437587190fb61d0406f81d501a2033c02f926f00e20bac17882f9000a00f49b8827126d6176c3208e70a72f037c0a381d5019e49bc17582f11c024dac6ff528f8d5a1aac0fc8147039e067406f81d500be37f404180fd26b61c6438b87db0fda1c1c3908189251e496c72b528f8106075472d81f51ca61de41d1847d016d051e0f7928f028e396a9cac0850102021c6cf925b1cd54e4e02f9208a6f30bcc1748e76a4bb017c92e47879b324cf46df4147a6ce051c9be81e303de07b40ea805f1d4e38c473680df010a0bcc3c380b70e021c143fe87ed0e5e1c5c9bc83c31d2a0a0c7404787a6ce07bc736808501a2030c35393911d8e478424a8ebf00620fdc25b81991d6a3b4c0ce803f08b6496c6d9864526be0aec7404147a6fa4a3c0f181ef03da075406880cf0192030c02f86a71cb63a9c718936701be39b474a808505e609fc722803d0446493403886eb0ffa1e1c36793911d8e478424a8ebf00660f9c1fb827b002a3ad42ed814708b611129c8c0d1019e12cc25a8ebf1da64e3e2fb86408e471c8c769538d80be4d2a9c5c2fb1ce14e269b386a90c9217dc7348e7b1c563a8417980e1270f0f0c18d537ba49a38da947c1ef24a64a3c6f85377819e030c92a826d256e3772947c1e300de4a3c9bb80df25e2387a9bbd37b03aa4ddc9c2c2f724dd4e0e06780c324aa09b495b8e1ca4df017c94f87bf0e8609b4007800524dd4a3e9bd81ef03aa033c061805f26ee0bdc947929f0f7e1d0c92a826d256e39b294fc05f0de61c6c94f528fa6ee0bdc9bd81e303aa033c02f80df01b2366499e936b1b7e387407b928f24a94a4e9498272a7031a9c1d28bf6a6f30754061805f0d4e052410180f526f14dee9bd937ca6ff19146fb525da4ba1c029bed25303de37c29bdc36726ed4de60ce8198a6ef07b49a053759cee0d9c6ef5373a52e1c829b8ce391cc24dbe0469280a6db4db470b5363845a4d8a9b6c3851ce11e463bb8790a6d7022416782b0a5974b2c05b53698e0602da6dec6a71b7a052404580f503314d9e04692e8a6cb4d241e45363811a0b2c1595361a616080a9afc05f01b20254039935da6121bea9adc0fd02914d6618083baa6af46c408381d2a6ab0e941e2535385fa0ad29a8c8070ed720043b5534f80be037c0ec820302924a5c399534d8f7e1bfa96bc08901d20b5c96b53498e9e1df2974c233060a0ad2970c7bf0db93a6e05b8e9b00e5487600d804b03a60662372c6e50f5138ee8f585969b4f19fc34f47f3900e1ede40087b68f474a5c3a5474f8fea1fca3a3c709016d1be670392531bc90e0e3d987c910150d0e40087a2835f0cec1a84197835e0e0c1a18da7243a) (ReplayFast.packedGroup 6 0x36dc36b80789b6f067473392c7256601e40a3827126ce499c0ea805f1cca3ab471382f5033e068405b8dcd1b521c0c96b924b0ffe38f415b86d30e9236da9a1d2b3028e034406186a7274212549a183f71c114cbe24b84909d63017c0a54e67828e09c49b39267258e075402f92b3269a02dc38287ed0e2e1c043fe872f268a4e849d28eb11c3a4ddc9bf87010ffa1bac03c827126ce017c0ce819f25ae370c71b8051007a4e249978e66a74b4acc9a28385274309c49b38147273f065c9958e16a717187c2435389817a030c9d0537f9cda4dc60a3827126ce37fc0ea805f26e14dde13893671c3a051c6ff81d500be367c0d08e6d26e307cc6ee935b269f0e84101534d85e64e2a9a2d2c72566051c138936724ce075406880c300be1a9c24884a1268a39c473382fb016e4d0e38087fd0dd6017c9a15345828e09c49b39267258e075402f82f3016e1c043fe86eb070a38249a1c03f265f116c03952c7a56609c49b38147096e385c738820725870e1475652b38c8a01e2761d2791bc501e603c8ec3256639da761c27126ce01e47308147070a380203cc0791d864b0c0f492c6a63b117476552c784e24d9c0a393b126854b0e761827100f2051c9b38df9070a3872765c05f25853b0e03c93a31c6201e49d181e71d4d3ac60f48e6c9b6f09c49b38e65028e499c06880c300be1a9c01e8223002a0aac1f3861f268901e635480790c911d569638ec509663b321eccea703e6379203cc14704e24d9c93381d501a2033c02f86410bee1d5415b931d05d20aec1ec81f51da236cc03c925b0dd63b1c3fe93911b5b1c0405b43d98eaa4c7415d82b704e2034406786410bee051c9b3926703aa017c6d680791d860f646db84b324b63b2a6d6c755263a0aec174827101a2033c32081f9028e4d9c93381d500be1bac37787fd0fda1c043a880b727124e1c2598da924b63a8a03cc0bd0186017c03c938d00e211747588037265e36b298ec27101a2033c32085f726ce01bc73681f503e61de47328ddd270e1d4c98e475584e2034406786410bee051c9b3926703aa017c356934d05c2496c3aa8e6d1cd239ac0fa84b30ef24a923aac2710d5a4d9c9a682e124b6034406786410bee051c93381d500be0ba49b881f50eaa4d3c1e18e0d1c1e12cc928537184e2034406786410bee051c9b3926703aa017c75f8ec709664a929a7c2e9070a1d529a6c27103f24d9c35686a9264e0f843bc875507864bf655f83ad15351d5613880d1019e19042fb805f1d563a8422e83170eaa01e43df86f28ef34de41768e6487b34d9c73782e9016e1c043fe874d270e0c6c75c8eaa84e30f6472d80cf0ef209c40f283d90186017c97e8e3101be191474083c3274e087c11282b51cd94c661128632a607033c061821f044a4e9297dc0b707864bea97ec27103e20f64753525fa3c23a823bcc27103e21de46facdf505f20bec7294df59cbe0bdc756477987b23b4c3bc827103e20f640a38e5b1d4e384c9d881471c26020c0ea80d1019e0324061805f0d4e0ad4019821f045a12547228ec7007a12d431980b70bb617943808ebf0ffa37d28efc2b7062d37d6375939e8ef309c40f283d901be38c2138c3d904e237c2319d25f04dd0f6613881f31bb607d46f281e91bae0f641e1877925de377c9bf934d028e375404182f701be0754068805f0c661d0c3df87090de602dc23e84b7263237b2319c2f704de17846fa43d984e207cc6ed934d028e375404181f51bca0bdc0f48dd701be075406880cf00be1a9c1ec826f0bb618cc3208ddf1bee17946f591e11bda12d405b87010ffa1bdc9814633a69a051c6ea80831bae037c6f281d500be1ab4354831307c2477c9d38df70c664bf29a6c0cf0186087c11282b51bb90f6602f827103e607d46f281471baa376c0f48dd701be0f6417b873b0ffa1d349a6831b26e94d360f98271028e37540fa8de50e861efc37f9303a6064c5e1c28ddca607051c0f98dd5010607a46eb80df019e030c158936b056e4c5c6ca43d981060bdc0ea80d1019e030c35393770e861cec3df87fd0e121d3405b83851bba0ad41588033056e125418a8ded1bbe12d49bf427184e24c0c9b893ab275e0d9c9d68145269e0e7c0a381f71d2a3a041ec934d1b814ebe138930326e24eac1b393ad05ee017c07086d1269e4ebc769534fa69e4eb29d7c08305ee4ebc9d8c3851cd94ebe0ea80d1019e030c35382b5056200cc15b849524a212d476346d181a2033c32085db0da209ca9d6c14726854eae13892df819e4e8c96f53a98c3e399297ec2f900be038497e53a785d6034406786410bb61b4413753a5856a38729d1c1e903ea389a9b8c27126e20f041db9398a73f113c9cdc45700e94e66713938582ee3a223f2c8010fca194a9c0c32705614b7e75392df1c614dc69818271028e075417b836727024d0c9a793711d020384937537186ce4d3604182f7019e030c02f8385030639b415a82b126d6087c15b8db304da036401c8095269a1d0a9a7c36705ee07a407e81d500be1a9c2cf85870a2a054438c87db0e824e0a9a1ce1303d237e2981c2711c3607a472d52ef87424e026e0c6a7175e0eb4628427184e21aa41db86ad03f2370497783e49b8307d436bd2791d290eae02f937084e309c406f814703aa017c1d586d7273a37047038e7701fa4d6c9a78713033a))) (q (q (ReplayFast.packedGroup 6 0xc3471552e9861a4e3a96fc6a700f212c46db418780be061a968d2dd26314b0e1819322a5331a9c6db5285a3be0aca937c51f0b2136ce02f8db29d9712f42c8418183023ad603c86a71d5b12f46db4e478e021ff437583ab1c8d3a3e1b3926e9d0b0bb417b8e4a8e930c243a44e458d4e01e4718c4cb1b6f167c2c642fb86ce4c020c0cdb703020bec13886d71d4d36ce2f2863284e309c404181df1b6509c606c82709b673b4c17a86a723c23afc25b808f00be02dc38087fd0dee38c4740925b09723ab46d94e318d4e47847188ed31d7e12dc17a805f016e1c043fe86eb0e0a1fb43c592c31da63afc25b805f1cb6179494242fb9b6e3b4c353818123c23afc25b808f010639b49748e5b05f2179474282fb1d4e077c7224e859cda0604070929905fa3a02722ce310d4e47847658ebe9c631a9c8f08ebf08b6470c75a41818302037c07080d91c623a046d983d51d4e4ec423bc2fd26d50606763818108ee3a9a36bc6d7065111de6db832900f20c0474783ba85f701e47424181a76236dc76984b50106077c02f82fb016e0604740808d05f64a9415b82b3045a0b147224181811a1c0c3ff86d30e021ff437b808300be0bf49b582b1056a36cc15b821f0072492c04a847703020052756c2bb1d594b0e03c82ff1ccd3ab6997924a9ccf023c35384b901e6399c24a4207840e3ab294cc08f00f2035c73682b5004a4a62959c4b90929492e01c80989c57023c26286a71c553ae607084b326393a3e1e78e949cf7038406c8da29c5712540138e2a8e93023415a80250e9138ae353808f1c5612423a4c6ad011a0ac415a80d5045a1d226dbce7b01960c3c6db8ea69cf701e473d83bf1d4d39ee1c28db71cda009401082b49ccf009c06a4db780f21ab41c28e6d011a0c2415882b5045a12fc6db4e2b89ae03526dbc0d50c8a1d2607582e48e3f023418482b500661a9c2628494830f176c3194147897e199c32f808d25d20c249914079828e01e407080d9030e38046cb925b0c8a4e82242d3671cd90f669c786451cf509c692d8db2830f09c49b38eb900f2038406f8e1f030e49e4711418780f2037c13893671c3a0e14713407984e2051c06880cf0d4e36dc03c8e0d23c24e3c9d040799b6e051c138936724ce075406880cf00be061c03c81e703d20f6473380b70e061ffc3a48797263e4e3c353931f23c239b496183851d46187c9c58485002618b41554079830e36dc0a3827126ce499c0ea80d1019e017c353807903ea07cc1ec92b31c564dc48f08e8f24961c7c3ff870326ee02da925c18901fa492a747c0cf01a209c46db81f507b2051c9b3926703aa017c96f9343016d38ae959807903ea36dc06886a7033a3a3c9898e2b23c24dda715ce2b25a21d52989c19d1d1e4acc06780d104e236dc03c81f507b207cc0c3814726ce499c0ea805f0d4e02dc38087030ffa1ffc375879725864c548f0924b070a389c751931327164d160038072a4970e146f24e8fa566033c06882711b6e01e40fa83d903e64d9c96f924a80f309c49b38e8f2566033c0688db707b2081c17a807924f2398a747d2b304e201e46db8e67030e051c9b3926703aa017c05b934524f207c4103814704e24d9c93381d500be02dc38187ff0f2e061c353937b1d1e47849bf801101fa4e2c6f6537f9d1e4dec35391e1028e09c49b3926703aa017c05b87050fda1c5c38187ff0f2e1c043fe86eb030e378c758851526fe4e2c748537f81a2032402f83e7000e4e6c2264e8f9b6e3a3a9bdc27126ce398a9a2c7030ffe1e5c38f926703aa1a9c9a28189002239b41c28ea11d5a47849c58ea2a68b02f406186a7033a39b496183851d42389c8f0819f03423a8c6e68da90c3e0144242849701491c2e38580b6830f09c49b381871d73079c0f493b11d4d061e6db827101a2033c3538eb903ea0f640c3934526e247849c79377870a4cb29b8c1f51b6e09c49b3931ea68b4d9c734938f25bd0f661ec82f305ea3a849c78eac87b34d9c7328e69271e4d320c3c14704e24d9c93381d500be02dc75c818326861c143f687170e021ff439781f503aa1a9c0c3838507b2389a9a1c7050fda1c5c38087fd0e5e07d413893671cca4dc470e531f9cd24c561c28ea0a5e71fb436a52dfa62a12d473852c7a69a4e22925c14704e24d9c93381d500be02dc38287ed0e2e1c043fe872f00f2399470e8ddd26ee4b5c9bd4eb99b6e051c138936724ce075402f8e6d1cce492c0fb92c7040e0bd405b87010ffa1cbc0c18eb91c614b460d092f2a58f01e4138814703ee49e46db80d1019e4e3c747524b84e24d9c73681f11d870e147534e678d4e3afc9c892d09b6f051c138936724ce075402f92b3258e36dc70b8dff26860bd405b4db79b6e399c9254db79b6e4b7c73392c72566051c138936724ce075402f931f1d8602dc9d193449d874b7c7338079028e09c49b3926703aa1c0c3ff871f031203f47618de4a63f36dc96f8e67258e4acc0a3827126ce499c0ea805f030e4c7c05b937f274707d49c4ce6505ea3ab29bfc27126ce051c9a2c1f7268a081a98fce6703aa1a9c38087050ffa1fb4397871726fe07d49d183d987b24c7c758537f8e021ff439792df00f2051c0ea81f724f2388c75cceb904054b7e733814503e20f626dbce6702fe36dc925c1f925bd36de6db81f524954d1617a8e6ca497) (ReplayFast.packedGroup 6 0xc4138861f1ccf4acc7514271892a09c417e8e649b53017c6fb8e711cbe07841b392631d3925ce3a092548daf1a9c0458079033603d49298147032e017c04384b50c3e39246ee836702921c643ed8707016e037c06c8e1d24b2367a24ac6d70d4e01e46db86d7028e01e43538973011e125401891b11c2525ce32286d7028e065c03c8d9712e60bf4391c7231cd9365e0a38e1292e71ab435586a712e51e5e0a3939e8daf051c0cb807901a6365c9b38da90dae1e5a6d4c0d3019a19149b38da90d4e031c03c819b005e09ec333865f086a17ea6d9c085260136a60a3819700f2385c733932a9b2f051c25e80d3018e065c03c86a71b2e1e5c6d4819b005e0ad436bc6d70c3e399c25d8eba9b5312ec7064d9781a601e47338147030219146fa80d3018e065c03c86a71b2e494c0cd802f01ea0ad418f80df01b239b46d4861f1c5a49646d74d978962034c0638147032e385c6fe8e0f2656021c23b82b51b2e087c06c8db29d7f0d9c948431f8962051c0cb805f063e021405b87050fda1c5c74e861f1cae36e46f64e9d80be37dc6dc8e5e863f12c406980c700be0c7c7248ddd010e0d9c05b9295261d39160f08df71bda38ce30f8ddc9b730d9c0a44da99c6649646dc4d999ce217947244d2986664c52646c2f71c9125ce045927b0336008c08380d501d203bc0e94485a4fe1baa138c14700f21a9c7038e65011609c218fc14700f21a9c7078e6b04e34ac40cd418183c237c49298e12828f01e40a380d7030209c473d808906520c3c25f924884e306040a380df252506060a380e101be4aa418f8079030209c435386670cbe25cc03582ff1cce121410392a31d4612ec963861f1d5617ec2ef8d2892e70c7c03c8181028e036413880d70d4e12146d482070112496c751861f12e625b425d8c8c92db394c10386a70cce197c3028ea10bca34a2242c385063f051c07080df2552051c06c80df1b3212140a380d91b3a037c6cc8271262601e40c0831f12da3afc036938e991b0c8406a496d8d4e199c32f84350bca18144b6938e863f060413886670cbe12ec3028ebf0bca0c7c22e8ed0863f1a9c2678c8c84e301e425f8645028e038418f83851ced051e138832926ee39140a384b100f21a9c1c28db71d4d37069778dc09c8b051c2588e451cde12dc25a92df1d394a861e18dc09d3b1a9c9504e6f80f21a9c6db8ed29c8b051c13880790c6e3914736463789621d2218fc7491cc1051e138832926ee3a7418f80830c6e09c40a393670ef20c347378385097e190497485db1d424c747554e6f861a4d9c25f864125d2176c734931d1cdd4aae0018eb580be01c20a3c1471d3b09c41944147863e09c4041805f028e3ad49bc80b70e021ff437583851d42394c112818723963a749a58eaa9d6b12fc13880791d6a1d247324eb5863e18dc0c0808300be0bb405b87010ffa1d34977831a863f077c0eb936b15fd051e0a3827126f218dc0c0808300be02dc18f83851ca50c7e38287ed0e7e1c043fe874d00be4ad42f1831b25de3aaa0a3c4350c6e12fc0a393231cca077c18f845d1cdd18de1388eb51d010f6635392aa87ab0ac4732431f8106017c05b87050fda1cfc38087fd0e9a1bac7248e6500ea001413683a1063509c60c080790d4e0c4c18f806b26ce0bfc13884b107aa0f64994820701e603544bf863712ed4ca696f93b087ab0bfc21a8e670c8a1d52138c31f05fe01e413881df265e0f549948afe84e30c7c17f8079077e09c418f82ff26ce01ac189818100f24e941ec938b2547081c0798e67254603529d2c4bd27624b1e25d8ea08f2f12fc25d8ec48daf12ec734427180f209c43cb864525321b5a3cbc271097e12f436b4271863e0bfc9b38181010601e402f8645258e02dc38187ff0f2e09c49d253a981e603529d2ce65040e399c9bd8ea2a5474a8c751538ba6ce01e435393b10b220e1428f8e6884e31c0c3ff8797063e4d9c75a818101063b4c73682711d8e4dee1f6938a95ff077c753431f95fe0c0403c831ea52701e418083bb079e0f54711525fa52602da723c2f124a92bfe0c080790d4e391c079937b096219149968aff24bd4dee72380f30302020c03c805f0d4e3a9c9b584bd03ae19142c88df515fe145405b8ea10e0a4ab43f68de50e2e4dea951c6a7011a4ea44bb4aff840e394c35386670cbe10d42f2860512da25c469480d505fa399418e82a115fd391e72392df0d4e19149518ed29c8f3ad472352b786560ac2723ce5b03be020c02f92b70c8a37d405b8e47070a01b403c938e9c8f060403c86a70cce197c3028ebf1c8e17944b68385271f4e3c7364e47870a391a95bc4bf1bea4adc25d8ebea56f199c32f84350c0a396c0ef808300be02dc38287ed0e7e034c06381810d4e3b4c2f28d2d070a0eb473692b704e94e8e3c493a18ffe1e5a9cdc08d05fa0352248c08f09214e3e17e938ea723017c05b87010ffa1bac03a80050c654e3e04682b127130cb406a4d9d9c9211dc6ce537f9b5211dc732537b81fa3ac29bbc30f00f20efa9b8c0b7252a052a9b5c6a726854c9621a9324a647199c32f82e726454d1605b87010e0a1ff43f686eb0f164d142205343a392389a997c1d7077e389a98fc6a72633023c24a5249a492035298ac06b05fe03526ccc6a72392387423b8d98a62739c423b8db8a587199c32f92c29c57)) (q (ReplayFast.packedGroup 6 0x3a841f687791bca03f40ee80150da61ffc38180b701b64e623bcc07502ca35ea0c3c079011a0bf415a8025030e1c4e07986d7897603520c3c079011a0bf415a8025040e3b1c322818707b30f6432f86670c0a396c76992f50e25061e03c808d05fa0ad40128187040f03cc932418782ca0c7a0c2d2f30df50606965809880f3061c03c939f03be077457f8ea31cca081c6f292ad0c3e06144b640798dae381c0f0818100f2375236bc1df03ba2bfc6f28079a55a01e21eccdf106ce396a0c3c075030e09c61ec8d7a830f191436b8645273e09c40c380750d4e35bc7328e6b1c92377403180fd06ce1c8c73684c70b2214540a887190fb61d04145873f9c6e088413647239ce2199c32f8e690c0a3664389c61518110f661478e88863f01d46c4427184e219149cf831f07b11b5e1c2939e87b31a9c1c28ea70a46164218fc271097a3b0a138c0751ade0a3c7314187830e0bcc1788e52830f323473241479ac60a3c701407989964b0a03ac075266a01e41df8075828e01e435380751c0e022c0cd80311cce051c03a86f91c0e1a9c1388dbb267e065c04381871ca64d9c73284950c3e081c18f939303b24d0c753431f896212cc9748ea0830f051c03a86f9030e07649cc418784e201d473b81470df2381c353808b00f2066c0838dcd1b764c1437587fd0e261c04175808701ea017c05b814b096214542c88ea680eb09c40a380790d4e061c03a9367092a38ac1ec86a723c2023c0a380790dae0c7c70646d78d4e023c03c831f028e01e402f86a71c02499c70b80e1096e02dc38287ed0f1612e498f83e707ee382422d84410a2a164470940758d4e061c0a3807900ea0f660c084c30b22148c73d407584e23a14353818723c211d40a3807507b2383472a80e124a6498a03ac271030e1a9c047807900ea0c7e0cd8031256501d6742807508ea051c02f8e171c0237f496c84b701c212e498f83f71c12116c9c886df001609ba03ac6a723c2051c03c805f098a1c7c98f803107ee46c47048e011c1a37f46ff803f08b6038403a86eb0ffa1cec95a85e31c29061e0a38197030e0c7c9b3879724a639140c3831f26ce1e5c353808b00f2066c08382711b764d34391805f0dae3aec6e78e6b0076021492e80b7096249bc76346d7830e0c7c9b387970d4e022c03c819b020e09c46dd934d00be021c36b80b709621d5425a926f1da51b5e0a3819726ce017c38087fd0dd61b5c30f92e31b851b5e38087fd0dd6017c6e9431f8e46061c13881470d4e37d439f9253063e07840ed81812392375a18fc271030e1c8c6fa873f1b76494c74e81871bea09c4391873f0116494c6dd86a700f2066c01780f5063e1b5c3bc84b51cdd1de638680870d4e022c03c819b01ea36ec929805f016e1c143f687171b52021c3bc4da980be377c6dc8e4a8daf1a9c0458079033603d492986d71b511cfe0a380791c2e1e5c7008e0f1c1a021c25a873f03c206049568dd48e7f038402f80b70e021ff4375874d01c2023439f802f25091cfe036808d028e017c1d580711bf600dc01f822d006a0fd47044723830e1cfc9b386a700f23ab43914d978786080a391c1470e46065a3a4ce331bed1cfe0c38271028e37d43a492530e7e060425e8e7a8e7f09c40c38df50e921a9c0458079033603d401792531b760c7c6db81871bea09c43a4808b24a636ec3538079033600bc07a831f086a1d5402f8d97016e1c143f687171da2061c1388df50e92365c6dd84350eaa1cfc740870d0ef30adc3bc4d97810e3b1a3bcc05f25491cfe3a4808b24a636ec3538079033600bc07a831f086a1d5402f873f1cda3b4c04292d0863f034c15a831e8e9310d43aa81470d4e385c7078dfd1b2e179404381471c02038498e8e14830f051c03c86a7097e1de40c3806b061a4ba4706808b24f6066c06a810724b5061e25f82710e92494c73d8271097e1d24045925300f249ec6dd86a70336008c0839293061203d4742805f252a164428a81871c92376c72b808502961c643ed8707253e02da0c3c4bf0d4e01e494a858d04e21de43a4808b24a636ec0cd802300623a140c3926309b2113a0c3c4bf0d4e01e494a85910a2a09c43a4808b24a649ec6dd819b0046041c949830901ea3a1402f85db24924ad404282250e86061c3df871b253e37b41b38150a53f09c40a381970d5a1a9c354847d1b8247241f052959cb609c425f87790e92022c929807924f636ec353819b0046041c949830900623a149249263252a119c227529580be176c95a87431be21efc1b3929ea52701e492d80d4a4c73a3c6f5525b8d5a1aac92d52499d1e37723a4c1471c1e051c03c87491bfe18740cb4779897e01e435686ab0d4e1de4045927b0336008c0839249061a035492dc0f101d6074a924c4bf0ef2494c73d82711b763a1499283090e7e3a7672b8e8f1bd939ee0a380790d4e07840ed8181254e375a6ddc07901be03849578e7a8e7f0fb425980871d0a1a9c0458079033603d4929805f016e1c0438187050ffa1ffc3f686eb0da61c5c39f8e9d1b763b466ed92ff029536ee353808b00f2066c08380f524a6017c1128015007636ec1b392549d3b1a9c04580790336041c6e193051c911de625f87789b2f076c0c091c91bf11de603c86a71b6e365a24ad3790ef23982138c147032e01e43538645092a381c103808b0336) (q (ReplayFast.packedGroup 6 0x3a140a6804d019e07549be8e7302de388c94080e30786494405b870505421fb46e187170ef10136929817d032e1c0c026808b0d5a1aac32b86a70cd6199c93d819b005e041c0e9835d0142099c25585d2808709c403c925300ea05cc6c28ea31cfa37b4143828d1d0a018472b8e4106ce088413687430f7e1bfc0c081e324b249ec6d7819d0102037416180430129060603c827102e601d46c282871cae0a3472082211d463a149298ded00c20d9c136873b0ffa1d3473e817d032e38b407183c3062a0a8415b870d1cd505ce0c28287051a05cc9298723030a05f40a686f91ca6389c73b8eab1c7a07640718181268246c20c0c22105d6021c0be8197006203d40838dcd008e0604319826f08f61d220c0c5db0bc64714750414d8d521ab41f092530e460614043817d032e3a146e0847d08fe11e431b81e10e0e033c05e814d1c3e386c70c836726064e0c3a187bf0e121b7405b80dd0f0e03dc1ec414d83c23a149298723029a4cf436880e3078602dc9288701056e1ff4964872f033a080a0a6c3d5029a06041e18d9b24a106066d18e391cc20afc02181808e0f494c3918e850c6e022c353819b01ea041c3838e1b1c3236fc1b38221008e09b43a4c01525c21d0a383c6a70116066c083927b033a078474292530e461b4407183c324f91b463918e4b1b8a38e49ba822124e61de231bd2531bae377c6ec81db01c60f0c92882b705721c346ee4185810e05f40cb925300ea1ab43548d7b1ae635840c282ed00c207841f092f11ace1b441e1870d056e18dc9284147a6ce019447c8deb028e1d22368d25300ea35cc9788d611ace07841e1878b1aba03dc368807524a6358403080870d4e49ec0ce82030e661cd43f687db0e2e1c1c0a580b70a2a12c42c88d888f1701d46b78d730d5a4cf46ad82e105761874999477981ee0522138c07504e20a0c1428d768eab022c0f7820687b3011c00a427180f209c404586a703c6066c017935302fa065c972828f07b11cfe3aa8de28e3301d46bb43d980ea36146b7861f0c8a363a138c07504e201e41ec83270e191c0e3bc8dc087b3195c35480790cbe1c0c14786a50c8a1ab414583df1bea05bc03e8e9124a61c8c0be81970d5a1aac32b86690e920f640f087551c9e13543c581d30956144c2a78515029e1c643ed874124aa1cfa3c5c1e124a61c8c93d8dbd03de1c643ed89731cd90136026808b0d5a1aac353921c87b337043a4847907b20d9c724861f1cbd1de623c8de307b21d561b38e4e87b30f645d4472380c2018c6ed470382fa065c04580751b0a19146c7861f1ade0bf415a802f23621b460f78d8880f301d403c86d11ac60a1c70146d180f201d4368838500f24d9c03a8d6f050e398a368cd7b050e3a221eac0e301b6368a0a3c4c925d101e603c814700ea05d46b14079828e383c03c8e071d0a380435686a907c237e47038dfd032e0f5431bc47d25410f5604380e303b6018c97d4329811a46da0a3c147270a051c03c83291d1239dc71380e31ca60bac03180751af63a9c265828d1c7a088494c80c3019e19042ed826f0e761ff43a68317056e0ae41ea4477861219021ecc3a517a9051e3548079028e19220abc06304dd053604686ad25060ac20a3c0790d5a051c046830905620ad4012822d05ca0534073932108ee053603c8147011a0c2415a821f00660094333865f07b20344320815703e6053431b86010a3e470231bc0751ad6359c978806307864e9a0a6c5db043e00cc0128e8503be01d4333865f1ae6392c6ef937500c603f413a86010e8647043df85150e3605320abc033004a199c32f81f7063e18040ab91c087b31ab4046830905620ad411682e5004a0adc31b8e8503be020c36883d900ea35ac6b392f100c60f0c92846d180ea35cc1ecc0e52641051e0a383d908ef07a40ba831e87b301e40a393b103e60e147428e611c9238746ee80630786038c1b386d0830f05d40c2c6a723920c7a0a3d3b10d4e38c203cc0790186033c0a3864527024e7a0a3c187028e01d46c2828f1d21051e3228df5030a01e406780c30d5a1aac333865f07b21c8c0f4814726c611dc15a81cf00661c0c04180750d4e35ac6b08d8f1ace35a46ad806306ce12d402181a101b6281c967847913fd051e03c87230cbe19140c280d10192199c0a384690bfa147c22947238cbe19140c28079019e030c33393b1056a00cc18f87038bfa47121ecc645030a01e40f9831f08d2034406486670cbe055c2fe8452830b06140c3c07504e1061632f807901a24b0c3338605019e030c0c28e571d9a4b7439181f31d8d061603c80d1258637d432f86670c0a1d5495c808303aa033c06186ad0d561de41ec81e90f16061c14e936308ee0ac415a81cf056e087c38187971caa376c70d8d9d1c6a0fb407e81a10086036c00a818501291e5e1b38deb1bae36542f280db0c651c0e3818e5d25ea1c0e3538bf3030628120c3c1870e064a3a3c5c65f0cce181435686ab0d4e397c6fb8ec506ce3b542f18bf326da060c23b81cf14090f663bc807901a24b0c1ec477980f207cc18f828f1d291c8e6f68367181a0e141d28e6b256e2ed2381c367262d061e1c28722828f01d41c28d6e80f301e403a814680f301e404682fd056a00943898079053a061c9bf93631c7a010c72980630c8a4cb475180831bea023417e82b5043e) (ReplayFast.packedGroup 6 0x38ac2ab896f0ade144c2028423093e24aa733c4230a25399636583310c91398e19c83a906d50fe633685d523d2016c1fc842c9cc30e4435d4e5f87220d7272ec4230ba5396e3b691f5035d395636486ba9c8f045472a8e471291395e3e185949cab045404180811caa21140d587290e9e390272ac115137219fc09f88a51ca71a84725c7f10eb206ba724c5b7006938ae041808709c213c47154e478106021472087f10ed60d0c2838e458ca20e3a720d221137138f636592689c731f0c3e283430e9e141c32586a09c6f04f42894e358b6e16d401a4e338a0e04540e9859b83f2166a718c6770d7538260418085072e3822716c31d271138ae2ac896e9c4f4d241e34e23827e0d8270fc11d0355387604180870ada15d470c4e1b925626b631289ac9c3325bc70acdf11291266e4cd86231359384e1cd887990f2189c4d64e09914a381e19d838e9c0708b41574e01864a0f726fdc083010237e60ff81a89bef1db46fac74f0d4137c627285588f1f018c3c792bf24c237b6962800b02ad37ae04384b50f0902762bf809d072a035404481ce9bcb15c42b446ff87ea119422645e98bd21c8c37f4de380aa02926c7c0f11b1d377e1f6845d1b9d37760f480f124c9376e92786f69bb3069404a4dd7807e038422f80729bab15e40e94dd3807e116c6e7c4430b071214039455d8b0613dc2b144958aba12526e6c10f032508be339822f006a16d413340718786076c0384dc583c20d9c0a44dc389ee15b42c085629b83064c93a81110ac507060e086ba8be700e40d080968bdb17b42f986729b7f15f435d440188020ffc3394dbd87320d6a0cdc367033649c41364dbb8fb610b26dcc4bb089d36de233844c9b5b1e543dc85529b5319842b54da3a6ba025a6cec3cf07691f663ec92d29b37191c35d4d9981b200e475a4d9581a6137a6c7c5a5043936262bd86ba9b0b0e6c1714d6b860207d4103473983ea35aa111c22305561ce41224d8187d211026bdc05b08590c660f88069063135de102809725b61cc26b9c7db086135be17585e10c7135ae18791d29ad31c4437d4d6786760e226b1c4bb089935861a787590ef60f126aec14b002b476400a4d5b8976137a646c6eb03952ea607581c7095a029257fc51f089925ce17585e123ba055a4b6c14b26e6062247cc6d90ead20161878801899203523ffc30f07791ff620e91bb23d11fd639f86528fdb075c37e870304061fae1e083b48fd31bec3f3d3091d691f8e07584ab014d1f861fa84308fbf4aec37947dda4da3ad23edc3fb07f219ca3ebc2e90572088c97382aa8e731ce43a547d58eee16523e9c0f109bd1f4606e929d01291f3e95e84428c67018c31947c980c6497a3e3c0db259d1efe0438eb88dbf019436f47bb83b249323d9c2ed270d1ec6043937a8f5302049af477983b21de2389c06d0e251e7e0ec8eb08f3b07649ce47978102492a03bc05f00ed01ce02f807284db018c136409981020262155c085055506260418188888b0194222444380ca110a04ac0810129120e043848288830194220444780ca111a13ac06304e909ce031827282a301840a8414b80c2052a0a7c061029d052603081488903021c24040978102025a243c087090d1e563fa87e68f271fd43e7478b8fea1ec23b2c7f50ec91e1e400879e8e4f200439346d58fda1b5239cc7ed0e711c463f687108f0b1ff46d646cf8ffa1b3a3c1c7fd0f291e063c187808ee71e0c3b9475f8f061d7a396c7830e591dde3e487c68e871f243dd473f8f921eca39dc7c90f511cae3e4872a8e6b1f843eb47238fc21f4238ec7e10f251b6640286d88e2f1ddc3ef47098eee1f52383c7bf0fb91c163df87d28e071f6c39a46d38ffe1b4a380c7ff0f09194e3f586528dff1fa432946d98fc6194a00ac6d900291b5636a80148da71b4c00a46cf8d9e0052038c0df00be01c237cc30705691bbe0318e468dbb03f4030928c8da315f490646ab811a47c2156c08d05590b4604682d08d4b01b48e0448d811e1232053c089014d175633b85d486bf19ec1af43618cf60d8231bc06b2365123e047848e8927023c249427b80d609ea15ac08d05690abe04682ae8563023415845d9811a46d2159c08d0565159635385648acf1a9c2b345698d4e15a22b1c6a70ac5113e036844e82b301a40ac40a581120292051c089014502a604480a88baf19dc2ec45d38cee175a289c6790a250d7633d835c86c719ec1b1435b8cf60d6a2b5c6750d49125604591a6832b022c0ca41938116064a0ccc08b033111fe353856a88a301b4228445380da114a226c06d0899051e23a814688f70ff48eb445580d6467a1f1c0751b090f6e03a8d8087b301d46b943d580ea358218cc30f264101c69b0807084e31bbc3f687510635072e07093048393072c35c81c884df09bc0d0819f1f5509be7e981a3206d061e17680e3030d066e0ef806306ce4d6a0c3c3c3063106160368454830316342c784f70ad105ce35886b907b905361f186b307b5051e02180b786620eda03cc7770f3901363fe871c8087010c748818700863a2403c827100861c64043817d032e1aa435683dd1b8211f402693670502125405b84951ce6388c0f0806101c60f0c92b9250816f021c9298dd71bbe18dc1e18146809b01e40be92530086065c35482710d5a0f746e0847d0e32021c04587230e7e))))) (q (q (q (ReplayFast.packedGroup 6 0x46ce81b873b0a0206740448029003246cc1a6811d0286141c32586a11f460b243f851b38cee18b442b8fb90d960e448e684a90d7540de3fc91a5206d21b61bd885b236621b28dac25b0ba921b6434833f0d0a023c04686a10fe2467c432886d0fca21fc30c861b226121b6047808b09c213946f2886ca367216c8d98089011646d440d8395026607428dac15d10da060c8d287f10f6e14c43ad886aa36715ec8d3d19f10c91c3e3878350a33f189443f415b9f92397c1c2815aa1ef095c16f5019872a02240459018a12f0eb41dc415b8112022c0ad8e5ea05b18b44964fef857e0ae47f750218fe21d6499b4fd79fae0aec87b4fc9811a40847e481a1034640b27e4d021011202347cf819f1f91408e06280c3011e407e1df8042a03315e410b81ce9f73189c4964fb389ca141a0aec08f011615bc0ae4ed38eba1cec9164ec38a0e370e1a888278ebe1eaa19bc089011a0b820aec4f10ad1056e7dc8367203241b40d28fb2828b370c06280c31da6051419b83bf0052030c0ac815d0a762144044808b104e42cc0ad8ec282bb0dfc0ae88509b870cdc0a28ed30052030c0ac901f0a76240c428833f011e425c3b9838b030625ec6e1902313264366405909983fe486284bc80d204520c61cb8830a04748544e3501f8052030c0ac853b11ad05760b0815d1cbd3ee6044808b212e407c0d28fb8866f051401480c302b214ec19b488b8726222a7dec39305c10cde46b83ad138d051619b8145073e3ef419886b90d6205cc0b083e0a0430224046808b1f7642640d290209f7b25fc0a2485d8c4e21724bfc97f11b60e9445c497f87420eb448448c592fe0eb44624ddf8966377a76ac6271095222e044808d11153b3681b885a9d8b25dc75dc62710d9215e42b86271151208e4d7862710f5051619b88231d7605148114ebb8d720224046903710b6222e19282e0904f02240458ec490470cdc4118827117120c612982e2904f1ae4044808d206e216c17082e3062608f41e2877b0eb24cdc129888a90470cdc35c8ed3028a0224046833f0d0a208c413836b0ec61d943b5877d23420f1418982bd05c2206a411c0c3018a0ed4769802902b202e40478089104620c46e1821d1cbe0574761808b2165397e044808b11d73b5476648319d7623aa411c685067e051486c4337a33e059c0b1815f1da60cdc7de8822866f030c0148159066e467c0b3816302be14c476981451f7a20c219bc16702be3b4c0a283371cbe208c7e683ad10a5397e0af8167233e058c7de4337866e0cfc19d8e5f1115467e01480c302b240940a288c5067e3f341d6897e9f9b1a148cf4ed59d8e40c40d18fcc91d73b4c41c88c50d0a0cfc0a280c5018602241da88eb07423b541b58ec707161dac3b148318d0a0cfc418882709ca0e841b587630ed61f948d0861b1095426e8fd88089d9b3b3484e50238d0a0cfc8cf4fbd83060224045909b1f7a0694811519f86d61b9e35086e70ff543660c1838b23f61db2730c67b1cc140de31388d29d77056c0ae8ed3118a20e475d88eaa04b023c0458fd389ee15a27dfc21107bd3b56342833f0742484a769c0890116057c0b181c89da31e54404496187262582766d025034a3efa763c19f03423e92762d0b31fe6068c8274ebb81123aec1d08ec39fe6068486c4ebb81160e848594eb980aa029a164c75905920d5211cc239047619ca758c7b71d5b1f0c2cb4eab9c120e6c052448789660fb422393a3090d3a9e2d0858e8d9f018c11086ce9d4712d41f685e5088d3a8624793190ae21f2a74ec0dd01c63b7274ac1ed03253a4634386be81df03bc744c1e701a924a6264845292173fec02090549007200c3f7440f881e242c2068928881f103c20489149d0b389c8d245838b0611023f9c7f30aa93a062fb827a8db71b6c37e80969cfb023418380d49cf715cc0e84e778da61bb2739c06126e139c625b85df088539be0f5810d02b139ae28f84c708a538762608e1c9cd307b418383b48e9f16543e187c506861d3c285850708b2192c34e4e4781d2029a720d1f50ef926e61d69242936715fc05081d292df138c4b74987853e165c3bb880a92df0a7c28387a51011258619283e4929304c41ae48f584a60d6a452c13906e20d72422c6c70d751f2e27b8564893f041c0c9437386e61ddc7208595130d0dce72389491016127c4d983730a96261a1b9c96f108a127c4d989b9010602043968dfb035606a447a811d03f21b1c4528373072214ec1ef8961073e0a7a396c72d0f961652723c49f0a8a26ca709c4050a0925be709896f1c82261c04380830aae39163db8e569c83127c2a589b29c27384c2b986a7093e26cc70ac6751c2938761fe844e88670284172442b8856007c2194e158d8a1aea704c0eb014d129e02a84a7135b0fdc216499b8f560ce43af834e925719bc2e9449f893e266a43cc4e30cd30d0c282449f893e261c3648e471c821fc43db849f130e38744d6892b0cd219dc43c86ba8cd3020c04386a70cd225bc2118e1490f339043f8876b1c1221e270dc4f10a2538661d2838c8f0f09841b046698106021c33486a70a26386224fce1b10f2021c72087f10f6e020c7238787093e25246f8896f0ae21fe43bb83430ed61c9c0428e091cd221140508e451c6539a604180811bf606ac47a811d114a0984715c37106c5127e04180870102) (ReplayFast.packedGroup 6 0x1d6490346038a42180c0369061019a0324831859f119e263c305860d130a260494f858e8c07148422b80cd017601ac034860308b6117482e905520864074834859f1026137c24b84a10956419c7d784b30ffe00e406c89850bca406c8354ef783424a8a301c6031dee14cc4674ef78c06019c0358ef70a4214d44c78f010bc63be63068985253e26024d8c229044e1b624a3c69d0db21fba301c0671dfe167c301474f8dca1a72301c06724e63bfa290c457019a032405d80670b26180c46789471dfe137c24b85210a9e16242bd84f10a26128421189b11df91486033806b1dee3bfc0368efb0b26233c22b8027002e14c42908f0108b2178c77c843124b21d3a4d8c06700d63bdc0368efb1e021ffc2f189991361251e2c9860300da019c4a38f9382e23daa7c4cf9308b23e224a3c60300ce05c47b8845700ce180c0358f45119e009c00b84590bc63da4287854f08624a7c3a7c9b10e9e251a826c5b30ba92666305860d1331412e42681ff11fd410604187c6a07337ac375473da7421cf2747c2f71d1d26ae93386bc8c07180c0b889aa8c0726ac22b80cd017601ac301845b08ba410c82e84df094212ac24b90671f5e021c25983ed0072036481c906b05f2179430a503980d2407403590432037191482682eb203605dc81c501b80ba076490448f38eb20d523ffc3ed0966033406485db0b1e163428a8551251e111a301c9ab08ae233c06680c9017601b4013801720c2418c26f845f092e416c25084ab20be3ea401c80d90c064194322904b0ffe23cc2c7929f0a6210c23ffc0c900da182c0bb837b206a23fc3ff83c320ad23ce035806713620a54306899904ae0b1c43b4603810e01b48318069203601ac820805d0c5e0be42f084b50bfe39940bb88f3206a07fc0ec92cc8bff180c33085fea55b3e640ec8f94a55300e490449ab80da26ac828845d20a926ae0b589ab08ae233c036854f0a1e457e8af845f08b645a28afd15f08ba458a4d5c4570a620c7c22b845d08b601ac0338027002e458c218929f052e443c14c82570c8a45d42f289aa863f145418f80cd017601b4034908321b6137c06f92a9216a03f43cf91d90de23ad401c803f1fea12ac8af52a9a3f64a0c06680bb09be01b40358e8d00ce15c4953cd9b053147ee06491fa8f331f9c3cc52a380721fa404b4d69834a35a2850c1931f873f0c85081a31fa13f0e0d2819f1f854a8637291e489df13bc2bd8e66a53f1a5c92c529d8cfe1af294cc6cb23e54a561109252a52738ec351528fa7461202946c3a5246d185630a8638935726ac3138876a50b0fb424052838192008c3b3528189ca14143d091ff25ee15540cf820307460e2293ec14302f549ee0db819293430f2c1de431f819a032403386a70b1a0c7a440c881115609044d04ef59c961a8a779d2751dea3b5c0d08ef2a4eb49d476e81a31e2d49d60d2819f1db549ce06680c90b1d35a604b8d69024149be73b80729b9f004c0028dcea4ab07e40bd511589c648aa6b0c3391ac1374e1f48dd2a05b0ea488a49b784ea49c40a8495f8c8a0a62467c3810a7615142a6912b12be4954467495fa2560324066853b0b1e15340659273205a0ef48ad89b724de1a3c21f895ea4df24841d488dc936f23cc1d489b6a2571a4c913502d8192033429d858f24e61534816867d0d2649bc8ad895f225610fc1d689b6a2570324066853b0b1e456c2a683ad1241257e06480cd0b1e01ac4b3895b12be16543e091ab0d7a17942ef912aa4df0e7c93a927b087e259c937895aa4f726dc9378984a4eb24849378912a4e701b48b3526f8cfa49a636092678faa202a931c3a9242a0f1492fc781101926ce1cd89b2a4bb15cc35d525ba422141292ac8bb118e230c92a88c0a4b301b403592578b6618023fac68d0fea48aa92ac4e3245616543d687c0a4a70bac31946df8dbe055a909c1dd03be484a926c22124970be40ab52498462113a3cdc0c1017e190231cc4830c721c1c3cd524385e209d290ec1e102a115762b884890ab948360ee80fd033e25b28fdc1b5093d1df63d2877ca3e31dc43a18554a3af1ed40d44ec38d021a72326c64b0c9a3b0a8e9c1e71cf947162d991e8935b17548f4805b135947061a4812f06c146e61cd80a105c146de20a8421006946ce1d483c6a0473d14883845b22114066349902c9d9b3b340104fbf8112023413082e29d9b0224046832504a60b7a4acc25306c5214e89a8ffb0576452a010c8530a96214c80c802106f6221442884d51262024c4ac898d854226fa4acc089011a3f8a436c6271109214e0108853110a189c4df486b8c562692429c53b0d8e214c43683950cea408c43591b91f7121b64368ed5103521b6429837b10da14ec06380c3011625642c491b290db0dec363853b10d92316047808b0ae6159a429c853072a0dec36380c501860efc7df48538a2a3b341bd80c7018a030c045898d0b120efc85b915b075a23140c18852a367060c85b503786f640b6363856a931b1454363837b10db15ac23fc0c70186023c04586630b1e11fa329c21b07c9008643686270042263443684d520590276329873b0a09008643691b31daa00840fc9219206d008606380c501860084045809d1f7318b47dc51b3a36621b4315808f011218b43138fb9133e25342bd8423095d46ce436837b204646cc313862b133d)) (q (ReplayFast.packedGroup 6 0x72c379928b05d6038405d801723be028a2bbc45f0956439a1f9c06d00d241d407b806b219a072c376926b25b6038401d8457024214041f990e708be43b21f9c06d004e005c21684970956025c7e84387874a200a17ac0cb01920ed216dc0c9004649ea166c0cb019201b403482cd03b2076c841908913420b340ec806900da423c6f482cf063e019c1ed859d00d201b406f803b08ae033405d84df092e424422f908b1d6a12ac3768fb525b64192166c2cf063e037c01d8457019a032405d806d004615dc26f8497059a0b6c17a838707e615fc2b884a9032a3f0c3dd845f0fd21bec832900c8fd3037c3f3c03b0fcd1eee06580c900da01a4802908b217a419407b87ed0df645dc94b8dc487e7125c06f803b00da019c1ed805d0d76366c32183f308be3ad437586ed25b641947f8900f200a0bac2508deb20110fce01d900d22a641949ae81ca870f045422b806d00d219dc35a85211bd23abc6d581d301ee06946b4840d10790bd606680bb08ae137c03684ab094a12b417a8eaf08be3b0217ac0df007601b403383db00ba1aec6cd86431e5a0be417a845f231640e475a42f585f2037c036805d232a454c6f58c8c85b7033405d845709be0b3c036831f00d60b6c7ed84ab2232117c89142db80d201b4035907b01ee033405d84df092e037c01d90651ad21bec28092970f3e1454467854e859b0b6c22b80cd017615dc26f8497059e0c7c06f803b00da0b3422f82d120190b3616d8457019a02ec2bb84df092e0b3c18f80df007601b403582cd1fb60b463f49064859b0b6c22b80cd017615dc26f8497059e0c7c06f803b00da3ad437692db20ca0b3480284a105e90b36065806b00ce009415782d1059a0a5217ac0df007601b4034805d1d6a1bac376924f25124b6c8328fb520123f9c07b879f0ef20bc48b092d306ca13a41f987f485b7033405d84570aee137c167831f01be00ec03680cb00d601a400b8025095612944a08eb50dd61bb4927928924d60bd416d80a3073206dc157826722be47a414485ad0f76422c88c90bd229e44fc07b879f05d60e1c969812109c61fd23ddc03b00da01ac034805d08be448c8489195228603dc7b042f581be01b4065805d004a1eec1938645055e0bd47058f2d1bd6462c22f91949e5b463422f91989c170be417891448f7701ac033829485eb01b4035806920f6447c87f90f3224a021c17a84b50f7515de167831f01be00ec70585769def169c72a4e0b8fce1cca2bbc593059e0c7c06f80c900da008c102819d2142067c0ce80c90176008c00b80a50aee12ac25289411c16065405d8017014a12942bb806d00ce0f6c77b865b1e1f167c2b14ef78176005c0528ee98aee3952705c06d00ce0f6c7058e54928302ec0ce80170146067c06f803b019201b4035806900ba008c16a82db032642fc85290af217a42ac83883eb075603dc8b086ec859f01b403383db063e02ec00b8d7f1ed605dc79682cf0b4e250406d8ee91caa135475549418b4e164c033806d1afe0f6c77b8e54859f019c03680691e1e0c7c7b5894102ee3cb40ec80f702961c6c945871508ae019c0368f2d019a02ec26f91fb059e01040248ee909563e02167c49725b6019c03680691e1e03dc0358f4b00ba419477484ab1f0212941678f8b1eae3d861f59160859f02ec00b80a3056e01ac03680671e960b3c7b082eb01c60c5a832c1a520c947ee24b92db00ce01b40348f0f1e5a03dc0358f4b022a032c02e8025033a26cc8358ee9095612947c08f8b00920fac8b082af1ead458604282250da541ae020906581b6025a82fc0410346048277cc0c9004606c40c94575804e005c2ba8ef89def019c03680691e1e076407b806b1e96032c0648ef7040a1ccc94b8dc520c93bde064806d00ce008c0ce819f1ded35de0d28d769283417c2c9806700da01a47878d7f07b60c7c22b80cd004e005c2d58f2d03b2169c2d4853f09aa10b44a08f811dd201240d280db040a1cc424792db1f16126404b50698082419e06d8d68a0cb26847bb5063a3d241863368512a0bf145406680c900da019c2c78f8ca0bb01b403586970c01103e22b840ea0b70d9c3ce50438dd63ad280dc027002e10b406680bb0a7e137a7c9c2a123413da637286a29e3b01b4034866d0cc214a23d5c7ab0ebe0d52780c0e105d61e1473986eb25553bfe11286329c97392c91e4efb85e24b4a401c8031b4d3be62bb842c9def064c78e49418176005c75586ba92474c440ab4603a5d6481a290c027002e19e433b8430863f0c7c30180670a42167c0b88f6e828f051c1f1440f881e248c20589408a430c7c301852108b601b42cf8ef68a430c7c301859f0a4205c40b590dc9def05c48b3452188ae169c2d4853f0a4205c48b0452181be01d40138017086210b433b849709561aec0b891fb216e3bdc7fc431f8a42233c4c7831f1df2261421f860b0d02256c34e87f106863bfc22d85311df53bfe2908ef9130a233c4c7860b0c06019c0b88f709df7142c49f4ef98c06148418f8efb119e019c77c81711dfb3dc422c8f689df3263c22b806702e2143c7b88ef90a9d3bee467845700da009c00b817122be143c2a7929f08610c7e77d8603063e01b40b8915e9df7180c03680671f253be63058ef8863f233c301845700da019c77d81710a9e05ac18f8f6a9df7143c30147ff8fe2) (ReplayFast.packedGroup 6 0x33405d806b00ce01740e582cb01620b4c0ec82db09be125c25282f51e923d7c77382eb01c6069483592db05490bd622b80cd0176137c252849703b203dc033805d07d2012422c82f5016a02bc15292db20ca3bba17ac0cd0176137c25280671dde033405d84df092e01ac033805d04d63d3a16dc17705a6164c2cf82f507d2012416d81d900ce125c25283e3015e0f4a1f1c06b00ce01741f18f4304d63b8a1f1c1d900ce038c1e9cd771dd90bd60338f8485b70334013848e85a7019c795845907a502c616680750596072c04c8177063e03dc035806700ba02c416984b305b63d247958f5f1eea0bac0ec80e31d7d0b6e03384591e6611640338f6508b201ac0338f4f01c6076407b806700ba0bac94883671ef90b4e03382da81630b3403a82cb039602640bb831f01ee032c035806700ba00940588f2f1e9a3e0c7b181d907d2012407182eb054a4b6c369916104423d6479e82af056e0b4c6ec8eea8163026417a80b0879707640718e7285eb0f2c17a40b1859a0fb4259809905b201d41658177063e115c06680bb00ce02c41f184df092e12bc203857f0ae215ec0248459250649d44168503081a20f41e988cf03b201d418f80f708ae01ac033805d0a9e213428a929f0d46052c42187ef0e2a1a0496d86d320ca26c476f43e385b2169c2d4853f07c61aea203c06b00ce01747a48f2b04d63b9a1f1c0670cee35f4257840e8163019c1f18457019a02ec26f84ad01610f4e0338f328163032c064806701621aec1e983b487c7167c6c38ef685b3032c064901e859703340338027010e0b2c98f83e285970b6404380670596129416dcf8308b23e42165c2cb08ae033405d806709be203c29f8ef7102210246be42d98102019c77384591ddd0b2e0418081010a032c0648067004600941658edb1dc20abc1cd81928597020c04380bb00ce005c16d8eab094a3c7a152c71526d210ec0a541cb80ea0264166831f00ce19147c4806b00da17fc1c0806701ee01ac02e832705120dd42eb81cb1e9e3e1c79f85e507d2012411088150e9249320e5c06708b226644408f3a8163362c22c8d7c80eb02640bb82cd08ae01d422d845d054a02c416790e881630a94166845d013205dc03590cf054a0b3418f803b013203dc0e5845d02ee01747ea80d901620a2486441cb854a02640bb82cd063e072c06c80e11f95072e0bb81cb08ba435a0e5c45d03960bac379928b062e3f5415b80f703961bac9278dc508ba009415d90e5055a434a152c2cd08ba116c18f8457019a02ec15285a709be125c25484ad0fb90a96166845d08b60c7c03a8457019a032c05d805d004a0a94165840709be125c2ba82cf094a1f9c32286471d6e463c8c986bb09660fb42f282f90c720b6430f82af22811f9e22b82cf22a11f7606f9007034a4a8a2bac0df00761f7422b80cd0176137c24b805d08ba03dc064879f0a2a10dc21d826b0b1e4052203c1d901be00ec01380170b26167c29f8407232210b424b8d772029101e03a9191059f14842ba42a581be0b3422e845b063e00ec03a845700d60a942cf853f059e39642ba911a859f167c035911b0b3e164c0ec831f08ae01ac0138017085a125c6bb8fde854b076406f803b01ee033405d806b00ba137c24b82cf080e128421c8fe1224e41946b484b307da1bec37b86fd252e1b543c187850e061de41a0848309020a94940459d896e12cc89444398102021c7ee440780d64472167c0cd0176137c03584ab22390b2e0ec80df01ee072c17586eb2612493c944879f087e10ec6f640b18102088405883ab086e39da058c221010203641d586eb249e4a24367814b087202c40ab4099859a019c04c84071df9026618f806700d2101c78580f700d63d146ba8719059a115c02e85751dca01041678497094212a47b684b307da09ac79380990e2a16740ee8f1b1df24a9a04cc08100d6019c7a280cb00ba009496d86d322c208847a98f37055e0adc165809901ba3d722cec40700ce017418f806b1e8a01a478584570e3235d42ba8ee5059e125c16684a11eda12cc1f6826b1e4e03dc06680c9029614547538f6e84d7010404080f703b2419406d86fb0dee4a5c36a878504d605222bbd29702950b3e22b80cd0176137c2d582ce8aeb033405d80170956137c75586c90aea1aea203c2cd08ae033405d806d08ba101c06c80df22be3fec86f84ab0b56137a203c31f00763ad4166845d063e00ec22b80cd019602ec036806b00d2017401286ed25b6457c8879087059e16ac07b84df092e1284255916f1ff60fb404c9161056e0abc89a43f3a2e645b430f9132859f019c18f811500d205ea166c06d059e0fcc8af82cf063e01b41f982cd0076115c06680c90176008c2d584df092e12ac7fa80d91d6a1bb496d8097033a068c0c990b487e705dc16643db88be3aba166c2cf063e01b416690db07e64354203859d05b215dc0368e2900ce0f6c22b80cd01763bdc26f457780da15da2cec06d0176005c05385778aee43b2203c06d00d241d407b806b219a00ec22b805d004e005c7e8808101b216743f386fb012e125c14490c70756088437686d324d6101c09090e70a0210b23f3c06d1fa203643f3459d80da06742ce8fc28f770784747459d804603240c943f3863e01b416682cf0192008c1f9819d21420c7c16782cd00da0fcc0ce806b219a))) (q (q (ReplayFast.packedGroup 6 0x23cc3504f0b825a00d2784d2330d453c1e26693189e0b165c8f5869c9c6f15ec2128e369beb19fc6fa484587262112781c1ff1dfb0e84742491f80ea247a46ec07511b9246e03a891a832f060c0cb4ef9805e00c415a80d326313a7606780d11d393bc60f683ba9ddf05f47034eed89ca3bae050839b1d8738cc3514b9f9d862e7a27cc4f900693b9e9b286a09dcb188c6924ee38ca20d3a770c32705c93b7e34583a90d7d3b76342869e9db7082c06a4e338afe1fc43fc83430eee38ca76cc80b0d79251e2d88681128d08de11b8d669d7f06bc9198da69d5f100c1fb91e89d5708ec11685d49d3b0ad4019931891f30ce447c92069d03482c35f4e77883a47120cac40523d104360f5810d032938a635087ed8fe21d641a187ec9c2f209c2834e0f868a1a8a706c6e3240d37fe2d98dfe9c1707fc0d647ab8f56141a6ffc6930bf523ce47987f09bfb13ec3394ded82aa14a26f5c623143135a62718d689bd3188c6294de78c462e2a6afc4e31abd376601280cb0569211633a88449b9f381c11b93369b1f10fc2f346218b6218c43104d77881a47926b4c11d1abf1a0c923477d8efa48b269acc071a6a29d23ffc7ff234934d60ff8e8499cb109c13185d2991b078c06a4ba98cfe37da4d0c60b1a6926661d292f8911f01d4447496184ae175a4a4c2570ba9250608e890c905301d4414490d8f56142a452c075121922060ff81a690ef188c61d48438c46321a41ec4670bfd2056672862319cd20465c58623171d203e9a886be8fdb488c28347e98c462cfa3f3c68b1371047e06d811e8fbb3fbc7eb419b85ee066a1f1c68307c51f1e07c905e81df0c0407747b383d23a9a3d8c0e30f651ea625987b08f2f00e43d442d383de0b4a3bcc39912911d2602090648e3f1b2c4b0447f8d2a11fa37fc39111491b961868e808dbf0ea490a46ab83d2363a323c0610ef118e606c87968aeb020c35380871c1e478470680851bfe4d9c6fe871f1c2e199c32f85748c2b032c06480270d4e033498c901e8c0b0e5c7df45bb8c5a467a24ac1ef092916a60288ba88b3b179420745838106021470345758bca18141b94521898e147c37f451d8dca46a2281c693206d10ee9a28001001a160a21bc0e1081d10be9368072830f0ae40c3440f9b9e1b7a203c2252485015e02b814287c7138c28e43d58d1a1a0c3448d5487a72d3463c811d14550de6938814e867b13c42b2431f8b7600d217ac3f51ac50b6611986aa85a7130c2af858c85a31b14167c3790ad50b362bc839b1ca902c6115827a81331794925407580d2019c03a8099059a02c416781771e090b3e22e806902ee41da058c0b105a601d4166831f022a115c0fc82d108b6117416c82f5059e0b6c19e806900ce0f54036806b0d76190c7db907f212a17fc0d285e510850cf603484a921190b3e22b845b08ba01a403383d5059e423217ac45705ab033405d84de85a30b4c22b80cd0176137c18f807500d2019c16a8ed9034a07e405882cd022a0b6c17a84a905a10bd6033806900d63c1c6af83d500da1aec3218f150bfe178c42142db8afe074a16ac075059a019c03483d508ae0b3c168c2d11e1902c603a82cd00d2019c058845b05a3116478a40b181320b4c0bb806900ce01d41ea82cd063e115c06680cb017601ac02e802505a23c1c78280b11e1a137c167849709423b64788804109660fb483286f70f0612042a892831e061f1c17882b51e110b4622e806902ee0b5483b845700d2019c1ea82cf019a02ec26f849708ba00ec06f82d11f6d0b56034908c85a701d416682d505a50b6603485211bcd0b5622e859f00d2424a169c59f00d2019c03a8f128163032c0348067004a02140408f0901623b62165c57b0a250a96272850484d7139433441cba45e1af208fc0411aed02c616a82ae80eb0c7c04c82cd00ea02c40e5845705b205dc08f8027002e10c429f853104d60b6c217849701ee0334064806700ba0b3c7758edd010e12cc1f682cb03b23b8c07182eb054a4e8477682d309010b6e0358067059e3b7a135c01708ae009c21784970862140407b806b00ce010413590671e4509ae00b8457004e10bc24b80cd0192019c02e826b0b1e3cc208fc2db05b2115c290840502ee019c02e901b092e12a4211811f0c8a366c17a826b1e5e3ccc79a84b307da178c17c861485eb01ac03685ff092e01040338f231e9a3d3c2ce8f51034a41941f685df10861bdc1cd878310ee189c241411f8082020407b806b00ce017417a8f231e863d340ec81a501b6419425983ed1ad21bec37b86fd0e221b543c187850e06047c19e848105d24a0217ac0410122115c033805d04d63c947978e9d05d612cc1f682f503ba07847988f171e52167c467854f0a2a0f4c3c484470bc63cca1e9c02325b6025c0ce8e9485eb017413580410122020407b806700464a44152836725b63ca404b819d1d2a49d2135c041010203dc0ec80db04d6419216dc2d902ee03dc22b80cd019201ac033805d059e406c7758edd1dbe125c04384b307da07641658ee301c60bac1e582a50a2a4e8477684810b3e0b4e2a8858885970fb425984572036125c033806b059e3b7c06580251dde19142f18ef105f218e430f82b51dc1072e22b81cb016109ae37d92db252e0a940a580b5086e09aa0e5c4a1203502c603a809902ee0c7c07b82cd08ae) (ReplayFast.packedGroup 6 0x73c0e9808b24ee041c986805900864cbe1fb8034a65b03dc0a5532b97ee0a945f05277806600bc353876724ee034498fd31f00850fce1f98ba0a6532e1c58192f11a5d4c961d283f318d11b8e371834ea647135470450f3a1e615a298bc30f0c814b8e263844e963b4b8c58e52f3a5e62bba731c68b1cc53c761d08c129bdb19843368ded1e394c4e1d283c6a61f482c99b53058462137a78ec2311e3a00d2981c57309fe063c92192ffa28215a2921c57325021594247818f0461340e9218d0319c14bee0c68564a5eb12e424852d3a5a61922979cc3d19f62dbc978c2a1046d4bbe35087ef23561af415b90d4a5970e9496552ed87420a8460852e996e20a945c452e789e24a02972c0bf017a0eea971c2a11aad4b862ea866f06b54b7e2ea866f0b6a16dc1b092dd825600d296cc347069200d23f1c0550fc54b462c384f125a14b4e25f84dea26712f426f50b7a26642dc1c2915aa32319fc8c852d18b0e15cc2b4818d259f12f42c746c38d7a1b0c34383a518c94b3633f81ca9e03018c78052c99d564b22965c3ad17714b266ca82b4a58f0e94360935107194b0e8e08361068e00d27a7cf4f16854af60c580d48417062c092820b039148ae273922a9cab15e472a52bb841607da95ccdcf17494ade0988362a56b0e941c4443b80ca10ea959c3ad17554ac63b28808a55f04240858672a55715f40bb81d2a54707a42c74edb841e3b6a94fc1cf02d60742947c57f095d4a062b98562846f4cdc1d28236a4f70eb48ad5275a042369a939cc1b18aa310c21f9166a2c32cf45998b3b166a458459b526d89fe159268bc6811a2d496673781cca4970fd4228524986de38f2923d22306b548be344922f0d792b8e2728ae2a48713942738cd8a4671834599431f8b720c7a918c4170a2548be1c1851aa4531b2c9a34df5853e37d440452238492096401a521186f638f28fdc62718b947ae58886271a95477e31586231631403e342900ea35f1eb43f747f38d12139c3f986c095232a443138b96a00f401c6a6479586721a443ca519f8c9615528ccc6df24163dba8cace4106a1464e2618588900301b44005153a2a6485a8c8d1af0d41463e06884dea31b0dd43bc5173950a189c5a8516f827609941b0516da42247928b0c40922bf484415251538f721e9415251518ae638528a7c3810ad5450e3438c84a283130c247513f88124792893d1270c5a1894556512797a643363138a9e9ec747b43504aed9ec618b43128aec9ec732a43138ad0998f331c7b140e7839a074407380a6a18f0074019842c84d709ac86686250c4e2b52849d0c72125449612e85d6a24710642e9511d8d0a1a045ee511b883a47a2806d00d1a5d44663b0826906721a141b450f38986163a42fc91b00ea189c42f4e458cfe1a143408c0c8da315f409986d11d7207423adce450eb543b609985129e3b03242c68f1c973f369c5cf50e9811602240e850e78d0a1a0c5d64f079e0e12ba872c4b92631436e17e82aea1af0fdc24750d5a1aa18943138ae0a1ab2c6c3168cd4a1a709fc2b54f6b9c8a46727b2cf651ed5433e933929ca19b2c043168cbaa16b138432890b4a19316dc2d99248a18f189c3128ad6899318042fe84c9089942fe20f91c4a17b0a042ff50b5a452144a857c23d25d942ae0be8558a14b1dec1e450a18cfe1a146084f099e120d5284ac62f0c91424e661862d161142463158abca11b16dc8f4508b87520a7a841c627153141fe0999062a0f738ec35050758b6e092c2ea48f38d4208f447950718d2e19ca835c5311a1d419e3128bce99631894658506586fa0cc41494ae389ce2b8a82fd1ed1b4d3e1e1898f86a0733d6450c4d0389c6340a80fc40d0a09406e02d8430a02b18c434386bca01f0ce43f29230a01b189c5814e0d83fe3832804c62b16353ed63118fb4a00f189c5894dc39b86142a802c43f0c164014350490d847a101448650058fee1c8c2f34fbf8c463efa7fac3390d1e1b626c7c5b10c62363a7f8cc3b1fdf189c55a4e498bae17542138e489fcf3f9c7f7862b19dd3fbe3138fe795d2188c5764fe1a4ce1b7a7eec9cf0c4e28ba7edcd570c4e2c7270bc4e31c2e481a7ebca990c4e2e8a7e8ca830c4e2d0a4ebc9d70c463f424ebc9d714e13f561208f1b9e3646927e8c62b13b53f2e19c93389f7f189c55c4fb78c46275e31389d6835b02440d64fb58c4e2c427c8cf591f133e1454a862b172d3e1e0fc83c89e9f3d3c5a34f858c46189c5484a35946a18945254a899512189c5b64f838c4a27427c0c2411edf0ce41a74f658c4a189c56f4cc78c4e189454344c5898a035256ecf65198e18ac3148adc998f2c3c3168cc69edb18b451f4f6b963218b46694f658c4a188c3138ad89ec72a543168b5e9ec3014c0524f3786723cda7afc6251845329e3128623194d3d7618982dc9eb30474714c64d1c513d4e00f80a49e470c9c7914f4f8c622d02706c3a91c1932fe3128623197d3ca67948a709e5b3cb462e4f498c4a188c6644f438c4a188c6154f3f8e76142a4f2c62513c93cf63128b569e7704743268f0c9e6f08f41a74f359d5e123a799c4b9091d3cc65ae8625172d3cbe3148ca89e5b18a46174f2b8c52334a794c629147d3c9e3128c2a9e4b0ff4260848e9477188c3128a3a9e47095c16e4f1f80ea244a78dc33906893c5e1bd82929e1b)) (q (ReplayFast.packedGroup 6 0x41d415982170afe1754188808b011e030c7e9823d080a08bc213811510ae3c341aa867f0eba3cfc4ab4427818e030c2c680c50776022404581c902ee42da188c017049641d420c80350baa085c33b8311084e13fc0c784a789423792213c54f0d6608f420284270956049410581c9099a135c06a817702ea0c8414c830d0c91109e27d86ad0d6605f40c5810f0ce6133426b867d0d2e03541908649084e18bc96692f30d86454c9944311802e092c83a8419006a04942bf831109fe063c6f284a703a10c46188854e87e7198c33281128623005c12590750832175410b8677269600d427d8125047a1014159857f076e010c35d831109561334321820b03a2074c2c6817d021e07e4339867d084e0fcc35087f10ff61e04989934287e70fcc93d43118afe0edc02186bb024a0a2413f84ab0afe074c266864306223b6a213d2e916390b5621191e88497109c89242178afe19dc1ca86cb23761aec8f484ab0422185200bc677002e0e6c12b83271e46175417286670136395496440e581ca029a10ac5b5083647a2107c2a11acd06c62eb85d50b6a10b200bd075002e06c4125820f238a106c10a86c90c9218f431f84dd26463cd410b422f938e22bc442890325e226fa10bc50d0a1e167c2d592430392409404592832579085600b820f238a106c2d9824b20ea143410b863d1e6a08540ae9303248600d482e92d0842b083c10b863d1e6a18fc31791c5002e143c2868677036215f410a904d047a106c2d9824b20ea134435986ad25a60b5470487d3017200d411781c889a316cc2be867726e2039c778804322c208be08786730cfa3d9497790d50d424a349874217841e471400b850f0cee06c42be821520ea0acc826823d083616cc12586490d521acc16a8e0901ce074c0be92e503f203c43e9913309724aac368867d042e449c3714217a1aa1a843f8928d2685083e0d8820f0d92005c33b857d042e19243178f6521aa46441d2908c841f06c483a820f0d664cd2107c677002e15f40d8937110be4cd4354824b2346083c2eb91e90a2619bc330812d045d083e0d88017083636e433b857d042e4cd4354824b1c12143c0e981f902ea14c4955820f05320a6c982806b0ba24c0c368867d09a23d921f9c99907e513462c390d50d421fe43bb928d0b31092e2149124842f0e543658e65042a085c268931707c106c66ea91c5002e143c2869203209a0a2413e828b04960ccc75c8429083616cc99f83312572132433283b725ce06c40b1811304621ecc85b52e7839239bc0bd52b98a62005a901cdd5209a0a2c1448719002e15f49865127a64a456a846d27326b540962d5859f03924b9c04591609bab005c29f80170afa41fc00b850d066619dc00b83311baa092c14582890e321744298869922660edc99f86730696043c85b46d1a6e21b4401a91a32405375619883210baa16dc13d83330bae3ae400b8313026606d40e4817d21aa3d9491087fb0f024d5491087f10ed649cc9a241b582ee05d414b40178cee0fe400b908d224a47142eb91e90b6a06d433390250cc219bc11e8dd50d92192431784d12646190406280cb045e084c09281c902fa43547b2922123221fc49a183a9224d40961ca86cb1caa4cd2810d2870dd906d600b91250666029c2eb828905160cc48f485b50cce08f484682b307f219dc1db8dd51caa40840da859f216d408610981c902f614d47374dd5a656408498192431baa08c401a80c30b1d37562b99024963b2c7495c425d8bea19ca00bc677267a1b2412e87e30af23754356864923c60fe400b8059085a00cc2da834b0ce64dec2fa928182e205bc14c4017a67a1f8c10984dd002e478c20281c926ea033c3b3859f25014dd6109937726e9005e00b802708594dde0e4808b26ee072212ed33d23c60fe433b937904ba1744125828b04fa10b44d6834b028e0fd4339937b0c8a17fa9bdc5350d314de61998eb906424cf420286770baa199c33786611b76006400b8059042607249bb9375a6ea43529bbc18d09a203529bacf65244209ae3f8826b15d94cf686a8f6524421fe43ea9092842b0e5436592d3017a0854075933ca04343547b2928d20414dce25c84dea657223c48f80751e3622ea974c6a10fe20d0c9748f1b26551b8e6098c6d174a0cec1d086e2a6e315f409990e8a6db16dc12785d4a6d74d9c9b285fc9d573aac15a53658c7e0ad2986c6771b354096812930300693c7678e8c6c9b2b02fc6ca4dd58d92084c72a8dd5039e4cf43538125261a03442488042a6c316dc2ea535f82aa044a8b0c767019200d2810d1611a2f408491043d587aa345a740c2e305ca0c7415a47cb874a3a0499b45818b021f2a9adcabd264f189455943d9a64e0f629abc2b907894d4e20d84f30a254a3691087ef23564a329a0c2b91acd49ce3168627185d16662cc9272a61f1fc43ac93409bfb1a5c6fe46c3968a4c3c361527ba4f62ee23eec7dd225a3f9416190f4a65f023c997528187f24a046f6c4b91e6914a633686610b6e14a40a28deca69b1acc324534b9d5e43929a3c3a507154d169988a9a9fa73f4c9678566a5cb4b946ca8ef0a6871dac3ac9331266e2c7a9a0d337150549b60c7926ca67f0bf4158533d8d764d5c0e753398302159a8c7c0bd231d4cd6969879b8f361922999c05b23d108b611682b2a61b07b43b346158c2a) (q (ReplayFast.packedGroup 6 0x3f3a7e0cfc1034a427a7ddcfa9206a068481448eb875a23aa79fc9a5110a0904457443d80ca10f43c240958072025279ac0fd02951d4e07e81888407076410143158ea60c5278fc1db20dd3c5e23182f49e270fb425984429de312e486b438b867e0e2a76cc1ef0325371604280831f751f6e019803106961f6a570d10906ce455a2e5cae10bc643ec2e5917695c343c42e59112802713041fe8184801b0034009863295b333f429f8d4095af0e4c19282dc95a30e4c559c37b2451218e09c83628bbb177456f8dc515a61a0c4318a8715662b04306860b15b22b5c56d4ab38bba2b7c4318a8700fa2b84559833106f60a6c11e8ad095c3371456985dd15be46a454f87ef2356422c570451d8a3a4792768c5c91e353a6e10883952421371629c8863150e177456f8ac10c1a2b643058adb15c219fc56bd04d047a3f2c54f4ad19e362a7a2eec3810bba151456845dd8bba152c56b45dd8d8a15ac34a8ad309c6218c5438a9f06721a4c56d867d15c2153456087f50faa177476c486390c62b7c362886315be36a456c83770ad61a4c56d86090a9a2b026d4c37704b637141ad86b31b5217526e2c66f0ba9218e54f886315b6181c3058ad91582096c8e685d5080a107c3378dc515a10fee1ba83fa9b8b46943f883430a1604541ba835e90c72a7c1188ad90c1a2b044318ab315c20ea46fa853915a5219696c8035024e0d72431c86310ca0e4419887cf06de48a40f38dc50c7e0efa6e2c4db099e035418585ff08d20a621fdc25b20ea47342ea835f07f6016409380349b7319b42b28569080645024e2ced10d8126c63539150891b130c2464995847a263e19886cb209a192425f8641061a3c5a4c4c37d0a061154149498587260cac36583e093034a84910443785d610da0e1c68b213648520e0c1c3038125be02f8e9a92cf00ec07c819f01be0624810807292b703b403381f524c924fe046830501a90f5e25983ed08810f361eb83cd0d7523b63a48ddb0c8d213623980ed0b3e44ca40bc0eb09721294052801f09191f16476877a867b15bc19e47af81c201ca28dce3b235103363418e52802b046400a80cd09d747b48d4442f81be191c01d842e819b00544b3811900bb47b49104015802a233c4b14015819a03242c7811909d6233c45588d502e2045402e89c5002a25bc28d8367127d13ae08c84eb119e2714344837b130223fa28dc4e30d1201b4035806900ce146c9178f1320fa423c3d784b70bca037c1a18dd323c913ae06680c90b1e0464034806702f607e446788ab002a01764ad894e802b2714344881700ba138c2cb87c30f8a0d0c3c591e5245a146c28c8049109a13ac47f89850a2e1a242cb87c30f820d0c8d589b123ca0a7c1f480151b8926164e280cb019201ac46a83bd2059260646a83a924d1256e2a1891e89d703dc275851a922714e446e463d896e088431e48ed8ed6227a463c11d240d227e19d838a90df138c28c484d80d2019c08a811d02f60844426420381be080c985807290270dec40946d99c7648f208cc0751226046429c895a823301ac033811910de227a08cc6d9130a046428a8ef1131e0334064806d00d617fc31788c7132a163c19c88ed06ce4642476c93f06f623b476f92b123cd24fe035910c8db33bc44c788c70db2260444f833900ea244c49f894713112606035806710df0dd414b825b04a62604315886e8db33bc44c7806b00ce181c4c086d9113e096c1ba82968db3231c778898f0c16244c3038981127e145434183390d421fc43f783431b7216b436c493f89c6150c49f4f15847a3c22409c06b00ce0cc414c436d86761b6208cc11906da3bc44c786830d421fbc3d680751226150c49f83e30bc62614463806b00da17fc317899507e30eb48c8411980ea244c1b68ef1131e1a0c34e87ef0f5a150c49f84e307c6231c78a80751226150c49f8ef1131e1a743f7881300d20174843837502ee05c44d8889f20ee407480780df007604641f8926e9e2b01a40338f1486db01ac03490791de2263c3418375118e0db444f46e78ade1aea1b6c3390dce0db2778c54d1e3d395619f83a106d1389e365832b0c91375605282e49b73256c8f48405083e479449f4b1da0c2174a4abc239056923d6050928e918b0e6495b47cf87224922371c39922dd16062b685808da3018494846c383ae484a31ec5e50f9e026230ac1d926590b263a086f11d6a00140ab42c7858e0b2485245d1864e094c14d45998b721132294c39711e9143608e81ae89f70e5c35d44dd81e24c82268d1f7035d122629f8bde884f389c34f4311a32a4c4a118c5b32369005e00b81558732096c97085d50cde05c41b04017802e0554117c39b0142095c7704155802e13540aa42178112023c257420b8116023c2b44155802e15fc0aa842320fd055642f8017049615fc83a820b23d219b4333866f0b6a085c0aa80350462022c04780c30302231210bc20b23d216d4337866d20ea005c125857f1e0e022401a8125045e47a4125818b0a9e16d48e284cd1b721634294420b802e092c83a8419042e19b4337820b02aa4cbc01a808b1bc905562bf812524da063c089856902aa054c244858e8417085c00b84190496082c01480c3018e4324188420b802e085c2e884191c9216cc12584ab099a472c10583118b1a14a42a7422f822605542a74217802e) (ReplayFast.packedGroup 6 0x1fa299c39b066d118e19383779f7216ec2ee415b8d963982063cfcf0dbd01fe1938266804301fc01080c7005a118c1bb807f0042056c49880c7005a18a44d2841f238a14b40c2415b80fe0084063802d02b6118e298844c82b715ec231821680ff0ddc4df807f0a66151c2b8815a8a8f1a9c06380c3011e022c99c4533937e264c06380c312f616340ad895309ca023c045853310a2151c0c1861d2185151e428808d0116060c85845338afe11fe10b840524b50dde063802d0042153429d844c857f0afc15d903c80ff0084063802d00fe14cc2a3844c80ff135403f42a3864e19220adc625126101fe4988625137d008603f8ecd0042056c481837711ed056e010807f0782172c1bb8375018a01fc010802b04f6056c037829704b6094c1514377818a030c1da802b04f6031c1bb897f0d8a15ac34a847f0b2219048c345cb818a030c03f83c1076a0084015827b02b601bc4da88d106ee0e8414b85cb04a621ec15089ae804301fc01083772255172e044808d0fb900862ed807f02b6022404688d70c2617fc3558769004222142e58903074226fc15087dd9fca00e406c808f011a44e46ef91368ed3022404682530a520a0c16f46ab8cca19bc2fd461380fe0224046883111ae008444289030c5e26fc4e382a120fa4d4476f42a390d62212107c0390c26409438486f480ff056c03f91291206083c46b8327110a26341898768841f056c03f9129041e1ae445788d712060314061808f011200a400c808d01160ed41d082a305be0e6c11e885125f2060c4bd815d0ace254c0a186ab023a3b1c81842a3874222bc44287dd047a3dbc4df875705424bdc8d0420f82b601fc894890311ae22bc06280c3066e22141da83a10fba08f47b78757137e4bdc107407f870201fc89480c50186022c1de82a3121222e41d690b2854744a40a2806f10ba1a4c151485da252031406183bd00fe01bc063808d0056022c13d8299052e0c4c11e88a7064e190442e88b3074a3cfa459d0b90bc642a2453c8a7116626ea03fd12900de0e0403f8909018a030c1dd80c7028a22e415183ad117901fe06280c322520e041dd806f018e01fc1d28145054622f634a847f0b22456a459c8d1074a3582151c0c3017202240148019011615ac2a585450d621acc94f821d24f901fe1c09129018a030c1dd805f011e022403f808d028a236c1d0915922ae42048978ff308ba12cc1f681dd01fa036401c926f054625ba188c33b0621217642e85e10bbe43fa42ed1450bc644020adc15b10ba22cc45e828b209922f61988f8f209a0a2446f88d712063e2c4e348b39e22172c0ad885d1386031c0628641116622f46ff4f11864e21724e1c28b051e0cc42ea8661244e031406183b5005609ec46b8903136a0e8481648eb9f863eea42ec85d02b6211c2e5485d90ba056a459c0c5018e1904015827b11663d2a46fc6c5110d22f678889af1167178c78c48878b661a4c30090d3209921b614a904d04f5217642e886c8fbb022404687dc90bb21743628887074a22cc23f914e91673d6c1c0915a910f236c4598847110d22ce1d089c30112023415091a11fca44b43b682c323ea43d47b7825b1165217645e88fd108e217245ec089011a3ef4010486d937e21b4423c089011a43da0adcf2102b63d5a2e5c0c5018600841da415b8d8a031c06280c3011200b400c802b01160e0403e856b02ea1a4c0b2816f0a8a07241df827b0c8210c489486490516056c2e58847137623ac46845cb8c12172c45e83a111bd056e044808b039223340ad884088ff023c045866308fe15b42b44f41818a031c3204f19818a00ac13d80c3011a022c7a08f19077e0e147a34f11828a0314015827b018e02343208f111e9a3d442f188d1075a26ea7a8cf410c3e3d427a6cf550c3e3dfa788c0c5005609ec0478f791e223d347e5836711a141860d082049e433c847c7c0c501860efa79cc51502b13c8679c8f8f1e413d6e06380c30b1a14cc2c84f21a0c202340458f21070a3d6a830cf7b1f1f167c04780c7005a4c7c06180b9011606042c6858f0ae214dc26f4f3fa5da221a79ccf8f138e235c1bd890307520dd44578f39047a466279cc375011a022479c8f3f064e0b7a7c7c9c711ae3e2c89489029f170ea47b34f57937e188c4d24f4b9f1e17847a54dff811a3d5c0478f8b1f1e187c4df8dff135d231612988c49db315ec21190611cb937666ec939a8ac700c427e8de51db2158a20bc417091612ba127c5b7049e39728b0c39704a60b728a9c3a50f8a4c4a31cd35d0c714546046808905c20082894c88b0041449e2af91d0844f0884113834ea23f1a149758f6e890b12141eb4c7798ee04745145113890a01da87dc4ab1bc5109e3428426a1e319dc33c87e0a1af18fc26e50c98c7e1922843d10f210e0d9c8ae50b786de48a27aec3a123420f1414e8f5c9b7f19e41cd8dbea14b147c23d509f84c24132373c07d05290c5618a83aa81cb19e435386e68097012c072509b80a6382283fd1e509c647e283ec3ad067e0e2283bc4a500a23822837c57d0a254176046830909b940b68ab85e3220940a617b827298cf319c1d68bb48b3b12dc2ce502581b201ca810c3090569407625d84528ed346841d087689fa746ac8ff919f0d793f3e92f91b29f973f2c88f85df22513f2e2f185e1232d3f067e081a3033e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e7c49e897a900b3e941b388051f3907960f2897f015e02cc258846b0bb623447ca85ef01ea00c49cb8457089a14540a591d905923e742fb898d1f6125fe01884b101ea02cc4688f950dd6493c0a585151b6d09b64688f95004600a40cd826c88d700c425d8467089d09b66b580f31f4a4c541b38f9c830b12ec0188185089a147c7d64185830a4764378846b1dae09b47ce89af1f4211944bf8fa6935f00a40cd8d2884db11ac76b818523b21bc438d926108ae17bc13689af1f4109b63d7800504d906164688f950062066c6c98d9113763e944e180b303b207747d68f991f2e05d408781111dae147c0c285ed01e23ec4007c00f1f5d270e4688f9501ea05224ddc8d11f2a03d40f08148935f23447ca80f5006226bc17f830105fa3e747d28f9f08ce113422785150bb648749388406935f00a4389c19b0e25267e1418f9c92ff375c7d7496f927a179494a896e8bf3008c014819b01ae4c822f8c5f10bf219ca4a6c19b02963eb428a894c928b03b476b845d272d23c6011802901da1b5a2f7c8f10bde3ec417789928bdf12fc1738023005200bc0cd80d5056a25147cf425d8bde0972478cf9d05e23e7c173802f05691766181932086f30d9c1bc9028851f498420341e5923a3b5a0cdc1e51f42066c1478ed683cb25fc0cd8ed711e20c4c0bc829283c700fc904419b9f5e25fc7ce89af01be3e640f281e303ce3e547cb8fa506ce17640cd871b23b2001493086f1133e176c81449b789423c924d7cfad12fe3e740ea81f303ea3e547478fa49353119c70e493d81c6038449e8f98934b0bbc18d499f80ee117c22e8fa723963ea22ecc1e503c617647ca498d896e12d47d48fad1f56119c852497f931a20144bf8f9903d23eb24c9c2831f4126360fa8fac8bb31b747cb43159dae3e941e182ed01be235c7cd8315056e0ae42ec8f9e92ff3b5c06f8fa505063e843d8875111ae4c241d58f9a85070a0c7d147178c6613063c280052085003e036802101aa39f4173830b06023e7c7ce8fa1044a003c0ab80e10e8a1c5c6b7861f09823eaa4a9c1f512a5251617480f31f4102b60358021015a176c22a8f9f05d23e84079894483e307c40ac40ad815a377c01e8970900b0a1c7d1427588ae117c22783f51f4d003e01085e30bc23ea44028fb080130784030836700124b149809311001e09d2004c009001626da4bdc085044a494a4bbc2e9126108262c9820892e749e47d247eb85d20ae43f5831492e33e8c13f8f9a92df23c47cd496b801e055a0c9c19d0325256e0ed82ed0f0905860b08fa292a712fc4a6c59f0b1d251639c8fac9207240c7d6428f851e3e8a49ec1751dad24c615c8316925b021477f49279cd23e5a48ec1791f4524467d3890989423bc2481c4b31f56023c4ad48f789423e9a031c2eb00c618cc952821f044a0adc1568f9e8983130403685e11cfa3e7c1128efb12e64a2415c86eb1f363c942508fa71bae3b5c478c28d1f45237e0368faf004218fc6ee48db91a23e5246bc27f1f4523460b38fa2917b17941f484b7088d22e672d889e91670b5c3f141d38736026c0e9449f8266127a457c32722c122a61d28c5e913b21d444e862b1145229e63383a11819228e60383a118c122763158885874a0eb45d9487b874a319a43ad2fd10d70e941d08aae90d302c414d4861a5963c7242ecc3d143e04745a248578c522b7a423c57325f521061f48e70907301640a145918b220b8a418c1ed0225208e0a9811280ab0154878481f8b1a151c06a481b97c20e8461f476997da0e8462545bb8d12450a231c6fb0dfa4a5c381934f0db90dde2a5853b0b0d0cde019843082bb07fc91d402182ba2174010869b066e005c1bb85cb08c6182c411904d047a096c42b85bb10363cec43445bb9daa189c79d894c88c72184313891c866f05742698337108e0dda19bc4d308c509be09f826e82bb00840ae860d066e188c48e433782ba134c3148623125905760ae8089011a1da4451881f11e216ec193833705be0e6c11e8841030626644d4481f911616ea3b4c6130b7721d4313899e84df0e642be90e882bb0574309826e8a6704c4874426f86ee0084435883082bb09bc43d815d0a66022c00c8029028615cc04481cf073620e2299c019005209bc0ae8143022a008444e85bb047a0d543ae873b0ed214cc8e289710c16244412b84d306ed14ce00c802b04ce16442994769927a0454202850a8b770064014826f02ba050c2dd8ec482bb057440f876890f705ac137483990d60dda137c26f107221ac4428377018602e4445821d073621ea442c08f011615b42d2856690f702240458e7a90d715c426a8546907300843b48831906225ac4bb84d31222182c4b885b312923aea418c0210c1a134c488481f8042172c269896b0c1a24423b4c9270c4a25da137c26f12ee022404581c9106220e2137c089011607243b4826f103e20c4454426f8112022c0e4826f1daa206c42ec327108d09be0ae8fc904de217430e894c90bb3d6401047698112022c0e4876904de3f2442e861d11512176418885d02ba00847ac894490bb0084306891d0c52134c49648319f92187413747dda34a47f48d0461381120234418426f811e0224045826f0c26428c0d28fc48ed32104311884a8c27023c044808b04de40aa2e5c57b0846085a2ddc089011a36122c8c0190056) (ReplayFast.packedGroup 6 0x3ec47ce8f9f0bc23bec3a2879102a23ea405783ed07d23eac7d384a10b5611b426f41519dae037c7cc81611f2a24f47d082ff1f3a0c047d2836706063ec42f082fd1f3e3bec94486eb0e824764055837902921454001807708ae117c17a8fa6815f1174738407981e61762011cf991dae01e40118fa11f4625cc05780b300d602667478f9c80f3018c0cd80790606081a031c0211f5d008e011819b00d6018c7ce40799f323b5c7d080791f3a026476b8023062902667cc8ed70336008c1df40798046066c031d05b077e3e92011c30d061e3e7482d8fa4801700c40058fa900c63e5c01184b1096609cc7d6402380c63e5c4688f950bde03d4011802903363eb404c815100f23ec40c284cb01aa03c43aa8f9907963e8203cc00b1f5201e47ce85e51f5a05440f2809911a23e542f78023005200340ec8ddd1f31054604c80791f3a002c7d488d11f2a17bc104815104423ec42f280091f4a0c1c7cf8efb0e8a1e4475188bd1f56470c7d3415181a6026403c8f9d1f5a002c7d488d11f2a03d4055893d1f4209b418182fd02a23ec47cf871b0bca0a3a110c09900f23e744688f950bde03d418783091f4a3e7c0f083671b65082604c80791f3a3eb40318f9711a23e542f780f50abe3eac043820904423ec41878fa503c20bea110c20900c63e5c7d6855f1f56154404c80791f3a002c7d488d11f2a17bc2f28009090e3e9430f83071f3d082606980991f5a23447ca80f5015624f47d0826d06060bf40a88fb11f3e1c549d083d0813301e47ce8fad00163ea40cd8515013224f40f28fa101a6167c136830305fa16247d88f9f0bca101c39e83d0813323447ca85151f5a008c014809903b23e646ee80d30f65026610480791f3a02647d2800b1f520c2c03c8f9d00c63e5c4688f9500c217bc017892d0c663e7c11082ad1cd23e6c9b182b7078249447d0409980163ea44688f9500f23e741b38099030a0a1c185c5e31f5d0a1e2f780790f923e72104cfad00c63e5c01880871f56130c10440999f5a018c7cb803101a6026404382739f5608262af9318813301e47ce88d11f2a01842f792c5262202647d883090dde3e7a04cc00b1f5217bc2f2827280f33eb414383051f3e0c347d880850bde0bfc7d0893d11a23e54030830b1f4a0784385807907a21e1439780d301ea066c04c8f99078639cc0f08515041216221e8c0631f2e002c7d485510abe1ea47d54099850e0c147cf80850bde0bfc7d0893d11a23e54030830b1f4a07843858079061a3ec40698fad00c63e5c0058fa9013214542d0831b23a23eac2a887a881330a1c17f8fa1127a23447ca830b1f4a07841828f9f010a026218dc4c3224d0a1e7d681e500c63e5c0058fa911a23e5403085ef004600a40cd8ddd097a3e6406a81d901da3b5c14385150b3e16242af8fab010e1e1437589451f5d0a1e7d680631f2e002c7d488d11f2a17bc07a8e730876021c22d8fab1f4e157c8e141e5804600a40cd80d724c906160178085056a3e7a04cc5ef013104462f2800c813303d4739400d8f1e0034223406380c602647d880230052066c18193a9013212fc7d8406391a23e540318f9d030a0d9c7d28111063506167d0811100c63e740058fa911a23e540118029033607947d281850962240c06a80f11dae1e747cc41859f4224f40c241e5822224f40318f9d030a23447ca80230052066c25880d501da03c476b905b1f31044604c8fb1061e0c24088409980c63e744688f9503ba002c7d485ef0bca12dc04c82871f4224f40f2836711e23e92143c09905fa0c04088cf9f070a3e9204cc11100163ea425b80631f3a23447ca81dd010601842f7874724c20a1c7d0896f0132130476b428791a23e540318f9d1f46002c7d484b703ba17bc04180610e8e49842f28289249a3e6a0f2c00b1f5212dc4688f9503ba17bc04180631f3a17943e44111804600a40cd80d701aa12f47d64063804600a40cd8063127a3e8417f82071f59018e03181e511a23e540ee808300163ea42f781111f623e8c1438faf1dae177c98e411180c600bc08841e580163ea401784b71f620446186827a80c705f4468800b00c605f4088830b03ca23447ca81dd00163ea407a80230052066c25f8faf01aa2514375924f1299079600588d10bf2018a088c1111f5d06164688f950106077407a85ef0da104460be800b11a2008c014819b00c60c3408884b101aa03c407980ed1f320c547d0411191a2002c0be8063061a17e42ed88d11f2a0774041800b1f5217bc7d18287263a3b5a031c3f30d5617ec3368112801723447ca80610bde364c6c8818508d6176c0f2800b1f3a17dc7d880631f2e020c0ee81110e8e4a2c38383d11f4a0a0c7d089a5075218ea1e8c46b00163e7413c831b83360efa088c46b00163e7413c80230052066c06b86d680c7043c08885f08017201476b846b0bb606144688f9500620d9c0058fa51f4602ac0ec81dd1f5a3e647cb84c707a239a47cf8efb25121bac9cb845715fd002e4688f95030a0d9c7d285ef08d6176c0f288f103363e8c0058d9d1f41002e2f7893d03ca11ac2ed892d1f3e23447ca818506ce3e94031800b01060f04493400b927a018c18d800b12461d42478c301060e3e847cf893d125920160c288d11f2a20140cd846b03ca23447ca81751f32076447885db060209e41838fa11f3a)) (q (ReplayFast.packedGroup 6 0x98435c80c104e324ac1b0426d8cf64b6498f867284bf0e945d64233a596304a115ceb10aa9088642084b70dc1082602280db03421b6c0c442078806124a0f2c2551dc1078e7b7920b1dbd074e1cb92d906c1066e21282ca83270e4471541878b72112c2fd41858d0a19fc5fb4161872e1e1a0abc08f00d60c3426241518d720f7a095c1ef2325044604082e905764a9206bc11d2472142a060c41b0852144496140bb872e0d240958786816b19ec27d40af86ea1742056c3991c4502a6150907c813315f48764079847a3972038ce77002d018e92c817a807b07d42c7403784be05041b0402781d6028a011c2572099002e1878e888013038c0c2400786ce191c9389028800b1294704801f1e65000e25280a8800300040028f9d00063e941768992800700147ce8283000a3e7448e8ed7000202d400380d71f420bbc17480031f623e7c7d48faf08aa02b42ed8fab1ba62442002cfa300020bdc7d282eb24f23e82001c00105d23e7c1778fb105d618dc7ce4001800e03c4000891d000a3eac7cc800b1f5223447ca8ed700123e7400186eb249e4a24233847b1c3a14542ed896b0f3d00164688f95123a12d400240039f3200247ce88d11f2a247476b80070002002c7d480d71d6a01c423380031f4e472c17a85db0a2a0b248ec879e801325c448e8ed700f23e8400380d7017e066c1d586f3251600247cf81870fd63e92004c6f3251601e47d0800701ae0022005c8d11f2a001c48e84b701e200167d880231f590006031802700023e7400280791f42001c06b891d1dae017c9048037007e00f40578fa6800b001c05f800b0336364c6c88085010e020c7cf8fab1f2e08cc74a82ad0ece156c0e983cd0769000600380d700f23e8404c83c104e2001c06b891d1dae3ad40318001000902660138007017e066c1dd4063800e23447ca81d900c5001603c8fa111a23e5400380d70182247476b805f0f0a4b149048f010dd64c440028515272e055c22b843f0bb6114c7d4407981e6001a013c8d11f2a001c06b891d1dae3e940f080991326001c06b891d1dae23447ca8fa503c202644688f951f4a078448e8ed700be001c06b80270f0a1bac0388fa700f200dc01e80af9f3608ac00380bf017602e448e8ed7001609ec2ed8035265e0fd47d58fa90f7e3eba03cc8d11f2a3e940f0891d1dae017c00380d7004e4822038c91d1dae00fc00380d7123a3ad476b40279f4a001c013806381e23e62013c91d1dae020c7cb80010016066c0c98070801f168418d4009862e0adc16c4007804e001c7d4806d00f2018c7ce82eb123a3b5c49e805f033612ec0048faf004203541848f9f010a003c962892d2612176c6eb91cb1f4d003e00480071f5201b425d819b1f5e008406a830f015e3e92004c0071f52247476b8079127a05842ed91cb1f4e00fc3cc800f000e3ea425d81610bb6113c1f3901d00123eac7d8819b00da05440888e7d1f3e187c0138483092e356c7d685270b4a4ab20b0c0091f563ec40038fa90976066c0368151022239f47cf861f00c63e74013807905d61f620a8c0091f56021c0a8807900c63e74175893d00123eac043891d1dae017c01380071f52176c8e581e31f4d0546013807900c63e74175891d1dae24f402f871682233e9425d819b03c2076c7ca8fad1f32149c753400f800e119c7d44009800e3ea44d480630bb620f403180071f5201e47d8800f1f4a009c7ce82eb127a11ec28a80090a4a3e52007c0071f5212ec013891d1dae066c00740279f5a26347d888d11f2a001c7d4891d0a3e119c01188df1251001e005819b000e3e540ac85231f59001e00381d902a1003625e87b2800f002c0cd80271e72009c034800d09663eac0038fac801b01e40318f9d05d624f4185800c800f12f448e8ed703364a6c003845708b6167c47b84de800f01e40318f9d05d6247476b893d0b3a3ec47d783090bc63e7c77d874525121e443758445000e1eba013c07900c63e74175891d1dae24f47ca8fa3004e176c0888fb11f5e081c7d681770045044603c80631f3a0bac49e819b096e044428a8fad0b3e4b3a013c07900c63e74175891d1dae24f402f80271f62179425b83730e2d009e7ca807900c63e74175891d1dae066c7d784bf0bc6117421b87bf1f563eb401185a5004e3e7c77d92890dd6375c7d3846d0942137a013d05d004e245c2699140815f078446d406380c60c147cf830d1f6201e449e891d1dae3ebc46b8f9b0fae25dc30f87511f564c244848dd71f4d018e035819b1f5a12f403180d480f33e847d7899f00f200840cd85e10bc63ec47d48303100101e67d18079015e032c0cd8d9c815f247476b806b1f3a01a40b08f950f763e9203cc0791f62008448e8ed7033608241108f9d0bfe07949cd80d51f3e02bc77d92890dd64e5c48e8ed708be3e9c2908fac8443008448e8ed703364c541368fa904fa3e6c0b0822084db0bfc0108712841308244cf4221923a3b5c01e8ddf1f56130c7d6420980f23ec4010891d1dae066c17c81e5273603547cf80af1df64a2437582091f5212dc1034209923a3b5c13a891d1dae01cc01f858b1f4d079617c891d1dae12c40f2820709763ea2103c45d081d079648e81611dad01e6010819b00f1061617792c482c3037c0a8cf9902ee3e8a057ced701be3e6449e8fa101ae034c18182ff05fa) (ReplayFast.packedGroup 6 0x29b22a9c5350a6211c467542238c3a088a277c7c5078d11f61a18eac879b16b42e943cb804630da091c1c307260e6c0918685072e0f2c1e68a1513c2139478d900f0d4208f42e285ad0fe228641a18e130ba50f3608e8b3b0306139419f86850d421fc43b58317071e186c1c343cb83860e4c1cd81230d0a0e5c35c86a10fe21edc1e583170a6230cc50881830ab2186461d43cb89c20f2c2988c3a8797045434286a10fe21dac3118625079a0f2c0c18c33184e13bc62743cba6620f2a1e6ca111432399c50743cb8a620f32091c33f0d0a145415b83a1234a3a147e687f10fde1fec07b86150ed61edc3b087810e2a1c6c8d0838b06d20f1496a926b251602140cf920d05e2089407183cb055611f42a984e512623c6c091478f84ae0c9c2eb864907774db428883ba8f0f060c8a941a7990228cc5aa81a719211d1e72f885085bf1d1c8f44143853a0b7a00fc031003e050a3aacc1d0c46307a3a8c623070d069e0c1811d034d1d1e71a82630bad1cf60c184e523e20e2a17cc18305f10f366288b47187e0f3439e4745848e095401a470b8e1628841d689f68e8328cc3068a748e7b48e47d942df86260b7a397c76b071d1c5e06f87ba8e270e841c5470b874a0e84505470783fe4c4a377c61705551b8653e8f5919f9035e20680d68db7290c7ac8cac88e32ea42fc4351971627b40ff8b3e84670f34910885c838714c41cd83930d561b5c0e183a1074a282c40d811d1c5208cc29b8bc901ae101420689610bf5070e29a83510d560e6c29881c308e21b6c5ec87e70a7633a236dc39b0a621aac1a881c308e207fc4fe853b0fce2932238cceb03fe293a0e1c3510dae1aac1cd85510a2a070c29d8471023a07fc7148d4288e30cec53f8a0b1c523f348d2920d08e1070e1a886d70d560e6c2a885150db607fc0e1853b2482282236dc5510a2a070c500811d1c5214ec5ff4351873614c436b833b0d56154428a83c70ef61dfc3ac876b0eee0d4444f817d0b02165c36d811d14da070c50046db99d6070c5ec46d78d560e5c1cd86d71662277c29a8b2903fe14ec2008b2e8daf1aac1cb839b07421b5c74287e713ea07fc29a8b928daf0e5c36b853b17491b5e3558397073614ec29a8b91088a27ca355c393072e1aac268853b168913461cb83930d562c7c3f38b46834f13440d346d19bd2315a355c393072e0e6c298833b0a761b446368bb910ba4b2c35546d187260e6c29886d113ee3d645d546d18d0a1a8472987ef079a46ac2f746bd875249020e1c3a1067e070c36f46aba44a4852323c11d1c1918ee11e899885d30ba41114637833e4c4a1a9c82706a518ce50c811d186d17ee44288a28bf30e9444f45f78cca1974335867112ad17d633786650cd619c411c936a8333043c0cc45f1875a0a7a2f7c3ad2429146634184e70d3a46bc28c45d99dca34ba2e8c6850cfe2fb22dcccb70c52344223bc129026e00d2078c1d708ed002e078800a8b4b075c4b345a38d121af220bc56f082d158e24585628b4303849cb44c1805e13022cec4b3250912d623384b484e7196413940e58d9603920c3c697030d00de1cb80368b1715ec918458986ea23122adc0392049149e035893e87ab1a6c1ea452181023712288c0eb21f513ee1cc92de89f31a0c80244c58d2617f2260c01b26050f5633f83d487ff0fd41ff8512896b12ec1c2448790d20a62095c55f025511de06d906088d7077479a44538f221bd475a444b841a053204ac2bb01290c261848e0287fb119c2d183fd089a16046ad443b88b22102139c6610cde199c139438788d62d0c2298ba117460e1c200d313269248821c3c453174211ac5a18ba308760e1c2008b9708a62e84306853916a11006200843b88a6112c5d0440188022e3c2358b4303fe27c421d84538d8a114c2a68b51090e2e5c23b8401171e10343158a95073626c48af8b8489630e944c34493884608548f4866d0b6e41bc71b8f0a890f10045c785450a762db45bc8487080a45b2243d1e90cc2453a23bc9f108022e3c2358b430a762de45d18b2d21b2422a238c7f10ed60e2a235cba3165a1a2c732862f080226ac5c744538a8a2db21d5c3ab1c4d1146349904d04fe495a225c44b16f1113e1cd8e14889710042758b8e888b07fc063443b8a72005a21bc62f1355106e34a9036881f1a241d2935524be1b02203c3a10716067c742400b897e002a200c54b08022e82201c30d05311006200853f16d91006200840309aa2d7a201c40909b22d42200c4010a6a2de2200c98117450fce21191c4866f0e4c3658e0084cf016c19b8266834f04740d343df8102017c06c92a887a3188c84843cd987e047451043c38b0a211a1ddd02105bd0ed612b904d08ee3c8a1d5c4bf072648a471e80f100150e162d587d286f31a9c92e436784d20c4c149432fa1fa0e14882431b8c462b2a183c219060d0c5e19f87e48387070c403880d0eb21dac3c081af262648349a3422180ca088218ac3a5053d08d62fa825d046a0d2a185c47108550c1e19783e4860b076410242fd8d8a0a8a17dc41d0bad0be691b82f7900e1dac3db923e85eb100422642c9805e00cc8638e4908610ab602c8d72843b0e841d68c20817302e4061821c851f042c27c4287a3d216d478342838c5218946a640e58726039213ace3504c2174a028c051014909ce20084508183))) (q (q (ReplayFast.packedGroup 6 0x4640648075026614c4414890f0a5707fc28d40cd8192045403a852b019a243a1dec06b123e18cc0fc80751dfa22ea064c06900ce05ea035c54d019603241de806b0c6501b6570908880d701b40358075117624841d486c50d5615ac349902d122d1aae0358069210d18ce4828633122623a2319c63309b22372319c8b5119e23fc1d68df483270dec37f81931d9a0eec1a4863324461aac439862713391aae311862b10f9192e3418685118518ce1bd83bb0dfe19c42c58adc860f0dec183461f9932189c563461d867e0cec5944619884615ec83145d1a312460c30f913c8b9b4d9c16e4597811632322cacffb034a437a2aac6cb0c9114b604080871f8914260c187f289ff1a0c2e844ef810a02040438fe889db468c28944d1a7461ea223ec3e900ca12dc960441d8d4e19cc155c4ff09fa00d2112c22505e20aaa0eec41d03ba07640f0909c883b10740eb81df20e5107678f906c87770e5c4ac43b381c21f7c6eb42f997822fec21f8be485e719e46c442dfa34a46b476f42bf824a0722154c2bf000106666e68199019215c42b192d8854700ec06f8eb4850f116c6c0803f2225091616f936d236d08ce1198cc90c5a2c42119c62b10ad08ae8ef91ea84471acc15141238736048a0fdc17d09dd070e27387f482bb14ec1cd811b02ba048e09181858d6607ea0aec5350236070c29d86ab0dae088c0ae8d210306047428687570eba4bdc39581848447088c08d853b03861acc697862303f63492111c6ab03fe11f411186d7023a3eca111c6ab03fe046c0e1853b0a6233840c1811b0a761aac36b915319fd07ee19386490736095c0d5c3bb12c106162fc88811a8505762988ce8824729cc3118a7a82370e6c1c9811b024605740c281ab03f6008c50c860d1de907ee7258a1a8357070c0c2815d0246046c0d58ef50726182c30682230456060c0fd422b8046313a111c39b07261acc3c78c5a83f70e4c3598023064e3184324862f0b2a3f4c3e041ab830a0574091811b0a6a0e4c0d5860b0c1a31540118c5283573afc62c41858386046c09181ab044606bc3ab92f723fe14d4729864b030a060c70385590c3a07ea111c1af21321d720d5c123023606bc3af87fb073614c49108e29149d05762988123023613440d7875d0e5606ac0e1839b04560574111422b8236048c1cd8e29048a2892111ce29035e1d643bd8a450e0e338a0d5c123023614d40e1839b072606ac60d8c4d142e14b40c18c3509ca06bc3ab91ff0aa906ae091833b0236070c0d58223030608aa111c123023606bc3ae873b044614d40e1839b145229742968a4709ca142420289608357048c08d81af0eae4bdc29a839b0bf208cc0d58a6c8467048c08d833b038608ae0c2870e8357048c08d81af0eae4bdc2fc875d0e5647fc11185350356024464b852d0456126c6f88cea8457048c08d81af0eae4bdc2fc81c3073614b436d86b9083a0a1a111c123023614d40e1839b0726088c6298a671a3a060c0d7875725ee17e469d42238a6a0e4c31482231836134c61442238246046c0d7875725ee188c29a81c3073629ac0fd81831a3d07ee2fc8d40824714d40e183970236048c5bf853116d207ec3d08fb283f71ae41cb81c30a6a046c11181230a6208ac5bf8b69030647fc6f8847503f61fc439381ab0122126c2578b5a84572dfc5b484e5080a142439d87f903f748845c941238446070c1cb839302462cec0ff81fa8247088c1cb83930236060c09181ff0a622cdc7d99201242d048e91d87290f4a3ecc0918531166d048e29881228447088c1cb839b0726278420089f484470e5c1cd82230a72278a111c39b072e088c29889e684470e6c1cb85350726070c4f5811b1f661cec3fc923d13de008c3a8835083f710045c4412396e20e9417c411b82460e5c08d81c3164e0e4c29a839b13be2c7c59481ff030614c459184e50455050e3128b5c823714c41c98143044630ec0a1853503860e4c1cd8223186a30cc50882330b9a13b43258123056e37dc0c1811702362394473833b113e0e3c17982a90daa155c3a587750e861edc377880b0f864a742cb81fb076517363258393073628440c1833b187637dc30e838e84670e4c0a1839b0446070c6198a11030617343f8869b07360e5c1c982328b9b1edc2aa42238726070c1cd8143023a285427282230676173411e85d7209a17542028a1b0b5a1a0404e45cd87260e6c0a1811d1a2e2882111c14303860e6c1c985cd0a0204743198a1509ca088c29c8a0c8b9b14c41c981430aa721dc61b424589a628d20a1c5390676070c1cd8531028604749468a3314ca13941118a75048a182c0118a78848b13943518e0f0fe208f41a182a5080a174c2d986e1128e29e2111c60d1ed2407a0d3c7370489050e298839b02864a3452741438aa6070c29881ff0802338c2a981ff0802046c0e1839b0a620e5c15b81830286069c0ff860d04464cdc90c875c844707fc0c184ef07460cec2e686a10c963ab43b587b7071e088c2ac45cd83fe38ea0a1c1ff06761a8c70787f10ff608f4393876b0f0237e41c783c90122050a2a9c5310a6a070c1cd85530b9a33740c18a468b9b14d4298839b18ee070c19d811d14ba139430c86a30fe20d0c1528e0f080a08f42e68a670ba629ac2d9894714d11866306860b14ce008c53445538a6a0e6c2388553023a) (ReplayFast.packedGroup 6 0x8361e7851b09ba48843f791ab0dbe146c19383cf041a137461b887318ba48843f88759118e286478d823d00d63c9a26ec11b16562f6c6018f592442280c3f887590c4a38a45e78115019a1354050823d17f23b8c719420d823608321e7c60d100108360108e27114a0cac365863f079e0f8410684dc8a37146c400860d105a301c6a68b1305420efc3dd87dd18c10efe1db87cf041a0efc31f8e64905b1f9c400831f8c1a2452147c31f051d146e416886d200e183428d482d905a247418d8916923b0e7c8c8862f1cc9246e1bd8331122a3c6c910823d0fde4464149431b8c1a0c6a416c91b0f760c6c4168bc2923718343dd8917922a20b691087ef23561b7c41649159552189c60149138c1a1eec2fd924092232ecc595889715511eee1bd802115660cc49a6814d08961eea487c1851e452416561860b15d5240e5ba922d16d123fe34d854e91ef16cc92b83f50991177693985dd0c4a2af2479c8f30bad1b362bc86cd23e523c62d6819491d316d42db812e91bb2374472cccd0c5a2c5246fcc9f0c4e2b2246ec6250c4e177246dc3a51679235e9669241074a3d3a46acf632125234635087f10686142c7868f3d070d233e92285048cd348843f8866915d9231661f8a211e762d1a461ca2d18f63d645a748c1a3d235ec2ea48bd9ec20b821e7c6cb073e0f3c84a91909177008445ac0350f8222ae20c91e88efb175c20c877c914b1c7c01083379c4e002c19b4215842a108c30c91e90b6e11da451c4d7099a035244fc4d51109225e91087fb0f021fc43b583a51a2e4d049aa489398b6182c60e488f8c1a2682442c6251989220658686271a891006314862319990f6691087fb0f021fc43b583a51a2e10049aa8d672322080430b87d6878713dc1e143238d96008419190c901a9051e0a383d88db7133c26d80d482830a0c0a0458f8506332a0a0c6db16c504be0a0812e8ad3163c0f785688b3317fc2fe84c70b3121f660b860d186d21de358864890e748cc59f47f38c1a1fca436cb550c1a2e6a434c62316ed21966228623188d217e69d860d192d2176640860d19e5215e933829e87a30f44416485183ea0352097c12f0069210699b8e4126a920ce0968014905b47ec55c482998c237d4622435389c604741a98506904f33b45ca8f5914dd0a3e14790708ca70dec329481fa40e0e1a17bc3ad242a060c17b48138c6620063f587e710011f1619c921510061f1440343bd872242da10dc21b077920163d1846a90031fcc64e438b9d3608743f587e7193a30848d28efd0fe207e43b5862b0c520e2c5678c7502fa0e6c3fac0a10afe073a3f9c62319451fae5e1862317891f7e08e92348ca71b3432946d78afe1b5a10ec7df043a2e9a3efc3a1074a2f2211cc23905650eae1bd83aa8c6718cc64d47d9a3ae15620c9c13903251f4e11e86aa8f933dbc903823d022a1aaa3e2c7590b920d3a355c9b31f0e01aa171c39b05c513b63558b4c802b0054276441d802a1072155c01505551d1600a874488ef005423b4245802a0912005c0150015124e00a8492875700541d540c1802a03020e9c01503a509d600a827485930054164428f802a0a3a18fc015063d09b600a826c8f87005494d47c1802a38d23dfc015103d1eee00a90d689bb005426e43fb802a0fea3d9c01510c91ebe00a8eda89f7005427d47a9802a4cba3cec01525b11e6600a92228efb00547244775802a46da3aec01523a503be00a80ee8e7700547164739802a1ce2191c01506451cde00a91be81ab005406a4035802a00d238dc0152345159e271868d0b5e027227ec56709fa3cca2e0c68309c60cfc38d85c10b8e027238dc68309c61a743f88343062e170c8f246ff878a0a7418991b88ddf04c44d946e1959a189c65046d78736028447a81d108ea42aa36ac61f063718ac18d46ab87a638a2171c0a105c5165e2cb8c710c4631ca325d36f05c118ce3118ca08b2f18a43128c988a372f247ea8ace8867005492343bd86f6053218ec03f01be49ba08cc01502764b72066c015014201ac18e832d0afe26cc0e884cd0b2d032e1f48410802b204c00a40c989c60c5a056c13f015a19c483740ab89c6027203ac56f1c35019e1d09357234100961cd82dc802b00540658067004a01d40558257064e21b2055c01510bd01d603a89150c46246a035c39b086501a60558072802b152408c806906ea164c00a4069819a18cc035851b02320ef4064893723521fe43bb8069243e20b2034c9370d0601a4033864b02f604540988e531125192e49b91a90ff61e040fc86ab1181032629c80c8877b150c064406b819a03240358543129d033606485490c6601ac1de80cd1156192c034806702321b54098817b03f2486c1e346d580d6046431983bd0c9603240348067239e412c29c817b078e258c08a877c8c970e8446a43bd877a046428dc54901910ef631980c9077a146c29c864b11861a843fd87810d570e841e3451b877a18cc06680c903f207fc29c806900ce225c419813102f50ef603480672352138c3f883430a0e045492a851a819b03241a68549002b14e400a40b58d9202d2064c06b0c660ef406480cd0272032408a891f114a1aac08c8e390262487c41446ab914a247c064811500ea14d46af890e819b0ef4064811500d6247c44780cd1c522292066c633111e0ef4035891f019a)) (q (ReplayFast.packedGroup 6 0x1fbc2ee90930ec20fc43c782df0bc239523c7c6a10ff61e0438389fb0c4a281a39bc873180d1c6e04c818706f601f42aac33105360a64058830d0aa9061e04c8187217e1b8a387cf1b167904ee33b9298823304ec12c8249023113f636d818d09fa211a0c3c6690dc647148268405047a096c0c390d48dc719a456e413b873236f41b1813b0f3904661cc81190f3a0d72334c4d3013118661a191e515d905ce0b98ab48c17134c56e43fb87f62aa43118aac87f7189c3158c0282e702a461d410f90ee05cc00583e48133043c04c8021068b096c2ea866f07f502664008099021e0a4c1a244fb89f6175433786e2852722bc129832708aa0dd414943bf8c5a189458a434581320d1430588dc868b1c3c0878021049641d445d834907f5043e1a28099021e2d3c3038b4d0c320efc2884619868a45cc087c3450d3619a40878511068a2002087c34504aa1c6c30c8681021d1c6e1a286d48c330d1404c88de868b026434d860d0c1618645ca80170c1a182c5ca85110c160d1230cc60b0c1a026434d871b0c32005c6a2860b0c1a1a6c00b8c010d0a1a843f88759110a182c3068c01064e3cdc03543f187e223943128adb105a30b238dc6190e361b243c787370e370264288860b0c1a3004537888f1e061c6a30cc70f0132182c3ea868511ba043e08784230c32045447947d58c160fc2387c60b0c1a0264440431f87361f52087c10f0e1e0c7a1dfc69b169e181c00b8b4c863f0c7c0878099077e31ec5de860718f21e3c3658c810d7a305a276c8bd05b90efe18f810f0132230c303832709da06141df47db823a370a39bc60b0c1a026444f8d448a230614193896104ae1444172410f863e182c3068099021e0e6c3f987370fb62e523f9c39b0c16183467687db864e095c3eac06b05ca027c0d847378d36005c1cd860b0c1a02646008d450d0a1a843f887591c523dbc3128115047a0334662471b8756224a087c31f0132043c0c28327077f095c7918455052605e414a431f863e45cc18f83bf0e1f1a6c334c017100113de5e2862715390efe18f83bf0ffe3f7408e84f6877f2ef47ac89f8863f026418f83bf0beb1a6c00b451b98c6189c55d43f19812189c55543bf8c161834440431f8c16026418f8345870e189c549431f8132043c305831f068a0efc34287ff1e361a8408e87f10ff6276450d876b0f02019a1dfc09919ea30e44168904868b265478d431f97ba3d64502410f8c1618344134099821e008c04c42d5978a18945dd409981322002155c2510e350a9e27a8736821f146c04c810f07e6095612a8ac10c4a2b2a12ac6270c5a31ca0b6c25b10c5046e8d287fb0f021fbc3b0868507421f7477e8e55078a0a9c77d820123b90266155811b0046046c3a0811b05aa183408780210bf60edc18f84ff0d421fc43ac816d047a091c12a871b068a02641df862f2322301c7b7886c877f3c5c2ff827f0502455c22e8f66868b17ec9208344869703ac7b0416d89fe1a843fd87810fe21dac2fd810f02da18bc8c88c61180e0d1417ac39b1eb905b619386790446192416e82e50d5203ac2fa93670bfe0a4c14a84bb05ea11346ad816d0cc6162a1a2cc611a6a217a18fc531021d0b561d5811b82360aae29f810e82370b54155811a85ab046c08785b305aa0c7c33f85b305aa2352155d04d047a043c12d85b305aa0aaa18fcbd50c5a2aba106cab90152317208dc11b0c1a1c3a08dc11b0326043a08dc31f06623e2434286cb0c1a3c6c35087f10ed61924317811b0c4e0b0483e8d4c82370fc4589410f841a008c106904d04b6046c106904d021e08f45448f1b17562a8444b8be0821f0834118810e830f061c3288668830f48841a28cc6821f083483a811b0d36005c826823d238a10141df87d50c5e043c27f834b1e360e1c3ed89810c4e2a2a087d04d238a016c2d98697030e043c25088c08fab0d2c78d83870faa23144168a988fb7233c78d84e316f91f5616f8f1b1fa11eee3138386879f192413e83ce89ef31f43138ac2879f3c5c2ff411b841a008c106904d02363994317825b047a0f3c26a8aec89bb2f2c3128bde879f0f3c78d8b69219e2dc21e7caa10c4e2f7a08dc20d00460834826823d238a101434d801704b6046c26a834b05573c6c663411b823623fa0c8c2ab0322379208dc20d238a1a6c00b83cf02360cac713863f0a223aac17043cf8d2e0834826823d238a016c202869b002e16cc83a825b1212043c1dfc34b077e3c6c1c343bf8c4e3c6c54c8a8d05ee27221a5c34b070e2504503434b8c4e2a044a089ca821f19dc01086a709ee10743ed834b1182043c6f2431b823a3b4a106c801079e0c6c10683ab077e2f6c42e8cd710fa0ea46fa43bf86360efc26e874110d90efe106831b079e0eac1df84ff0d421fc43f787f9068646ac3dd87d5227e1b7c62984d518551eee36f8c44877f2f9c1df91a88e830e5c3f943bf8fe21fe41a187d5227e2fe426a8bce86370c6c30f831b077e1c3e48a87e710e50efe38783bd877e0ef2387c31b0e1e1d043dd887398c23534589882d85421f723ddc70f076e244a3a0c911180d1c3e18d820d09fe1eec1cf8e9b1522245419c891b0e1e217408e8740841b146c08d820d0fe719ec1298375115e17d41ad420d8a36083442e886d09bb1fcc60383271eb229d478d823d00d6163a1d5c0210755) (q (ReplayFast.packedGroup 6 0x1fc2064c0c9015a02640c982270d0a1a743f787ad0fee1c8c3f88343022e2ce45998b3723ca0d9420291c51681045e2df86850d3a1fbc3d687f70e461fc43ac92071ede08f40238627209a0a844638117182e30c44738c390b6210fc0d38ff4854328345098a1106ca286a113c193044e189459a86270846258454142278b7e0264342869d0fee1c8c3f887590fde481c7b78115047a3b648269207008e189c3128c1511c230946168a0f0b6210fc7fa8117034f17ac27486cf044e069a0c9c6851ec61b42064c0ad013203242a184d30d0a1a743f881930eb21a1419c8f5f039a231c50940c9815a150c3f48623207230da056c0ad019208362a485f4839b0d0c27191e511e21f92064c0c9013202b410981cd0a921a1434e87f106860a844d9876b0c46083463042a18a02188c2be41cd822a04c434280990d3e1fc43ac84f2819302b42bc82130d0a026406484cf073207340be84fb0a7e1a7415087f1067e1cba267c099015a1a1406484fb0d3a1fc43ac853f099d13ee10989b30a7e158c61b40c98d0a045409981310c062cda056c0ad0bea14b2056c52d01321a14056869d0fe2032461a8c4309c618946148e7718aa05ce2d88316819314b404c8685015a1a743fc87770fe20d0c3b5858b1cee13ec0b9858f0c4e146c0648ab682e70bec11e8f1b166e02ec0b9458f8b3626ca2c5c62509d6309205dc60504c202ec0b0866f068e1dd42e9452d8a5a1b422becc37188a307489f8c2a8ac718a4611452d81321a14056869d0fe23d0c29685630732188c61b8c4509c63efc0508ec28ac70264342869d0fe21d643118b3f1ede3efc11e80948a5b0d0c27dc11502621ffc59b922d167102b627d81330ac614b42118ed9015a08f4387456381321a148f7452d8d36189427088e305b913f627892ff067913ee31185fb105113d6311906689e7188c9038b3e816b1a9c2b680b4865b3cbc677413d89a6005a096c13d025a1f0216ec57d002e026c122841f26da098c41940bf817e0cb42fb82dc89db422c6654235846a0a4c12d819b09c3189c99342a185422ad226ec8db1725133e61b8ab51f022cda260cf93150d0d96271868506c90f8e30284fa85ff0bfc13d43658b62251c21f85eb06ca0f8a249cf9315e9118e3118cb088ab189c55b44498846175a219c625219910063168aac833739742e588e91db100de1cb91c104ea174c3378036819b19c40cd409587360332015c0d901290076015801c82db0e440b640ad84de02b21fec5710ac500c601884c0877b16d445543b5810614b20c2c4f30b1504460c283b481bb037408843ab83be118a164c4bb07f9007600e82c885bf038c4ad42d78b96124a060c605018109d630282748557300c3158aac8327189459a416d86de05b40c942358e8208d213cd17d1efa116c8bc423584620ef41ba8234848f19c427a84f30f320d7a11ac3b7013222748ae42238ce2162c0cd412f825e1e641b1419b868e04bc0cd879c827f0dd43ce813e81cf018c2bf80e683d7101436b41e580de0a5a031c39506f6084403140e784220e54973817b014e39bc18386b101cd04fe3d9802f086502b609f80ad20de099415541cb85ae391a0d6c6a11dce1fc41898727035a0b920b9c173187d061e1c983250ca502be5ed8b2b1eb2280a04dc41f0bad026604c85430cd2061c04d8589015d05063c08f5c8137061c057839b01320c9c0c58141017e026c32582e483170c9c0118257031505060c383ab030e0264057839b064e05040c5823d03960e1c20081428397100499b875f0ff61a843428681180103262d880c883171b9c22a82dc82831b8c04c84cf0042050406a863f04f220f20a0c18709fe026419380af0736088c11e84d90042033c0a0857309fa06340f481cd022a1a843f8875906863d8c99b8902828302642398099030e02bc193839b0446091c06782b505c2133c24884dd0c8613641db80430b0e050414c818b0d7606e40b392ba8317008432d865d0caa196430084490e8a062c0928822828302640c380af064e0e6c1118247019e0ad417084cf09ba136413f862f09fe1a843f88343076e12440218587019e00843d781eb2576054c16f86b5046a13840e5814103c9072e27f81ca89bb133c26c832710ee137423490bc89bb0e6c41e8587076e09fc06780210f5e0b7c0f5c1eb036605ea16fc1cd02be4aea0f2c50516e213747688cf2813f0e6c04f81e4815f026426d8099099e061c28880ae8447173437341418b8e163a057c187013201f405787d5064e1b8c334822302820a54276823d053a13fc35087f10ed6209c16f91a11189209e27f86a10fe21d6499b88d6828302640c384ff00fa02bc193934d0c5e190418681410dcd088e0c38669064e088c3f984ed26ca4d9c2ff84670131050611e882723220502413c70b0bf618a42e3862311a232a408e83868447061c111862f013201f405792cd02810a562e682948803181c20047d5864e0e4c71384d30faa40843f9c01d048e37523eac393117a2b5a2eec245072e17723c7cb471eb230fa2eec2610bba049c1b0471b90f6229a371c53901310f664eb8f911fcd061e0c3866921a9061e04c85490dc6061c0aa83d88bbb19bc1a383490eea47a21ecc71b0cd2177484983d9198d061e04c8549030d0b7e60386071819061e33490d50cd21c6c0c38e450d42) (ReplayFast.packedGroup 6 0x46ac5cd87dd02bb185c76f413f81321a1409f869f0fe21dac19f862710ea2afc1dc8617071104fe056809f032605740cd860503a604d40938275083204fa0e9c26106c2074c3379122844f045409a829283a70984302836103a619bc67241cd9f660a9408a840504e1066e34280990d3e1fc43b58623039a31820c9c0ad0132064c298819b0d0a1a743f88759044d066e04f819b03fb1a6c09e419b87a2064e34d8193015a027c04c8685027a14c434f87f10ed6066c0e6d0970c2e41f20cdc78f1441064e0e68099015a027c0cd8192839b14c4056419b8a6214d40cd862318a6313c7768c36833705740cd86850786157439d806b047a1a7c3f887590c463dbc59f409f813e14d4056419b811a02242c882e0813f066c8d287fb0f02027c0e686250c4e424c4e881ff236643520e6c09f039a055456e41cd815a14c404f819b234a1fc43b587590a2a18942608339240e46943f8876b15da0e843898efd02363f34272920c813f066c8d287fb0f021fc43b580ad02ba073404f811784c23d7204fc09f022e066a0e6c09f0a22073204fc589015a07342988173013d0736056815d033646943fd87810fe21dac04c86250c462d740e1d11f047a3d720cdc4e1033614447a140bb826202ec00b419b815a3d0c34d818b802e05ce0ae818a819b091400b40c984261bba01bc139006d02b60568173019a0a8406440ad8386066c0668685015a026434f87f106861dac31186271fce3edc57a84072459070e064819b02e602961ba80a50cd614a20b9c0cd019202b404c819b02e607f4342869f0ff21ddc3f886270386094490f8627039a2bca128c627039a27520e1c9d31e062b9a0b9c68501321a7c3f88623038605cc0e6c4e302371a1408d41c3902a3c0c524419b8192055404c80ad01921624342869f0fe21dac31181c30925046e3ee861b062d045e65f8f031475033629f80c90272033408b819b0b9615ec211825104ca005208bc0ad0192033408b8139006e189c31290931e062742066c0c9015a03340d382a6819b032409c826f02360614066918c83871a1404c869f0fde46ac845873682372b742c480c98192135408d41438a92005a08dc0c90236134c47f40c9828603240e18511198d070e0a1811b01921a1404c869f0fe2447c11e86270c4a175c28884050c322b4a0a1c0c90d3604f40a1409f84ae027a0a1c0c90286046c34280990d3e1fc43128b5716b20cfc0e641438192046c04c911f047a41340a186b90ae6189c31282cb0386027e04f81b0859708f42ea85ad201e062c17a41438192046c04c911f047a4d842fa85d50b5a403c0a186270c4a0b2c17acae315a90b2e1cd818a828700c40a141c38d0a026434f87ef0f5a1fdc39186270c4a2bb456083f106ca2b4a0a1c5d50bae19b41058774823714fc0a180c9015a026408d82d703860b2c7818b748597108c8e286850d3e1fe43bb87f10596487c5c68b7f0b62139c18b42cb8846172c03a8129026e1f048f441c38d0a1a7c3f791ab13d2422c4fa411b828602b408d89e50c4a3c0c5ad41438a7e02b404c911f047a032408d86850d3e1fc43ac9207022a3b643128143146e3c0c65741438d0a02b43128099223e08f4064904d0136046c34f87f10eb2481c08a8ed906721fbc0a181c31e06330465c85b109ce3fd20e1ca23147a28e42d881c282871a140568099223e08f4064869f0fe21d6490381151db215bc9a984fd02fa1a1434f87f10ed61c4a08dc0c9022f150c2fa40c98192045c08d82cb0c4613540a142cb89aa0b2a08dc11701921a1404c869f0fe20d0c08d862316ee2dac2a48b4d227e13545ae411b822e135434280ad01321a7c3f8911f047a1fec3c0876b05ea2b7208bc0ad0236045a172c3a1241d0b2e6538f591475046e31180c90132046c5c58b7716d6138c3128f851dd62d7208dc62301921a1405680990d3e1fec3c087f10ed60ce488f823d0c4e0bd47f38b0715ea138c4a3811a819314fc06442a78c46189c7db8f03160d032606480ad022f188c08b817394aa3c0c68341178c46026408b83511df9045e342869f0fde46ac3f8876b0eb2481c3118117080e299a08bc62321163c0c53a40c9815a14fc04c86850a86032434f87f10ed60e2c311862709262c1c3ee811b0c2e186c27c40c98266045c064809508c5045e08b823d223e188c35e8b9a822f04cc342869f0fde46ac04a86230c4a13b2064c23d223e21a2056c117019205cc05682a184b60d142a4824d8bae006401684d5085902b60b980ad0d0a026434f87f10eb2144408b82278c4e2a0c4e688c71569029633d83970776094c19385291dd204d417280bf014905ce3118c45022e30dc04c86850d3a1fc41a1922d022a089c0b983d0846b09340e94227822e02b404c81938d0a1a7c3f887590c462cfc50c88c7186d045e29f80c9822e032434280990d3a1fdc3f787230f5a064c11a822708aa189c55a8ab10a3a0d9420291c50a350a4e093850b080a09d2113c193019207f6130904d0525058621180748183108c0cd8185054e0b2a01bc0c10c0a098401b816126a610a43ce41a7827205ce1ba83ba822f045c064817309a613820b9c6050bb9045e22b80ad0d0a026434f87ef23561eb42a18deb0c461b4462288ef186e1474271811718c220a483d886f0b460ec41d781fd08f9045e342869f02e6))))) (q (q (q (ReplayFast.packedGroup 6 0x4548508651215e0252057c04700f21a6c3148c03002e027c02380790c52300c0b98400813f01e40238be909d62ff203cc0790a6a01e4057809f0542011c04f80bb0c4e02fc4e58aa1150235a455140bf8176144405740bb80f20834057c0af00f2011c27a83fb01920292057c047013e02ec31180ae8177011c03c809f09ea084c3118b2b17b638a408a89b307f5027e29f8079808e026404f8079017602fc313885b068902fe060839703a6098408a8131024e04d413a84050d461fc41a1850b17562f644fe81ff035a413488e40bb808e0fec03c809f008e026435187f90c461ddc5d98bf9017e2ecc3fd8781026226cc0fc9313180d01e605d8079013e011c0818b2917b21a6c7ac8116820701e405d809f008e026435187f90eee04a40fe81030132011c04f8079017607f435187ef0fe20d0c3ac81331eb204dc2828405238a28142d8868106d904de328834f047a41345028a0b0c621c2c1dc4133825207f435187f90eee487c4fe41298d362c7c5d58f59027a27da08bc13d1401040e90f89de817701e404f804701321a8c3f887fb0eb21e0431183fb17662fe459580af17b63bac7148651022a1f4c1a74079808e027c05d85cb084615ec04c862702062ca4553824f027e045409481371e121f0403c41038132011c35187f90eee027c05d862702062a6c16b921f1395040e04c80470d461fc43ac87ef013e172c21185310af6093c0818117027e0454094813702661f045928f151cb904fe0ae8b1c82671a0c2e58115025204dc3e08e5d047a3c3429589de822f011c58f90e7216a471408b8bb48207108c2bd813311ea4d4c03a90e48177027c02380990c460fec5d98bf90d461fe43bb80bb017f487c50140bb814204cc1cd859b05b5027e04c8047013e040c09f869b0d46189421987f117960e5c1308343044e0d849b0866f017e3a042e980bb1bc504fe34d862508662f2c5908f5913f604fc0c58bcc827f1a8c3f883430fde1a0c27191e5080a47145e881178b620db2081c0470866011c04f85110d36189c31288bf05ba2a7a04fc4f5008f011c26a8102808f04fc023809f1f720d1204fc13f013e045c023887f0689040e08b809f0206011c09f86850132066c34f87f10ff61dac3c0814b02fe2c220a5cf0310960d12060c5cb02720302081c04702aa04fa023c09f022e0e1c34280990d3e1fc43ac83430ed60ce491a8115027e16fc08186850d3e1fc43ac8f6f0ff61e043b58067008d040e7b7823d067223f455e927305823b641c78c3b02fa092c2ea81030f8219b4337935f188d04fe342813f01321a7c3fd87810fe21dac08b809f02962c3c0bfc3a123420af41e2414b813e045c09f80990c560e844018b1a827f0f4408bc09f0d0a026408b8193072e04fc13081d302961a7c3f887fb0ed605020a5c037013230ec3a78226827f04fc0c980a5032604fc15b809f0336069c0a5868501321a7c3fd87810fde1d843f883430ed63c0c673833f07421c4c8d08e5506d60f1c361817f044a067c3a5922d0aed052e34280990d3e1fbc3b087f10ed629c4525833f07421c4c8d08e550b820dac36180fd044a1e8c0a5419b813e1a1404c869d0fde46ac63583ad0d81011e342869f0ff61e043f8876b223e0ce491a80470742468417483c48327027c09f81170326070c26a838706721a1404c81930d3e1fec3c09235033604741728ce683371a1404c81930d3e1fec3c087f10ed6066c1c341c3870e070c1c383390d0a026434f87f10ed6101c91a41c38a7e1a1404c869f0fe21fec3c0876b0337447c53583a123423bf41e282010fad064e1c383390d0a026450e81930fbe30ea0c9c68501321a7c3f791ab0a62311c2f88c6a822f1a140c980990d3e1fc40cd81c30ed60e5c3fd8781022d070e04f813f0326066c79481c31e06029466141c3813e04fc0c9819b1e5218a478180a51a6d066e04f813f0336144434280990d3e1fc43ac83871e52231c196419b8a7e04fc288813f013e064c0cd868501321a7c3fc8777147e487c661419b813e04fc0c9868501321a7c3fc87770c5229c490f8d36832704fc2888192827f027c3428099073604fc34f87f10eb21dac0f5819b0afe02840e8817d0e25066e0cd85150d0a04fc04c869f0fde1d843f8876b056e027c19f83a10e26468472a8fcd100a08920cdc19b027e027c34280990d3e1fc43fd87810ed60e6c12281c3070d040e271810323c9091634280990d3e1fec3c087f10ed6045a0f5c1150262207a0cdc685027e026434f87ef2356027c0cd8cd5211632d20cdc6290506422c6864193813e3cb20aec263002904fe04f869b027e050c62e862909aa30ba09fc09f0132315c82f8c6a8207403c20283cc815b3ecc152811503d5027e342813f01321a7c3fd87810fde46ac3f8876b015a1454298819b013e14d4313819310d6109c081815d1615040e342869f0fde1d843f881ff0205064e4e982e515cd027e04f81fd0325040e3b583a10e263bf40eb81028337027c0c9869b023704f428841038ed61a1419f871302360dac08184e512d9064e09f81930d0a026434f87ef23561fc43b586230c4e05745894193815a14d404c809f027e064c342869f0fde46ac3f8876b0c4617ec213819b03fe34ec0aec15d2341066e3f38a7483271a1434f87fb0f021fc43ac87c90c461624342869f0fde) (ReplayFast.packedGroup 6 0x7ac65b820199a2466c63a41fd8a220e720f5c5930a02189456c41cd8a2200744c7809903ba0f540e1809b211a07342ea407588ee01d20e6c69d0fde1eb43fb87230fe21dac0f5856f1b7205f40e641eb84aa08040fe81ea84030efc312862d15f248ac58041fd8c4e2b4c6c78ada83d7333465d922b1969077629881c283a73424625921f14b507361d284711c320ee430b83868387144400e809915da331c0e581c30c4e3db2096c66d025a41ba0e5c11d0c9a1fb434e41c39f06276a0d6c98f006d069e31c8d98833705cc10e843f0e35064e0f780d4830b07fc60a4169939e2a744638a8482c32aa43168bce82bb32ac0498aee82b71f0420e4127824e04d401a413f846a00d209cc053039504ce0998beb0d1a302a099c68f0d22345200ac161002904c669c8a7303fe317a08cc0f309bd03d666c8cf7087e31fa06ec8a91a9d03166a88625199d02e6154903a812b09f4324406d812a01b200ec375003902567a48f2a80db3d246a540278c562bc200ec01d00fa009c12d904d0271009e04a800b072e00742a68130803b031400e802704b609341a24027801602541cb801d0a9604c200ec095072e03d46d486d5012a03d49138665003a0d7c1cb822d04b2002c1cc86b3004e36a4062853b113a0edc35c80b92636066c145828102ea059424b8649125212fc036864100ca033c967918508b2455421883f71b82077489d91812002453425980dc8173025407a92270cca00741af8397045a096400583990d66009c6d480c50a7622741db86b90172052c190833304fa4b5c0998119249610c41fe83770c8a228c0c981d5027e45ec22e8f7a827f45f489e8f7d2006445c25b82f107bd046608c8e1d095d04ce2158d5b023304cc13c406da0ae43848448ffd00da23b200ec00b012a0e5c35980f5004e36a4062853b113a0edc1ac816f02b600cc00e8d6322ba04cc36a40f5812a0e5c00580f502ba04c207ac16f012a0d6407a8119027341d40ad4119801602541cb813081eb02540628359026a049c1ab80f50d721ab433d8231052e09dc2a78697055a085c14740f5812a0e5c07a815d15b903d604a80c506b204d40d881a6818b151429f81ad012a04e400583990d6605a40e1835f0516192425f80f50232031432041198272025435c853101ea1a64359816900160e640d681c306be0a2c32484bf049204640ae8425030a0edc12385bd04d903d604a86b9027206b408c86b302d2002c1cc81c306be0a2c250864904920e5c98d8425030a125c2988501076e18fc01b8861027e1e6445180f5032205d42c3905921c641a480041c3876e088c01b8861027d05a60058095027205740d681850a620e64356867b02d21a6405c824704460d7c33982490b7902e60a280b902f505a604a86b9027206b408c81850a62002c1db83990d5a1acc33d8d63006e218409f824704460d7c1e7825d02d1046610b8118835b04e40ae81a7812a0e5c56e419b851601ea0aec25b0baa19bc1af414b8c92100c243413382663dd422e91768267117c22c8f768233091c289409f806e3d9204ac09f012a0464299857f02b902560a580950c1610548e640958296002c04f8133002e02520c9d18922fe11747bf412982522c5a0c5c6231aa105763098154812b02548ef815c82ff188c697413382661de20b9c769075a097a0b4c95f0bfd027e04f814b8776094c19388af26ce05bc1484137826e052c678409f813e096c970409f813e135456e415d806e47aa097c81b074a4aca04fc00b025e027c6d4815d244e197c70a857102d217ec4eb83fb1fce05cc313873d15f905ce6a682f71a4505a64eb83fb0c4618ac58082f71635057604f8da915b9056e14d82ff052d027e005809f04b604c20aacfb9234d052e204840d199104de205840d195504c601b822a813f0d6c1a3866f06c604d4093800b025e175409b8861029604c404f414b86b619bc2ea8137046504be00583b70272218c1ae824904b60d2409b854510c204fc0978185046504fe05c8746826f002c01b407b80f64b4a099c665244d04c61fe85710a8e00d2094c6271aa1043e879856480170dbc3e7810f072205a40058362822f08441f2410f86de1c641b7839102b60cc408b86cb021d027e7da809f181d045e1c891508207192426b84cd061e0c6441880d4819323ac779845b1f82000406481a1204d0326819845b206903062db85d2815f02bc38f40bf817e17842f1916a817f44242ef911080170dc4365839105160f941ee8ecd00163992057c88b066d02962519372813f29ec67d873d1a5d01e601d80390001011e13f84c8804f1a4c16740159db2172c211857b26a63c1c0298015049e009a01bc079008e00dc5e984d5013d00de05780a5008e027c03c8c110132369c3f8862d06862ab401b839704c202d45ef81cd17e902ee2fc8637035d029602380af013e025405283fa815f011c03c809f012a281c1c38f590911027e023807917fa2edc04a8a0703fe02649494095813e135404a409f812a14d403c804717a60254608809917d214fc5ef8da70fe20d0c89f854917890256023807917fa1a6c04f80af17a602fc5e2801700f2011c2988bdf0132300c05d840d026230446d387f10f9a0d0c315901f155a193c04a823d0b9d02fe03c8047015e134c5e940bb808e01e42988bdf01320e1c1558e291dd6)) (q (ReplayFast.packedGroup 6 0x16481180ff8a3e4432008c0cb02be41e40b78f4502d6432c2a78059220e16fc141803f01be145407980730dd61bb492787010f3e004420984970525016602c80cb0a9e03fc250910d0d8a15ac3318377259e07bc6f240ff81e60a4a02cc105019605bc02c842b0a76005c14b40598a2a0164884815f20f203fc080c16b219503fe7a284ab1fb21284885828508ba12cc1f680d90872125c08484471b320764375843d249e1e0c3cf814f090603fc080868f0b6218d42f441099e8a036401c8452820b041483c8107214e042428a846b0e2a4b6c06591e3092e05ac0b790cb1e8a037c25585f31fb1042606591e3020e042c88684a70b0d016602c80cb1c9a393c3f08125052e042414d85b31bfa4abc349854e85370fd4971910c852f007441c4125824a00848874125824a032c02c87e107ea08c42164295a2120fac23d910a819703cc0658543052744cc8864291a21211a47a2428f8586069a142c4850ab5032e24b850f220e05bc7a2850102d6432c065828388be443a065c0df050600fc03986eb0dda493c38080cb082244241f380110976113428a85250f3e41e2141c03f08ae119c03991090dda1c04065422d85760b0c87e822d21dd09f60ec827982ca41e2079c0ed01e60a620edc1db03b2443488290790a46254a13bc52320f107460e8829d1ddd097e12b809a846f08bc28842238afe0e6c70a813c83f73a748d8418b89ca047447c41298e521cac8fa877f04be0d52035c06b1aa903160628115035e1d5c3ac92f70ef61bfc6b340c58afe02841cd89b303a207e40fd406b84ee031499b875900d503160948c65074a03146b3876b00d71dec035818a818b08f414e82c1162e03141a682e3044501ae0948c6526aa1c1c53b8279046e0b140354279825231949aa82bd00d72c5c1cd806b0189088e0948c65074a2e7453b80bb101a088c18881ff0317062c69e406ba6264d540fc83130fea01ac0be863a83171354062412984f204a4288818a84f335540c589b504f233dc096c12d002d09e60c5867704f234ac36580c084f3302c1d6868b067e139490a8807138a1dac83e861b1aa1062e0c58d4684470a7c11185311a2909de00e8b9c84eb218410c85fa84e3499c2d1426f803a0e1a136c55f091909ae25e8850817311b42eb4001800202e2132c43504ca0a1414580bf21f2443c31e917484cb3dcc2ef8f7084c715442c3421d843a2a5a130c23d06cd097e16283c884b71a4c2b542598d160da49589214808f16cc3498046815302a412d4245848a1442054c2591832097c6418c8b04c2263c11e8bbf1ede1d5c97b8ac50152321a130c26104be1444641426184b2306412f8c83002e09741308ac4848b0c9412b824484b3096464542618c4e321a12cc2590b760cec1d282610f961afc11e8807101a1dac3c080bb256a4d54513829d06260ae40128ac484c309646428631190d097e12c8c85191616ec12f826119121b1413182410f96210431783130c91098e5628259190a322c12f826119120bf45df862f03c63b7c11e8807101a1dac3c080bb1eba0e6c5134261874a181c401425f8b7e3064409862b158a09761be80ae84b700745a4425984b2210c64142598b6625245df825919161a2c643862f158a02a41d6880e84b300745a482591912026412d911f177d096e643823d209a096a12ccc8704b2096e3118c8284b3322c2818c190d2600745a485b3004617f45628bbf04d20ce48f387630eb23dbc11e8241209a320a05dc7810ebe1dcc05d407980f201ca129d1e90b6a3cca128c065010e12cc962424fa1b64cea126c3b7008501d617d807484973b6403a424998fe0324526412d883e04b48f442478d4e15c4422424580d6026a11ac0a30036014c3be4231a0ea092c45a42278892026a112ca7b023a33ea111ccf7023a29da10ecaef023a277210bc39b1361000600082a90586411204ec4e30d1a02720a8c687087e41fa016c56f0059043e3588150805b13c40874019803200b42188216819f033c06886408433072c01b4117864a0e541bd811683973a6c0cbc037032e18342df81cb1001065e00e81968397134c10c41978c46065c10e81cb070e3044850869f223e1fc42e28531062e346c07284e71a61072e1c3819719fa072c53e421da012065e311801d070e089410c821d1b4e1fc43b582230d960e4c7ac8bdf01ca0bcc0cb8bf4844b281c10e83871b4e1fc43b58223a23e08f456b8221853a41f210ec01d0b7e3e241fd83ad0f89086600e80990ea218a4104823d0c46447c5e94209841200da109c42b22c5082604d83310d962b7456b839315a20c1c104420d803a1d42104c7f30df1064600d8190840309841f140e786f6039a0f5c05f0639077622c82208323030c0c84199811606620e9c1d7041107361bd844a838708640a6415b861e0f82060c39506f1026e826807580ea070c04d85d707360c9c23782948137070c04d85d70182070c210840500ea02642ea93610cde19840e68677006215cc2a3815a839b09ac35141c38bea01d2060c20d00eb070c04d898f013207741ea869d0ff21ddc0e681eb03a6080420285d3018216d41098cd118ea10fc28c893500ea32f2109c62518d629f490f8d4084030f5434e87f90eee074c3fb871d040218946a9919b194507ae0e681dd0386026c04c85d707aa1a743fb871d080a) (ReplayFast.packedGroup 6 0x10423f87c680c33d14026c45d221d01268868045002240fc0798049009a3d1401d80df00e61bb496d84bd0b3e137c24b84ab01950136079804902ca41e40228009221600ac88484b303f2004481f84bd0b3e137c24b84ab1fb2036c0d28051008205f40e4882a80930024885802b22120fb425980770886012406f80e3220619141324049897a0024885802b221212cc1f68045009a441c2cf80610e621c543768011207e0124032808701e601cc7a2827d26d20b9c0b2907901ee052403c808901aa09ac0f79105214e0e9c983407981e6013425e8011207e441c0248009221600ac88484b307da01142cf80610dda01cc7a2816520f2137c24b8fd9095e0694028857f1056010203bc04d008a0024885802b22120fb425987890b3e01869d08009221603cc25e84df092e098c240404d80564424004910b0022013481f404580564424004910b002240fc22b846d008a013628a852307ae018483c404588ae0024885802b221212cc0328087002240fc0799107097a11cc7a2910f01be374c9c68021017e1bac0ed878505ce03540f781f3214e41e40cf807680570044079800e803f15a42c3400f8a3e131c2cf846709be113473585870ae20ffc895854e8013002423390a5221900260158fd9001e432c008903f034a013488380490012125c0228f452046007a015c4a5005501868ed86148057003c86580f30012119c23d85351ab5003e008903f009a441c02480f31c9a393c0078fd90972129425a83852212115c239910f00c24444015843a80c3129425c864303823d4c247402ba2263d12007c175001e02447a280d901fe3d1428a804d220e004481f9109204601e4375927f249e3604059910d265a09da007c04d02ea003c22b847b2045003e008804d207e003c85381a302ea3d148838049011e007c24b802a801f003c886404180c2004481f804101e6025c82083ab05ce2144882405982ea432a026c46d136e12e42508009070a432a015c011207e429c0d18f4501f203cc16490230ab61bac376804d25b600ac0c4855125e900ae008903f034603cc0ef910d220a130c3ae80ef00550146008903f034a010483c80f703b2014428a80590e2204842808101092e1d2408f86f70b261e0c239854f0eb61674884912b20390166008903f034a036c07986fb0e661d2418284970932164c883846f05250146008903f0c2a1c5496d849b0e91011624b84750942129407e91071fb21bec37e92970e06014402290a680a3004481f80f901e2074c7b5846b04f10116008903f221a07bc2af8ecb0a2a148c30a9078801300240808f44801300248848011207e016437586f124fe1c0c022819d034a3f6440b855f221901160798105220e443c21d91110c8a076c03f91030f860144022410587ee09b4886405980220a8c81f4009802240fc85380f9033e075c0808f450076037c00487330e624c24943807303120164811400982023d1406f8011207e00ec85381d7033e12e423a80f3040a164c26f845700e6169437593091ed6493c004846b20f207cc8864101909a443207ec011207e125c25280cb8e923f62004c0f30f8612e400491031bb20c041974009802240fc07c81d70e4206242a880f30f8601fc888800923c24422004c1d70106019425b800880ff0c0c187910300a2441202cc551238501460718d96808b07b4882402ba1fa00ac88140118022167c886401f8ab603646d1401180a239347278011219606fc0de816f254d004688780591fb201440ce801f220e004422b804522120fa40b78f450ab61e5c37582b724fe39c48888645045a440a022cfd901b601140ce845708d23d142ad86ed25b6127404b405980a2016400f91070022393472785a920ee06ec0e281b3056e432c35d8d9b214e075c88786432206020c88880e305de0ecc0ee829080a30164079807f094a014203fc01100fe01f47a2407f9fb201bc02c801f019600bc00d8107214e079400e829901fa094c03f40fd8022115c2ad86ed25b6036400f9107008a125c04b81a10201032e06581e5003a015a02cc15f20f2442c00f9107002205bc2338f45221212cc14380610a2a01648864077807e442403080df03b2080c9c68dd30dd602fc3c289530746441202cc01108ce4424259801f220e05bc7a2803f221e021c22b80590dd649fc78980bf12a644140b590cb05be1914881405980ee3d1200fc46d002304040b78f4500b2441c084801f0506004200fc059220e03cc24b8051020a3f62008c109003e002c0af9079002214ec05480fd18de061451140fd80b2441c28a80fd07d20a5207ec01f0a2a04d40b78f4500b2441c01f80df00e61bb438086eb0212045420884e30a0e1e843d680fd0216429c0cc91090a2a3934727910d10de39ac24a867d0bda1662085d24f0dba1a4443740fd82de3d1402c9107007e037c03986eb0f06007c008910d06ee15442b8859d0a8e442c095848b214e049c04180fd043e07aa00fc10901e605bc7a280df00b2441c01f80110196007c29d815f20f207646b19109204601cc375804d0f0644348998497259e0ddc0f78551214e1d4c2ce81a1221612947ec41098022393c0b78f4501be04240e281c71c29042602c910702de3d1401f819d1fb2041404b86fb26124e34887410581e6125c24c918f1b2a1f0c88540118022204c065816f0a9e))) (q (q (ReplayFast.packedGroup 6 0x10c6cf807f1b5d010e2ba92770d4e02849ca86f9056a010c069849081932164051c68b258d014e029854b014501fe77c807e8147014c030c0a3006a268a029c0870106014c03080c912f2036c4a88df10f7a1dcc05cc5830171036e0308053019225e404380db233a14c44b240db80a60184064816d016222b2064c01d0191032e72d85828193032c064889a819715142a6837f0a761b1c05f87bd0ee6160c05f87b90f1622644488895222a096c1b940bf8106021c6f8919d12710186029899112d214ec4ae84e70106021c00e855900c202c63de87730b05014e05880bf003a020c0438081010a014c0308997131620ec2c1876f0ee21cd439586210c46387c1b98983001e1504297804480a7014c04180810196091c7c489d70b061dc43958e1f0a8a3f9a065c25d15b9014e35380cb048e0cac713936d1bda06ac810805309dd035631388488197032c31380c9070d032e42a80c98b061dac72b40bf872a1b1c33a837881631a9c058884f0ae626f4311813b134502c605880b9803a22b2058c0b1110602ce31389bc816302b40728950815b020c0408e1f01531c9497b85828147188c4de409f9bf6207204ec34f00ad025e6e38dc90d75014e07580531ec2028c2568844812b188c689409393361412048c6230001004636291c504b60044022407f8d4e07ea001c0eb000501d6826807480f3172c10a402f805e064203bc029020501ce4e288070b8621e2033c257046e026a025c0010096144427b404b80ce13dc12b804a80cf0b5c16a400180e62f0c64e83ad000230740338757266e08f403b87630ed6359c14e8ad70c3d01de0338757266e08f40008c1d193a0eb43458813067601e2033cc9d2356019c2f880a880cf000460e841b10250006409807f193a0004403880d0eb21dac3c0933723424d5411e806700ed01fe64e85f100fd00064098c9d1456000460e80bb101a327429d8315015100064098001067615145158c7906a601fe29d80a880f30da4134906480030d3464e823d04ba2b1c281903706620df473289890aaa1a54317816f263602a41388001192614fc1e94077853a0c4c0128ac680e700745a64069a6da0bf4810890e80b7389c25f811080af01845c8805b00ae0914408406180b6097402b403b86861edc01d405b870e379c02d8b8d0046015a02dcb931652018459e805700d23b7c403876b23420a7402d8b910c0e243c5c5405b96523b7c403876b23420a7402b890f1716182402d40698c3a2cf45948b93075201842f0825880c3176c0308b91173e1fbc8d58b9309ba48da030c545001e2cf45c98b290a9a2d2c02b82fd0c5e3b7c25f880702220d0c5c58d770a762dd202dc54d1695015e3dd8a8e808f1a4c362856b238a114423283f50a76096c023904c8097144419380b9063d0126760845b1d6d01162d986930baa471436288f704fe096a01ac4d9006a15b426a80491e1e3abc022404989e20fe2022c4d51e6500d601a84d50cc201141bd805a808b14d429f84d50a9200d432f86610baa47a48f18049009616ac33b800b0d9a015c030403589aa152429f85350a96012c2d580350baa47a48f180450016050c02b837b00c305ec19881f10435016e2ea80498a960122022c03509aa14fc2a489ad009601140a38042808b19dc2a5814300c23bda01ac54b0a92005c29f84d50a92016c0d8854b009616ac0228035021a05ec1bd804984ae027a022c1710cce135433b866f0a7e152402d8dbb0b6614d413982070b3e011404c9170808b05c408a853f09aa15240d8823d0a6a152c68180450f56338467d8cab01ea11e48b240458a7e13542a5806b0a9206c4039853f0a6a152c2a484d50cee169c0228359070e2e1c5b08b6f16f611e4204843f231500d629f84d50a92016c0d886670cee19bc6dd85b30a6a09cc10385ad0a96012c2d58035006e01ac099806900e60d2c064824914f6298c520804908f210248c54073803a2d4a034c06918fe323c518818b178d01a61a580c9049229045048a5908120ce404e40358cde16cc2db85b507f201a401a888b02a901a608981670aa9016e892854b0a92005c02d898f0a9214fc29a86670cee169c0228061803a07f2027d3330ba9012e2a484d50cee012c2ea85d70cce19bc330804f0a7e36ea025c4d5047a0a2c140828d04ae152c02592810a7e1b242cf85ab20ea014400e84d525ea1524004801700c201cc03480990b2a4152039d0d11fc6069482340699ff20574034809305762d8408e904880d32b3456f8a9708122502030c061013229ec5318a4113ba11e47fb913105764522030d13522963fec429890b05e21f4202cc08709660102028c24f055d0136117825e8093296421f8a3080771394056402b8afe0e6c05081d105c500462328450801f003c5738ce7102a189411b8ca4801f189c673400d81620c3404a400980120044079800f2219002601590cb02c6012483c91090012442c008903f1e8a00ec006804d00a20f5a026cf45009a4422006c515221a00ac00690ca80a31e343c891d90dea01a4996404980560162022cef70d761b142a740418f620b7c3a6402b8092443401591090082441c22c910e8083443425e80450b3e03cc26f849700920024885802b221212cc008903f095212ac7ec80db034a1d2437d8711252e018413e8165023e41e402886150a2e) (ReplayFast.packedGroup 6 0x198402785d505160ccc034869b0b7e029c014800d801a0292014c00706621534008819a801b3dec22e918480131534362856b0cc247a48f18029000e0c84362856b0cc2175414588a302a607dc083817a800f1b1401a8649015211cc076816f25a614ec1c0914f02ea05941de80450d4a3d0433186650cc208c42ea91e900ee0034250916700ca002402c915b21ba4214021800680b3413c824902f20a6016482840a981521b1483a86490dca0e0414c40a98d8a221c1c086c5029502968008f7b041e4612051c7590a19027e487832704ae14449b386e7002d00c635382230062033204ac095014632ca04ac0951a1608dc04f8af681471894689409f8c4e344a04ec0a3187a027461c8c3f0d0e027c7b1800e8147027461c8c3f0d0e027c0078ff1086e0bf204fc0350aa5027661d8fef0c460f2a020c13901d23ae42eb40038006010204dc0031ab9024e0019392810f000c3694085899600f2039c3ad067e1a2c2718073053d020e206815117c502063138bf480eb0c6c463406784ae01d2030c0611a6601fc2a68c9080c3018403380811609019e0338d270106338c042822f1eb22992042c06704be349a033c69b00cd020e03f8543192101fe03f8d33010a020c693408580fe34cc1c0801d1712151429d912b19c62fdc6828d2d081a0ce42b340838a7634141c0801d171215149138ce317ee198427191e90baa101411e809280ff020403f8b048103189c698407f803a2e240418a651eb2338c040807e81071a6c22b801700fd020612b822680ff349c3118d3080cf08646994061803a2e22029c5db01321842028c05706760272021d1710bc6459a01dc335038500ce25e8192805700d40364013822a00aa002c03b1cad000e0028003078200da001c0050066000c04c80131dba232a009c0050396004a001c0050132004c00280670086399404080850006426c1848fec8007004c73284bf20ea001436580670006021c04283bd263201448a34043800a021c04080990136175c25087e32025000e00980430d9619dc0608005010e0204042806720ea014c0288fed0006451a029c0990009010e0028013039600cc8d288ca8067004c02187f10ed60074029876b0c4600ca029c5831141010e00e86770fe21dac2c186cb0f6e1c9c0418087010202142ab889b018220740d4838d03f20e7c4c288550c4e00ce2c18386800b007403f8043000a00cc00e88548067014c021800500c221c46fd872923ea00cc42c88c70a8a219a002c061003a001405180570e5a027a051c0330702018402980a31192151491383390c56003c33087db032a260a051c053015237ea029c0050086035440c404380661514030801d008600140298083010e0204051889b111a207402b80a509ca07fc3ec40a381460184019804300a614ec056893b001e239c05f87b51bf5028e02180050106021c41b882f016237c2021c033000a010c00e881d0b061db48fa80a3105e20847b780b30a7620d2059c23d0f4a138c3ca91e50b5a171420285d3107d028e2a28032808700cc2a28043010602044aa80b30ee21cac70f80a28167010c2c180a2814b007444a40a3803a22c203fc033000a014c0418081104a22342c187710e56387c2a288e680c3152c01940438066014c0418081010a010c03088fb1c321dc43958dfb131602d41c38e1f0a8a252a030c05301060214030838d20fa0292030c043010e02143b787710e6a1cac311862106e6028c030807e8147014c84f88ef1bf602d44c1407f800a014c446809f114200d402b40618066014c04180811c3e018447789431bf614f44c1406181060214826823d1b9d010e0028083010e021442480430ede1cd43118621107e0dcc826909f047a373c40e4043800a014c04180851c322092019c005109e014c4808061132237ec39292f70171001602980051202007445680331106020c04285830196373c3b58115047a1dec355892f0c4a26f2019c0b3000b014c2a5800500260edc1268083010e020401988d9074242ec7ff81b703721b1471880e48067001400983b7049a020c0438081074a42ec03f8ffe8027020c0198906800b020c0028013006722dc99893510bdd004e00e80050106021400980a31111004e02180050026020c04292c71b9e1a1c345823d04820dcc82688ca8027020c04280c8800b00141698907076e23641d08083070242ca002c085002600140408feb037239b401940a5874a22da03fc1b90065004e00280430cea020438682d9065201fc2b082390d2a1a4c009837301b6010c03f85730e1a00ce0db8e14800b010c00283290086001416c808305620acc069803304763a8426283730026431485685e52181001602180050a41010e0218081010e02f40529010817b02f40408043010a02947f540bd842e01fc0528043010602047e340a5842e010c1cd80eb017a07bc0f483b5039e161c29b80a481d7085c8e340e5934e188c4e0402d8ae6073c19e81e90059010e1cd89b1008615d43628dbf0142020c04380e512fa24cc4aa8df10f7a18a43b989a70b06080445840e5873626c405080e5124a18944ba40e58106021c2ab8743101603942f788b681cb020c04385570f7a1dcc0428e1881bf07d43df40438d8a06e41cd867500861aea06dcfdf202e1794805407f9d3a3be43b34043810e020404286a70aea)) (q (ReplayFast.packedGroup 6 0x640108007005e297c68e8bf1088a0182017c02f0eb21dec3ab91ab00c2006436f806100322fbc38389fe805f008499b85c907020ddc8b840198042151400c809d00322ebc00c8a15003a2cec08e80211c2e00a629d8c408043006401080371a41008601080238bb234bc313809f1605008604c905f00c1007e01b80198042007c00c819717e20264030911f1b4e008c11e87f115ae1dac110402395fa018488f8da70fe20b043b5907c8033008400c8d25003205fa010c0210032016c8064021803e016c04c804301022a9200fc01d00322e1c0cb8b8100b61eec54640198a9a000400e854506fe14ec00c8b7316ce001c80c8b81170610340a8807e8033001c00c801f0a7634045f8807514bd007e2a2800719bd00662a280190c560974572401980c214ec1bf854d0002103406b8a5102a24064530400d803a2e6a001c00d02f2000a006c00300fa3a5c00686750002000c35a86770d6e1abc33c80191d1a1164745816f0a9e05d40b2830b012e14547108de1092e011c30a8ddb0e91006600680391d25003633b86750cf2136426a80011d2e10ac7458099026d000e0068003004200a435a86af09b2136c25e80190c910036001802f0cb2195400f860108ae00a433a800d1af239d474f8e511d52178c03582190096183a006c6b70046000c01080290d6a19dc357865b0c921364269862f0066082c2c286db007600340fc803d259a02640e592931a7500f633b867500d900ce01486af0d6e00848e4804080471adc019800309b2008425e80290d5e4a8c1f0803b004635e2019c0210006136401486af010a192200fc02f0006115c01084bd09b6136401e8d7f007e007c0f7803305a6149c967858d061a360c6b685150aa2363426883d6803f000c26d80290d5e007c02481570c91012601e802900421adc35781f503d235e4020c3e10075007e017803d1afe00a46b8800309b2008425e84570d6a195c32d8d830302007c25983ed03aa07d40f48515088235e46b292bf05da038c128403f8d6a195c045808f0186060201ec0230a72000a011c00309b2008425e845700521adc35792cf0b0e4a8c01e81ef0aa20f8401d8e251c0a16946e58171004500ee33b867504e900be233800280330c3c06f4003805e00fc00080030076362a001c02f0cf219dc35a842b003200fc6bf8065005235c401086af0c92128426b8d830e7212cc6bc80031aea05dc6b2402f805e00fe01086750cf2147c2cf854e807319d433c851f0a9d00be01780010cee19e42158040805f00040208497005219dc33c867b005e39e42558dab034e0adc16182671c7d00be26a86750cf219dc35a801900021174010854f0a4600a435784d7094212ac02486491d0600bc6f98ec90e7200e42598ea905da078404940218042361c76780291cfe000433b867908ba117c75e8eb300aa0fd42158db12036125c02740219d26361c02f80290d5e115c26d846708da192473f8eb31d7a3b3c070803f07d2375c01086eb0dda1bcc984924f25161c1402980591bde05c40bb8dd11c5e03dc21781d90f6218540438ea50d22145c10f8341061e09ec36d8e5903da0bac1148e1104a236b42d24059805239fc02c8ea50f62058c7174059828a0c62027c28f1c85012e38486f50b41012601480e101b23682023ce8b09563692020c06f009200ee01d83db1afd00ee22c845d1af900be6da8dab08ba3562014c331006e00a2011c6770cea008a014c3270cea19dc115402384ea3a1a000c0290a9600a401d8503000200bc3aa4001808e00a400080070fd50006020803b0096008c000804f0c463252027c0290d2600043118c7d0b2e013c1688386809f0ea40628647145d00ee01780010076188c64f404b8a8a00a201dc04100760974014403b8052001c000820d008e0104014800705fa00043178623178a246401d8c1e808f328c0178090808b13944e240418052001c36a403b87520ce434385af1d22078c4038809101a090c11f85c90eb21f943b287930f02179c90380fb1cc60f1c1f7851703b2026a017c007005300ec01780290002026401b80170016012c342869f04aa1fc43ac80410c4e0e1c021c995223d010654281691ede481c561823d022a0fcc125403b805e027c000402f843200a6370809f0c65004678d8160801b0c0c0ad400986f600ea003c01d000e00d4004853b259d0026023854d0012033c7324009800e07a40fa81ef01a2030c02380690d8a00d433b8009077a08c498f853b0b0e4814017839d094a0afa004c6c5006a137c08c879a800f14ec2a6800706620edc3628011203a002483a8007064209ec006914f0cc2175414580291f1a45ec84790eb0e2e4482014ce6f0d8a001c0af914f0cc247a42ea800d002240740048331116645ec0e488eb0e1500363628007066241d4190801104f606d4144856b0cc247a4202867d203a00242a2917b025e41fc0b94009a0ea001c190801104f600240da854d000e0cc436280090512010c2b5865f0516004419980690d3616fc01480410019010e0f39358808319dc04481c1046900a6003828b00220cc4034869b0b7e01041db800c8013002405b800680130e04004400d83360032004d075000e0c84008827b06621b142b58661009e47a42a280090f5215340148231117602340618f4102b2066c84385d111a500a600386c50ad6) (q (ReplayFast.packedGroup 6 0x2c009403d8016027201dc00b18a500e60058b40806f002c59f40358016316a018c00b1761001e001800717b6188c5ef402f8702000a016c85716c900ae3628002805344ac001402799e6009c001851505fa44ac4948cf9003e00348b440238a76000a00dc3390d1e00cc2d780aa80231a1c34480948017000c2a680110006152c363833100f6002a00bc54d00050046001837f2256002c19881751cca053426693168017000c2818022801315140014005800e000e00180050016006c001c0030022000c00b80548007002c08d8009069a04f402e80030c4e00e402d80510146201c80a8059209a24348e24009803a0022012c0330acd008e1be855480031184000401f887e000200cc5730031005e003809e8013000c31386230052027c00440158a9600d4005c00b0005001600180050017188c00440058a220e6c01f4003800600d4002801f009a008c023800b009e07fc29884b10081002e0018005008604b2001c01500a6002c00f804d00460e94001802f009d000e00180190046007c02683a5000a142400b40038046007c0268003009e00741c380bb101a001400f804d00460c5400bc5310081000e00284f10d4e008c00f804d074a002c021839b014214c406280031c6e00b420b8387031a127c0c7813e802b18a4004400b802e013c00f804d006e0014015804703fe004400e8387007a045400a800a802f0014021812d00150016002800b002204f4002800b006a011c025801f009a008c02787070ef61d64286826e800b007c026802300920ea4345801d070e001402b803a800b00741c3801f009a008c02483a9000a00640218031018a0152002c025008e012c00b800b00aa00140128047003e013402781ff0092007c02680c70045005e04f80230096007c0268037002200741c3805f002e01c488d8059074a0cec2d686870089017e00f804d004a011c027805703fe00f2012c025005700d40054025804a013c011801f009a0e94015802f818a09ba012c04b0046007c02683a5030600bc13740098012009202ec0091fb500ae004802a80b7002410e4059801201aa02bc00904490156004806c80a70024669405180122772027c00914f501360048c688097002467d40498012303a023c0091a7d010e00489be8083002468c403980122bba01bc009163100a60048a96804700246ab401f8012008c365805b003e29ec014802100d9007e004801f0032355c17b8c0e803f0024353802307261b2c02d801f0ae201b2011c0090456002401186cb002e1ff47b24023801200741c3801b044a355c60780230d1600ea00dc079002300247b2400d8c120002005c22b0013004401b837b015e002400581ad047a3c6c006400b8132002c55786271821002e0068009035a08f493a400984320024574862719dd002601c8041022a002401b807d04220dec0bd853901ce018c00d800a808300741ec40399c52003600e82190072003404c8f3109aa007482f805680730104288801d0072331a006c01d070e420c02082190a220032020ce9b003a0864020800d009a3f5a020c01d04324a3459f804d1fa100fe9b8812c8023150c008403989a60042014c6a9022d0096014802518be061c01c40299a72353c0148d0f180a499c2f84029980a00fc5398d4f075a1a2c29880291a9e33c408e803a807f353c60283ad0d1600a419d802518be0104298801919e2011490a88070ed6359c30d8d4a804b0094014403989aa08ca012c3c11a9e037419d80391a1e1a2420786c10626201c40687590ed602ec99b92b514e608f414e82b9004a2c4201cc03f00320f046a78535007229cc0988786807f0f046a780dd007e343c344804314e600745cc80bb101a1b0201fcd4f0782037401483c1008600fc45c831102fa160409840438082317c01cc0391a9d01063538573072a1b2c00f403f94e60474678803f0a7e34e201fca73023a33c483581ff0962353a01ec2c70252382a01dc1af0dd21d5a01ccc05003a0e940ce8b99242a498c8cc8807101a08f4162876b1622048c0a0402f823a22e2014c01d1731008e60783ad1aad004e4328007002600446244013804631240148c450132007459c8c4b0c56369c55b87f10eb21dac3148c25266e06bc11e8012805331240338ab70c4e311a011ca13003a2ce462485431eb20272001c0030599008600191bc803f000c35d4011801200dc4c78009003a1a6c04f823d0022026435187f10eb24cdc7eb4011847a002401a80990d461fc43ac801d20be0142005c1f1021d002601b800b0a7e072c0109007003e13fc00080111372072c5fc837b0011007e298800b8016008474d83d880130cc40e58c070cfe233400f839f001205340e681f911463c1436c80d30646300200fc67f24d1004674d8209047a072c0108011003d00861bd80ae803f002c0e5801f00ae01745cd401f8016072c26a8f308033007c00380190042007c01185450139008e00f80190042313c0308baf00e600a2010c3c1003e018401083a9076e0e04913854b23aa456a010c021003e01841c0854d2256151429d800117e6020c5eb4021803e001c030802100463f8468e40238a96007a010c02f003f006401b802280333a6c00f80390032008400f817e8073152c00c4033881a0002017c00717e1008601a8d24803300740108b2700c2015c7f080188043) (ReplayFast.packedGroup 4 0x178005000e00a400c80230022005c00a80010026000c004803f0076006c0184009a2da00cc01a801f10de1cfc405800b053d000e00e8039006e007c019907e800300740078751002e001c00780330032000c32f802b004600540148009004247943d387a10e3a00945fd82f9001a0002012d1ab0dbd00860198be50c560ce43148af30fb632bc0108a528013005c003800f0066008c004802922da02540068213001e005c0038033004645b4311862b0006197c0158af917d2008419c87db14ad003e00380290032008c00880170012003c5f38c01003e41fc437873f1016010c14f400f800e00a400c80230022005c00e800f172a2ddc00f908b070621ba007c0470031001e0118015001200640078007007a00741d4802d008e00f200cc04b002e012400c8025001a00ac00180410012336c5f68033067218ac74c8afb0b7200843ed8a5a804b008c68840198012006460386231821006600b80270096005400b8e17023a0ce4024801f0052000c32f802514ea013400c8045200d013628a8263203a459a025c01d0ea22e6a024c0291a92188c6a9404786720ea48cc926304c20962021c0430066002a001d2270005011622780028017002c2fd4043801604ba020c695000500fe0058c548027)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33684 : (runProg 6 (evenMask 217) (s33684,get4 s33684 0) p33684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h47 h54 h64 h76 h84 h91 h93 h104 h108 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s33684 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R Z7006 u47 47),(R u1 Z4 1)⟩,⟨Z778,(R Z4959 u91 91),Z778,Z778⟩,⟨(R u65 Z1701 65),(R Z5494 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2663 u116 116),Z6252,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4246,(R Z7248 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z999 84),(R Z5193 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1893,(R Z5671 u127 127),Z1893,Z1893⟩,⟨(R u57 Z3020 57),(R Z6524 u47 47),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4463,Z7577,(R u1 Z402 1)⟩,⟨(R u71 Z1163 71),(R Z5288 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,Z5790,Z2136,Z2136⟩,⟨Z3382,(R Z6746 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z606,Z4650,(R Z7784 u47 47),Z606⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5391,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2428,Z6004,Z2428,Z2428⟩,⟨Z3619,Z6856,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4063 u91 91),Z7056,(R u65 Z24 65)⟩,⟨(R u1 Z814 1),(R Z4990 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1754,(R Z5597 u127 127),Z1754,Z1754⟩,⟨(R Z2745 u61 61),(R Z6310 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z293,Z4291,Z7300,Z293⟩,⟨(R u29 Z1032 29),(R Z5212 u91 91),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u104 Z1951 104),(R Z5703 u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6576,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4510 u127 127),(R Z7615 u47 47),(R Z462 u12 12)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5316 u91 91),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u108 Z2221 108),Z5821,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3445,(R Z6776 u47 47),Z3445,Z3445⟩⟩,⟨⟨Z654,Z4686,Z654,Z654⟩,⟨(R u29 Z1554 29),(R Z5413 u117 117),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u108 Z2487 108),Z6058,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3707,Z6890,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4100,Z7100,(R u1 Z40 1)⟩,⟨Z882,Z5010,Z882,Z882⟩,⟨Z1787,Z5617,Z1787,Z1787⟩,⟨(R (R Z2877 u117 117) u127 127),Z6380,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4330 u91 91),(R Z7380 u47 47),(R u71 Z322 71)⟩,⟨(R u54 Z1083 54),Z5247,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u71 Z2016 71),Z5733,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z6646 u116 116),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z486,Z4566,(R Z7665 u116 116),Z486⟩,⟨(R u57 Z1250 57),Z5347,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2282 108),(R (R Z5849 u117 117) u127 127),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3503,Z6806,Z3503,Z3503⟩⟩,⟨⟨Z692,(R (R Z4719 u117 117) u127 127),Z692,Z692⟩,⟨Z1606,(R Z5447 u91 91),Z1606,Z1606⟩,⟨(R u54 Z2561 54),Z6120,(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3758,Z6924,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4208,(R Z7155 u47 47),(R u7 (R u1 Z99 1) 7)⟩,⟨Z908,Z5031,Z908,Z908⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5642 u127 127),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u121 Z2955 121),Z6452,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4427,Z7454,(R u7 Z340 7)⟩,⟨(R Z1126 u118 118),(R Z5267 u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2083,Z5766,Z2083,Z2083⟩,⟨Z3328,Z6719,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z578 76),Z4603,(R (R Z7745 u28 28) u47 47),(R u76 Z578 76)⟩,⟨Z1339,Z5371,Z1339,Z1339⟩,⟨Z2339,Z5964,Z2339,Z2339⟩,⟨Z3572,Z6832,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z722 7),Z4939,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1656,(R (R Z5472 u91 91) u127 127),Z1656,Z1656⟩,⟨Z2620,(R Z6194 u28 28),Z2620,Z2620⟩,⟨Z3830,(R Z6969 u116 116),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3883,Z7016,(R u1 Z12 1)⟩,⟨(R Z783 u12 12),(R Z4964 u91 91),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1723,(R (R Z5499 u91 91) u117 117),Z1723,Z1723⟩,⟨Z2669,Z6264,Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4255 u91 91),Z7258,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1007 84),Z5198,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1899,Z5678,Z1899,Z1899⟩,⟨(R u57 Z3030 57),(R Z6536 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4468 u127 127),(R Z7590 u28 28),(R u65 Z421 65)⟩,⟨(R u71 Z1171 71),(R Z5294 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5801 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3388,Z6752,Z3388,Z3388⟩⟩,⟨⟨Z621,(R Z4658 u117 117),(R Z7796 u116 116),Z621⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z5396 u127 127),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨Z2449,(R Z6020 u47 47),Z2449,Z2449⟩,⟨Z3644,Z6862,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4074,Z7061,(R u65 Z28 65)⟩,⟨(R u1 Z827 1),Z4995,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1758,Z5601,Z1758,Z1758⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6322,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z297,(R Z4300 u117 117),Z7323,Z297⟩,⟨(R u29 Z1041 29),(R Z5216 u91 91),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R u104 Z1961 104),(R Z5713 u117 117),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 Z3195 126),(R Z6594 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4530,Z7622,(R u76 Z470 76)⟩,⟨Z1222,(R Z5320 u91 91),Z1222,Z1222⟩,⟨Z2241,(R Z5828 u117 117),Z2241,Z2241⟩,⟨Z3454,Z6784,Z3454,Z3454⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4692 u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1560,(R Z5432 u91 91),Z1560,Z1560⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6068,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3713,Z6894,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4107 u117 117),(R Z7118 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z892 84),Z5015,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1794,Z5623,Z1794,Z1794⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6404,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4343 u91 91),(R Z7409 u116 116),(R u71 Z327 71)⟩,⟨(R u54 Z1095 54),Z5253,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u71 Z2022 71),Z5741,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6666 u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4571,(R Z7691 u28 28),(R Z514 u12 12)⟩,⟨(R u121 Z1271 121),Z5354,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z5856 u127 127),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3519,Z6810,Z3519,Z3519⟩⟩,⟨⟨Z699,Z4921,Z699,Z699⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5453 u91 91) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2573 54),(R Z6132 u28 28),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3763,Z6934,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4216,(R (R Z7170 u47 47) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z917,Z5037,Z917,Z917⟩,⟨(R u104 Z1851 104),(R Z5648 u117 117),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2959 121),Z6468,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4434,(R Z7466 u116 116),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),Z5271,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2097 57),Z5772,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3341,Z6724,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z583 76),Z4623,(R (R Z7752 u28 28) u116 116),(R u76 Z583 76)⟩,⟨(R Z1363 u28 28),Z5375,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2346,Z5976,Z2346,Z2346⟩,⟨Z3589,(R Z6840 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z740 71),Z4943,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),(R (R Z5477 u91 91) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,Z6206,Z2635,Z2635⟩,⟨Z3839,Z6976,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3935,(R Z7024 u47 47),(R u1 Z16 1)⟩,⟨(R u76 Z796 76),Z4981,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1734,(R (R (R Z5505 u91 91) u117 117) u127 127),Z1734,Z1734⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z6282 u47 47),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨Z247,Z4267,(R Z7276 u116 116),Z247⟩,⟨(R u84 Z1017 84),Z5202,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1921 u117 117),(R Z5686 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z3034 57),(R Z6548 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4484,(R Z7596 u28 28),(R u65 Z431 65)⟩,⟨Z1177,Z5301,Z1177,Z1177⟩,⟨Z2180,(R Z5806 u127 127),Z2180,Z2180⟩,⟨Z3415,Z6758,Z3415,Z3415⟩⟩,⟨⟨Z638,Z4667,(R (R Z7815 u47 47) u116 116),Z638⟩,⟨(R u126 Z1539 126),Z5401,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2453 u127 127),Z6030,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3651,(R Z6872 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4084,Z7073,(R u65 Z32 65)⟩,⟨(R u65 Z847 65),Z5000,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1762,Z5608,Z1762,Z1762⟩,⟨Z2836,(R Z6340 u47 47),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z314 7),(R Z4311 u127 127),(R Z7340 u47 47),(R u7 Z314 7)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5235,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1977,Z5719,Z1977,Z1977⟩,⟨(R u126 Z3202 126),Z6604,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z478 76),Z4548,(R Z7646 u28 28),(R u76 Z478 76)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R Z5326 u91 91) u127 127),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R Z5834 u117 117) u127 127),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3470,(R Z6790 u47 47),Z3470,Z3470⟩⟩,⟨⟨Z681,Z4702,Z681,Z681⟩,⟨Z1572,(R Z5436 u91 91),Z1572,Z1572⟩,⟨(R u57 Z2518 57),(R Z6090 u47 47),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3719,Z6900,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4116,(R Z7130 u28 28),(R u65 Z66 65)⟩,⟨Z899,Z5021,Z899,Z899⟩,⟨Z1815,(R Z5631 u127 127),Z1815,Z1815⟩,⟨(R u57 Z2947 57),Z6414,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4352 u91 91),(R Z7424 u28 28),(R u71 Z331 71)⟩,⟨Z1107,Z5258,Z1107,Z1107⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z5746 u127 127),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3318,(R (R Z6704 u47 47) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z519,Z4583,(R Z7710 u116 116),Z519⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5359 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2295,(R Z5864 u117 117),Z2295,Z2295⟩,⟨Z3547,Z6817,Z3547,Z3547⟩⟩,⟨⟨Z703,Z4926,Z703,Z703⟩,⟨Z1638,(R Z5459 u91 91),Z1638,Z1638⟩,⟨Z2596,(R Z6158 u47 47),Z2596,Z2596⟩,⟨Z3789,Z6939,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4227,Z7181,(R (R Z162 u12 12) u20 20)⟩,⟨(R Z941 u20 20),(R Z5043 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 Z1859 108),Z5657,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2963 121),Z6492,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4448,Z7492,(R u104 (R u71 Z369 71) 104)⟩,⟨(R u7 Z1141 7),(R Z5276 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),Z5777,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3355,Z6730,Z3355,Z3355⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4632,(R (R (R Z7766 u28 28) u47 47) u116 116),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u76 Z1432 76),(R Z5381 u127 127),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u126 Z2382 126),Z5986,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3595,(R (R Z6846 u28 28) u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z748 71),(R Z4948 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1675 1),(R Z5482 u91 91),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2655,(R Z6224 u47 47),Z2655,Z2655⟩,⟨Z3859,Z6985,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4055,Z7037,(R u65 Z20 65)⟩,⟨(R u76 Z801 76),Z4985,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1744,Z5589,Z1744,Z1744⟩,⟨(R u54 Z2725 54),Z6296,(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨Z270,Z4279,Z7295,Z270⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5207 u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1931,(R Z5694 u117 117),Z1931,Z1931⟩,⟨(R (R Z3069 u91 91) u127 127),(R (R Z6564 u28 28) u116 116),(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨Z450,(R Z4497 u117 117),Z7605,Z450⟩,⟨(R Z1206 u56 56),(R Z5308 u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z5812 u117 117),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3427,Z6766,Z3427,Z3427⟩⟩,⟨⟨(R Z650 u93 93),Z4674,(R Z7832 u116 116),(R Z650 u93 93)⟩,⟨(R u126 Z1545 126),Z5406,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R (R Z2479 u40 40) u44 44) u47 47) u64 64),Z6044,(R (R (R (R Z2479 u40 40) u44 44) u47 47) u64 64),(R (R (R (R Z2479 u40 40) u44 44) u47 47) u64 64)⟩,⟨Z3665,Z6886,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4092,(R Z7080 u116 116),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),Z5004,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1768,Z5612,Z1768,Z1768⟩,⟨(R Z2848 u56 56),Z6360,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4320 u91 91),Z7363,(R u71 Z318 71)⟩,⟨Z1077,Z5241,Z1077,Z1077⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5725,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 Z3209 126),Z6628,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z482 76),Z4555,Z7654,(R u76 Z482 76)⟩,⟨(R u57 Z1239 57),Z5343,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5841,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3491,Z6797,Z3491,Z3491⟩⟩,⟨⟨Z687,(R Z4707 u127 127),Z687,Z687⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),(R Z5441 u91 91),(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,⟨(R u121 Z2547 121),Z6100,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3737,Z6919,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4195 u91 91),(R Z7142 u47 47),(R u65 Z70 65)⟩,⟨(R u84 Z904 84),Z5027,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1821,(R Z5637 u127 127),Z1821,Z1821⟩,⟨(R u121 Z2951 121),(R Z6438 u47 47),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4367 u91 91) u127 127),(R Z7444 u28 28),(R u7 Z335 7)⟩,⟨Z1116,Z5262,Z1116,Z1116⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5759,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3323,Z6714,Z3323,Z3323⟩⟩,⟨⟨(R Z545 u91 91),Z4592,(R Z7735 u28 28),(R Z545 u91 91)⟩,⟨Z1331,Z5364,Z1331,Z1331⟩,⟨(R (R Z2320 u46 46) u61 61),Z5954,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3564,Z6823,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z710 7),Z4932,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1649,(R Z5466 u91 91),Z1649,Z1649⟩,⟨(R (R Z2612 u116 116) u118 118),Z6180,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3821,(R Z6961 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4235,(R Z7217 u28 28),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z950 84),(R Z5050 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1879,Z5666,Z1879,Z1879⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6506,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4453 u117 117),(R (R Z7529 u28 28) u116 116),(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),(R Z5281 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),(R Z5782 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3373,Z6740,Z3373,Z3373⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z4643,(R Z7774 u116 116),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u76 Z1436 76),(R Z5386 u117 117),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u126 Z2390 126),Z5994,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3614,Z6850,Z3614,Z3614⟩⟩,⟨⟨Z758,(R Z4954 u91 91),Z758,Z758⟩,⟨(R u65 Z1694 65),(R Z5488 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,Z6236,Z2659,Z2659⟩,⟨Z3863,(R (R Z6998 u28 28) u47 47),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R Z7007 u116 116),(R u1 Z5 1)⟩,⟨(R Z779 u12 12),(R Z4960 u91 91),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1704 65),(R (R Z5495 u91 91) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2664 u116 116),(R Z6256 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4247,(R Z7250 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1001 84),Z5195,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1894,Z5674,Z1894,Z1894⟩,⟨(R u57 Z3021 57),(R Z6526 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4464,(R Z7578 u28 28),(R u1 Z405 1)⟩,⟨(R u71 Z1165 71),Z5290,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2145,Z5794,Z2145,Z2145⟩,⟨Z3384,Z6748,Z3384,Z3384⟩⟩,⟨⟨(R u29 Z609 29),Z4651,(R Z7785 u116 116),(R u29 Z609 29)⟩,⟨(R u29 Z1458 29),Z5392,(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨Z2438,Z6006,Z2438,Z2438⟩,⟨Z3620,Z6857,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4064 u91 91),(R Z7058 u28 28),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),Z4991,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1755,Z5598,Z1755,Z1755⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6312 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z294,Z4292,Z7301,Z294⟩,⟨(R u29 Z1034 29),(R Z5213 u91 91),(R u29 Z1034 29),(R u29 Z1034 29)⟩,⟨(R u104 Z1952 104),(R (R Z5704 u117 117) u127 127),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6580,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z463 u12 12),Z4514,(R Z7616 u116 116),(R Z463 u12 12)⟩,⟨(R u120 Z1217 120),(R Z5317 u91 91),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u108 Z2222 108),(R Z5824 u117 117),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3446,Z6780,Z3446,Z3446⟩⟩,⟨⟨Z657,Z4687,Z657,Z657⟩,⟨(R u29 Z1555 29),(R (R Z5414 u117 117) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u104 Z2488 104),Z6060,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3708,(R Z6891 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4102,(R Z7105 u116 116),(R u1 Z41 1)⟩,⟨Z884,(R Z5011 u127 127),Z884,Z884⟩,⟨Z1788,Z5618,Z1788,Z1788⟩,⟨(R u120 (R u104 Z2912 104) 120),(R Z6390 u47 47),(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4334 u91 91),(R Z7385 u47 47),(R u71 Z324 71)⟩,⟨Z1088,Z5248,Z1088,Z1088⟩,⟨(R u71 Z2018 71),(R Z5734 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z6648 u116 116),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z491,Z4567,(R Z7671 u116 116),Z491⟩,⟨(R u57 (R u29 Z1253 29) 57),(R Z5348 u117 117),(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z5852 u127 127),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3505,Z6807,Z3505,Z3505⟩⟩,⟨⟨Z693,(R (R Z4720 u117 117) u127 127),Z693,Z693⟩,⟨Z1614,(R Z5448 u91 91),Z1614,Z1614⟩,⟨(R u54 Z2566 54),Z6124,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3759,Z6925,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4210,(R Z7156 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z909,Z5034,Z909,Z909⟩,⟨(R u104 Z1845 104),(R Z5643 u117 117),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z2956 121),(R Z6456 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4428,(R Z7458 u47 47),(R u7 Z342 7)⟩,⟨(R Z1127 u118 118),Z5268,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2086 57),(R Z5767 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3333,Z6720,Z3333,Z3333⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4614,(R (R Z7746 u28 28) u116 116),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1340,(R Z5372 u127 127),Z1340,Z1340⟩,⟨Z2342,Z5968,Z2342,Z2342⟩,⟨Z3574,Z6833,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z733 71),Z4940,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1657,(R Z5473 u91 91),Z1657,Z1657⟩,⟨Z2623,(R Z6196 u28 28),Z2623,Z2623⟩,⟨Z3833,(R Z6972 u28 28),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3885,(R Z7019 u47 47),(R u1 Z13 1)⟩,⟨(R u76 Z785 76),(R (R Z4965 u91 91) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1724,(R Z5501 u91 91),Z1724,Z1724⟩,⟨Z2674,Z6266,Z2674,Z2674⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4256 u91 91),Z7265,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1008 84),Z5199,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1902,(R Z5679 u127 127),Z1902,Z1902⟩,⟨(R u57 Z3031 57),(R Z6538 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4470,(R Z7591 u28 28),(R u65 Z422 65)⟩,⟨(R u71 Z1172 71),(R Z5297 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5802,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3390,(R Z6754 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z626,(R Z4659 u117 117),Z7797,Z626⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z5397,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R Z2450 u127 127),(R Z6022 u116 116),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3645,Z6863,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4076,Z7062,(R u65 Z29 65)⟩,⟨(R u65 Z840 65),Z4996,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1759,Z5602,Z1759,Z1759⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6324,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4306,Z7325,(R u7 Z304 7)⟩,⟨Z1046,(R Z5217 u91 91),Z1046,Z1046⟩,⟨(R u104 Z1963 104),Z5715,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 Z3198 126),(R Z6596 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z472,Z4535,(R (R Z7630 u47 47) u116 116),Z472⟩,⟨(R u120 Z1223 120),(R Z5321 u91 91),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u108 Z2269 108),Z5830,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3456,Z6785,Z3456,Z3456⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4694 u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u29 Z1564 29),(R Z5433 u91 91),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6074,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3715,Z6895,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4108 u117 117),Z7121,(R u65 Z62 65)⟩,⟨(R u84 Z894 84),(R Z5017 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1805,(R Z5624 u127 127),Z1805,Z1805⟩,⟨(R u57 Z2940 57),Z6408,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4347 u91 91),(R Z7413 u28 28),(R u71 Z328 71)⟩,⟨Z1103,(R Z5254 u117 117),Z1103,Z1103⟩,⟨(R u71 Z2023 71),(R Z5742 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6668 u116 116),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4575 u117 117),(R (R Z7695 u28 28) u116 116),(R Z515 u12 12)⟩,⟨(R (R Z1282 u91 91) u93 93),Z5356,(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z5858 u117 117),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3521,Z6811,Z3521,Z3521⟩⟩,⟨⟨Z700,(R Z4922 u91 91),Z700,Z700⟩,⟨Z1633,(R Z5454 u91 91),Z1633,Z1633⟩,⟨Z2576,Z6134,Z2576,Z2576⟩,⟨Z3764,Z6935,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4220,(R Z7172 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z928,(R Z5038 u117 117),Z928,Z928⟩,⟨(R u108 Z1853 108),(R (R Z5649 u117 117) u127 127),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2960 121),Z6472,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4440,(R Z7471 u47 47),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1135 7),Z5272,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2099 57),(R Z5773 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3351,Z6725,Z3351,Z3351⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4628,(R Z7753 u28 28),(R u108 (R u76 Z585 76) 108)⟩,⟨(R Z1364 u28 28),Z5376,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2347,Z5980,Z2347,Z2347⟩,⟨Z3591,(R Z6841 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z742 71),Z4944,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),(R Z5479 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2637,Z6208,Z2637,Z2637⟩,⟨Z3840,(R Z6979 u47 47),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3947,(R Z7025 u116 116),(R u1 Z17 1)⟩,⟨(R u76 Z797 76),Z4982,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1735,(R (R Z5508 u91 91) u127 127),Z1735,Z1735⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z6284 u47 47),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨Z267,Z4274,(R (R Z7290 u47 47) u116 116),Z267⟩,⟨(R (R u84 Z1018 84) u116 116),Z5203,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1922 u117 117),Z5687,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z3046 121),(R (R Z6558 u28 28) u47 47),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z436,Z4486,Z7597,Z436⟩,⟨Z1182,(R Z5302 u127 127),Z1182,Z1182⟩,⟨Z2187,(R Z5807 u117 117),Z2187,Z2187⟩,⟨Z3422,(R Z6761 u47 47),Z3422,Z3422⟩⟩,⟨⟨(R Z646 u93 93),Z4668,(R Z7817 u116 116),(R Z646 u93 93)⟩,⟨(R u126 Z1541 126),(R Z5402 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2454,Z6032,Z2454,Z2454⟩,⟨Z3656,(R Z6883 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4086,Z7074,(R u65 Z33 65)⟩,⟨(R u65 Z849 65),(R Z5001 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1764,Z5609,Z1764,Z1764⟩,⟨Z2837,Z6348,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z315 7),(R Z4312 u127 127),(R Z7353 u28 28),(R u7 Z315 7)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5236,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1990 7),Z5720,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3203 126),(R Z6618 u47 47),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4551 u127 127),(R (R Z7649 u28 28) u47 47),(R u76 Z479 76)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5340,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u108 Z2274 108),(R Z5837 u127 127),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3471,(R Z6791 u116 116),Z3471,Z3471⟩⟩,⟨⟨Z683,Z4703,Z683,Z683⟩,⟨Z1578,(R Z5437 u91 91),Z1578,Z1578⟩,⟨(R u121 Z2535 121),(R Z6092 u47 47),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3722,Z6901,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4120 u127 127),(R Z7131 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z901 84),Z5022,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1816,Z5632,Z1816,Z1816⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6416,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4356 u91 91) u117 117),(R Z7432 u116 116),(R u71 Z332 71)⟩,⟨Z1108,Z5259,Z1108,Z1108⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z5748 u117 117),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨Z3319,(R Z6708 u47 47),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z520 76),Z4584,(R Z7716 u116 116),(R u76 Z520 76)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5361,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R Z5865 u117 117) u127 127),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3548,(R Z6819 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z704,Z4927,Z704,Z704⟩,⟨Z1639,(R (R Z5460 u91 91) u117 117),Z1639,Z1639⟩,⟨(R (R Z2607 u116 116) u118 118),Z6168,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3799,Z6940,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4230,Z7193,(R Z163 u12 12)⟩,⟨(R Z942 u20 20),Z5045,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z5659 u117 117),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u121 Z2964 121),(R Z6496 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4450,Z7494,(R u104 (R u71 Z370 71) 104)⟩,⟨(R u7 Z1143 7),Z5278,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),(R Z5778 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3357,Z6732,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z589 76),(R Z4634 u117 117),(R (R Z7767 u28 28) u47 47),(R u76 Z589 76)⟩,⟨Z1433,Z5382,Z1433,Z1433⟩,⟨(R u126 Z2384 126),Z5988,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3596,(R Z6847 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z749 71),Z4950,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1678 1),(R Z5483 u91 91),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2656,(R Z6226 u116 116),Z2656,Z2656⟩,⟨Z3860,(R Z6992 u28 28),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4056,Z7046,(R u65 Z21 65)⟩,⟨(R u76 Z803 76),Z4986,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1746,Z5591,Z1746,Z1746⟩,⟨(R u54 Z2726 54),Z6300,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨Z287,Z4283,(R Z7297 u28 28),Z287⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5209 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u54 Z1934 54),Z5696,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z3071,(R Z6568 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z457,(R Z4498 u117 117),(R Z7609 u47 47),Z457⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5309 u117 117) u127 127),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z5813 u117 117) u127 127),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3428,(R Z6769 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z651 u93 93),Z4675,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u126 Z1546 126),(R Z5407 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),Z6048,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3668,Z6887,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4095,Z7083,(R u1 Z37 1)⟩,⟨(R u65 Z856 65),Z5006,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1770,(R Z5613 u117 117),Z1770,Z1770⟩,⟨(R Z2850 u56 56),(R Z6364 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4322 u91 91),Z7364,(R u71 Z319 71)⟩,⟨Z1079,Z5242,Z1079,Z1079⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5728 u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6632,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z483,Z4559,(R Z7657 u47 47),Z483⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5344,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z5842 u127 127),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3498,Z6798,Z3498,Z3498⟩⟩,⟨⟨Z689,(R Z4708 u127 127),Z689,Z689⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5443 u91 91),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u121 Z2548 121),Z6104,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3739,Z6920,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4196 u91 91),Z7145,(R u65 Z71 65)⟩,⟨(R u84 Z905 84),(R Z5028 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1822,Z5638,Z1822,Z1822⟩,⟨(R u121 Z2952 121),(R Z6440 u47 47),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4368 u91 91) u127 127),(R Z7446 u28 28),(R u7 Z336 7)⟩,⟨Z1119,Z5263,Z1119,Z1119⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z5760 u127 127),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3324,Z6715,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z573 76),Z4594,(R (R Z7738 u28 28) u47 47),(R u76 Z573 76)⟩,⟨Z1336,Z5366,Z1336,Z1336⟩,⟨Z2330,Z5956,Z2330,Z2330⟩,⟨Z3566,(R Z6826 u47 47),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z713 7),(R Z4933 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1653,(R Z5467 u91 91),Z1653,Z1653⟩,⟨Z2613,Z6184,Z2613,Z2613⟩,⟨Z3823,Z6964,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4236,Z7220,(R u84 (R u76 Z184 76) 84)⟩,⟨(R Z969 u91 91),(R Z5052 u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1883,Z5667,Z1883,Z1883⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6508,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4455 u117 117),Z7532,(R u1 Z396 1)⟩,⟨(R u7 Z1149 7),(R Z5284 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2125 121),(R Z5784 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3375,Z6741,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z593 76),Z4644,(R Z7779 u47 47),(R u76 Z593 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5388,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u126 Z2391 126),Z5996,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3615,(R Z6853 u47 47),Z3615,Z3615⟩⟩,⟨⟨Z762,(R Z4955 u91 91),Z762,Z762⟩,⟨(R u65 Z1695 65),(R Z5489 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2660 u116 116),Z6240,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3864,(R (R Z6999 u28 28) u116 116),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,Z7009,(R u1 Z6 1)⟩,⟨(R Z780 u12 12),(R Z4961 u91 91),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1712,(R Z5497 u91 91),Z1712,Z1712⟩,⟨Z2665,Z6258,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4248,(R (R Z7254 u28 28) u47 47),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1002 84),Z5196,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1895,Z5675,Z1895,Z1895⟩,⟨(R u57 Z3022 57),Z6532,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4466 u127 127),(R Z7588 u28 28),(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),(R Z5291 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5795 u127 127),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3385,Z6749,Z3385,Z3385⟩⟩,⟨⟨(R u29 Z615 29),Z4654,(R (R Z7794 u47 47) u116 116),(R u29 Z615 29)⟩,⟨(R u29 Z1461 29),(R Z5393 u117 117),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2440,Z6008,Z2440,Z2440⟩,⟨Z3633,(R Z6860 u47 47),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4071,Z7059,(R u65 Z26 65)⟩,⟨(R u1 Z823 1),Z4992,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1756,Z5599,Z1756,Z1756⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6314,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z295,Z4295,Z7313,Z295⟩,⟨Z1036,(R Z5214 u91 91),Z1036,Z1036⟩,⟨(R u104 Z1954 104),Z5710,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z3119 u116 116),(R Z6590 u47 47),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u76 Z467 76),Z4523,Z7617,(R u76 Z467 76)⟩,⟨(R u84 Z1219 84),(R Z5318 u91 91),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2224 108),Z5826,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3451,Z6782,Z3451,Z3451⟩⟩,⟨⟨Z663,Z4688,Z663,Z663⟩,⟨(R u29 Z1557 29),(R Z5417 u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u104 Z2489 104),(R Z6062 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3710,Z6892,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4103,Z7107,(R u1 Z42 1)⟩,⟨(R Z887 u20 20),Z5013,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1789,Z5619,Z1789,Z1789⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6392 u47 47),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4340 u91 91),(R Z7396 u47 47),(R u71 Z325 71)⟩,⟨(R u54 Z1089 54),Z5249,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u71 Z2019 71),Z5738,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6652,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z493,Z4568,Z7672,Z493⟩,⟨(R u57 (R u29 Z1254 29) 57),Z5350,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z5853 u117 117),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3506,(R Z6808 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z695,(R Z4730 u127 127),Z695,Z695⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5450 u91 91) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2567 54),Z6128,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3760,Z6926,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4212,Z7157,(R u7 (R u1 Z101 1) 7)⟩,⟨Z910,(R Z5035 u127 127),Z910,Z910⟩,⟨(R u108 Z1846 108),Z5645,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2957 121),Z6460,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4429,(R Z7459 u116 116),(R u71 Z361 71)⟩,⟨(R Z1128 u118 118),Z5269,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u57 Z2089 57),Z5768,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3337,(R Z6721 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4615,(R Z7748 u28 28),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1355,Z5373,Z1355,Z1355⟩,⟨Z2344,Z5970,Z2344,Z2344⟩,⟨Z3575,(R Z6837 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z736 71),Z4941,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1658,(R Z5474 u91 91),Z1658,Z1658⟩,⟨Z2632,Z6200,Z2632,Z2632⟩,⟨Z3835,Z6973,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3886,(R Z7020 u116 116),(R u1 Z14 1)⟩,⟨(R u76 Z790 76),Z4979,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1726,(R (R Z5502 u91 91) u127 127),Z1726,Z1726⟩,⟨Z2680,Z6268,Z2680,Z2680⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4263,(R Z7270 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1010 84),Z5200,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1919,Z5682,Z1919,Z1919⟩,⟨(R u57 Z3032 57),(R Z6542 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4474,(R (R Z7594 u28 28) u47 47),(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),Z5298,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2164 108),(R Z5803 u117 117),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3412,Z6756,Z3412,Z3412⟩⟩,⟨⟨Z629,(R Z4660 u117 117),Z7802,Z629⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5398,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R Z2451 u127 127),Z6026,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3647,(R Z6866 u47 47),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4082,Z7070,(R u65 Z30 65)⟩,⟨(R u65 Z843 65),Z4997,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1760,Z5603,Z1760,Z1760⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6328,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z305 7),Z4307,(R Z7329 u47 47),(R u7 Z305 7)⟩,⟨(R Z1070 u93 93),(R (R Z5218 u91 91) u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u104 Z1965 104),(R Z5716 u127 127),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u126 Z3199 126),Z6600,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z473,(R Z4540 u117 117),Z7634,Z473⟩,⟨(R u120 Z1224 120),(R (R Z5323 u91 91) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 Z2270 108),(R Z5831 u127 127),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3458,Z6786,Z3458,Z3458⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4695 u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u29 Z1566 29),(R Z5434 u91 91),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2507,Z6076,Z2507,Z2507⟩,⟨Z3716,(R Z6898 u47 47),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4114,(R Z7126 u116 116),(R u65 Z63 65)⟩,⟨Z895,Z5019,Z895,Z895⟩,⟨Z1813,Z5625,Z1813,Z1813⟩,⟨(R u57 Z2941 57),(R Z6410 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4348 u91 91),Z7416,(R u71 Z329 71)⟩,⟨Z1104,Z5256,Z1104,Z1104⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z5743 u117 117),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u126 Z3306 126),Z6672,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z516 u12 12),(R Z4576 u117 117),(R Z7702 u47 47),(R Z516 u12 12)⟩,⟨Z1288,Z5357,Z1288,Z1288⟩,⟨(R u108 (R u76 Z2288 76) 108),(R (R Z5859 u117 117) u127 127),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3545,Z6812,Z3545,Z3545⟩⟩,⟨⟨Z701,Z4924,Z701,Z701⟩,⟨Z1635,(R Z5455 u91 91),Z1635,Z1635⟩,⟨(R u54 Z2579 54),Z6136,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3776,Z6937,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4224,Z7173,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z938 u20 20),(R Z5041 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z5652 u127 127),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u121 Z2961 121),(R Z6484 u47 47),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4442,(R Z7472 u116 116),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u7 Z1137 7),(R Z5273 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2100 57),Z5774,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3352,(R Z6728 u47 47),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z586 76),Z4630,(R (R Z7756 u28 28) u47 47),(R u76 Z586 76)⟩,⟨(R Z1365 u28 28),(R Z5378 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2377 126),Z5982,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3593,(R Z6842 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z745 71),Z4946,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),(R (R Z5480 u91 91) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,Z6212,Z2651,Z2651⟩,⟨Z3854,(R Z6980 u116 116),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3955,(R (R Z7034 u47 47) u116 116),(R u1 Z18 1)⟩,⟨Z798,Z4983,Z798,Z798⟩,⟨Z1741,Z5587,Z1741,Z1741⟩,⟨(R u54 Z2722 54),(R Z6288 u116 116),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z268,Z4275,(R Z7292 u116 116),Z268⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5204 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1923 u117 117),(R Z5689 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z3047 121),(R (R Z6560 u28 28) u47 47),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z440,Z4490,(R Z7602 u47 47),Z440⟩,⟨(R Z1203 u20 20),(R Z5303 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2189,Z5809,Z2189,Z2189⟩,⟨Z3424,(R Z6762 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z647,(R Z4670 u127 127),(R Z7821 u116 116),Z647⟩,⟨(R u126 Z1542 126),Z5403,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u47 47) u64 64),Z6036,(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u47 47) u64 64),(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3661,Z6884,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4087,Z7075,(R u65 Z34 65)⟩,⟨(R u65 Z851 65),Z5002,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z5610,Z1765,Z1765⟩,⟨Z2838,Z6352,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z316 7),(R Z4318 u91 91),(R Z7355 u28 28),(R u7 Z316 7)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5237,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R Z5721 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3205 126),(R Z6620 u47 47),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4552 u127 127),(R (R Z7650 u28 28) u116 116),(R u76 Z480 76)⟩,⟨(R u120 Z1228 120),Z5341,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5838,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3472,Z6792,Z3472,Z3472⟩⟩,⟨⟨Z684,Z4704,Z684,Z684⟩,⟨(R (R Z1600 u91 91) u93 93),(R Z5438 u91 91),(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,⟨(R u121 Z2541 121),(R Z6094 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3733,Z6910,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4191,(R (R Z7135 u28 28) u116 116),(R u65 Z68 65)⟩,⟨(R u84 Z902 84),Z5023,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1817,Z5633,Z1817,Z1817⟩,⟨(R u121 Z2949 121),Z6424,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4362 u91 91),Z7437,(R u71 Z333 71)⟩,⟨Z1110,Z5260,Z1110,Z1110⟩,⟨(R u120 (R u104 Z2070 104) 120),(R (R Z5749 u117 117) u127 127),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨Z3321,(R Z6712 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z523 76),(R Z4587 u127 127),(R Z7733 u28 28),(R u76 Z523 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5362 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z5868 u127 127),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3550,Z6820,Z3550,Z3550⟩⟩,⟨⟨Z705,Z4928,Z705,Z705⟩,⟨Z1640,(R (R Z5463 u91 91) u127 127),Z1640,Z1640⟩,⟨(R (R Z2608 u116 116) u118 118),Z6172,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3800,(R Z6944 u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4232,Z7195,(R Z164 u20 20)⟩,⟨Z943,(R Z5046 u127 127),Z943,Z943⟩,⟨Z1871,(R Z5662 u127 127),Z1871,Z1871⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6498,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z387,Z4451,Z7503,Z387⟩,⟨(R u7 Z1145 7),Z5279,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),(R Z5779 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3359,Z6733,Z3359,Z3359⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z4635 u117 117),(R (R Z7768 u28 28) u116 116),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5383,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u126 Z2386 126),(R Z5990 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3609,Z6848,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z751 71),(R Z4951 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),(R (R Z5484 u91 91) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2657,(R Z6228 u116 116),Z2657,Z2657⟩,⟨Z3861,(R Z6994 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4059,(R Z7051 u116 116),(R u65 Z22 65)⟩,⟨Z808,(R Z4987 u117 117),Z808,Z808⟩,⟨Z1750,Z5592,Z1750,Z1750⟩,⟨(R u54 Z2729 54),Z6304,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z288,Z4284,Z7298,Z288⟩,⟨Z1023,(R Z5210 u91 91),Z1023,Z1023⟩,⟨(R u54 Z1943 54),(R Z5697 u127 127),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6572,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z459,(R Z4500 u117 117),(R Z7610 u116 116),Z459⟩,⟨(R u120 Z1212 120),(R Z5312 u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2213 u44 44),Z5817,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3441,Z6772,Z3441,Z3441⟩⟩,⟨⟨Z652,(R Z4678 u117 117),Z652,Z652⟩,⟨(R Z1547 u93 93),Z5410,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u104 Z2482 104),Z6052,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3670,Z6888,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4098,Z7084,(R u1 Z38 1)⟩,⟨Z864,Z5007,Z864,Z864⟩,⟨Z1771,Z5615,Z1771,Z1771⟩,⟨(R u120 Z2857 120),Z6368,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4324 u91 91),Z7370,(R u71 Z320 71)⟩,⟨(R u54 Z1080 54),(R Z5243 u117 117),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5731 u127 127),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z6642 u47 47),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z484,Z4560,(R Z7658 u116 116),Z484⟩,⟨(R u57 Z1244 57),Z5345,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2280 108),Z5845,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3500,Z6800,Z3500,Z3500⟩⟩,⟨⟨Z690,(R Z4715 u117 117),Z690,Z690⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5444 u91 91),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2556 u117 117),Z6108,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3741,(R Z6922 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z88,Z4204,(R Z7150 u116 116),Z88⟩,⟨(R u84 Z906 84),Z5029,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1828,(R Z5639 u117 117),Z1828,Z1828⟩,⟨(R u121 Z2953 121),(R Z6444 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4422,(R (R Z7450 u28 28) u47 47),(R u7 Z337 7)⟩,⟨(R Z1124 u118 118),(R Z5264 u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5761,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3325,Z6716,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z575 76),Z4595,(R (R Z7739 u28 28) u116 116),(R u76 Z575 76)⟩,⟨Z1337,Z5367,Z1337,Z1337⟩,⟨Z2334,Z5960,Z2334,Z2334⟩,⟨Z3569,(R Z6829 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z716 7),Z4935,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1654,(R Z5468 u91 91),Z1654,Z1654⟩,⟨Z2614,Z6188,Z2614,Z2614⟩,⟨Z3824,Z6965,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R Z4238 u117 117),(R Z7224 u47 47),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z997 84),(R (R Z5053 u117 117) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1885,(R Z5668 u117 117),Z1885,Z1885⟩,⟨Z3018,Z6512,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z398 1),(R Z4456 u117 117),(R Z7568 u28 28),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),Z5286,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),(R (R Z5785 u117 117) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3376,Z6742,Z3376,Z3376⟩⟩,⟨⟨Z599,(R Z4647 u127 127),(R Z7780 u116 116),Z599⟩,⟨(R u84 Z1438 84),(R Z5389 u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2393 126),Z5998,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3616,(R Z6854 u116 116),Z3616,Z3616⟩⟩,⟨⟨Z773,(R Z4956 u91 91),Z773,Z773⟩,⟨(R u65 Z1698 65),(R (R Z5490 u91 91) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2661 u116 116),Z6244,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3866,Z7002,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3882,(R Z7014 u116 116),(R u1 Z7 1)⟩,⟨Z782,(R (R Z4962 u91 91) u117 117),Z782,Z782⟩,⟨Z1713,(R (R Z5498 u91 91) u127 127),Z1713,Z1713⟩,⟨Z2668,Z6260,Z2668,Z2668⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4252 u127 127),(R (R Z7255 u28 28) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1004 84),Z5197,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1897,(R Z5676 u117 117),Z1897,Z1897⟩,⟨(R u57 Z3029 57),(R Z6534 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4467 u127 127),(R Z7589 u28 28),(R u65 Z418 65)⟩,⟨(R u71 Z1169 71),Z5292,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5796,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3386,Z6751,Z3386,Z3386⟩⟩,⟨⟨(R u29 Z618 29),Z4655,(R Z7795 u47 47),(R u29 Z618 29)⟩,⟨(R u29 Z1464 29),Z5395,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R Z2448 u127 127),(R Z6018 u47 47),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3642,(R Z6861 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4072,Z7060,(R u65 Z27 65)⟩,⟨(R u1 Z825 1),Z4993,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1757,Z5600,Z1757,Z1757⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6316,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z296,Z4296,(R Z7322 u28 28),Z296⟩,⟨(R u29 Z1038 29),(R Z5215 u91 91),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z1957,Z5711,Z1957,Z1957⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6592 u47 47),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z469 76),Z4524,(R Z7621 u116 116),(R u76 Z469 76)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5319 u91 91),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2233,(R Z5827 u127 127),Z2233,Z2233⟩,⟨Z3452,(R Z6783 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4691 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1558,(R Z5431 u91 91),Z1558,Z1558⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6064 u28 28),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3712,Z6893,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4104,(R Z7108 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z891 84),Z5014,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1791,(R Z5621 u117 117),Z1791,Z1791⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6400,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4342 u91 91),Z7404,(R u71 Z326 71)⟩,⟨(R u54 Z1092 54),Z5252,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u71 Z2021 71),(R Z5739 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3303 126),(R Z6664 u47 47),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z509,Z4570,(R Z7676 u116 116),Z509⟩,⟨(R u121 Z1270 121),(R Z5351 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2285 108),Z5855,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3517,Z6809,Z3517,Z3517⟩⟩,⟨⟨Z696,(R Z4732 u127 127),Z696,Z696⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5452 u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2572 54),(R Z6130 u28 28),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3762,(R Z6929 u47 47),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4215,(R Z7161 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z915,Z5036,Z915,Z915⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z5646 u127 127),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u121 Z2958 121),Z6464,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4431,Z7461,(R u71 Z362 71)⟩,⟨Z1129,Z5270,Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R Z5770 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3339,Z6723,Z3339,Z3339⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z4618 u127 127),(R (R Z7751 u28 28) u47 47),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1358,Z5374,Z1358,Z1358⟩,⟨Z2345,Z5972,Z2345,Z2345⟩,⟨Z3579,(R Z6839 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z739 71),Z4942,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1659,(R Z5475 u91 91),Z1659,Z1659⟩,⟨Z2634,Z6202,Z2634,Z2634⟩,⟨Z3837,Z6975,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3931,Z7021,(R u1 Z15 1)⟩,⟨(R u76 Z795 76),Z4980,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1729,(R (R Z5504 u91 91) u117 117),Z1729,Z1729⟩,⟨(R (R Z2689 u20 20) u56 56),Z6272,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4266,(R Z7275 u47 47),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1013 84),Z5201,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1920 u117 117),Z5685,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3033 57),(R Z6544 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4478,(R (R Z7595 u28 28) u116 116),(R u65 Z430 65)⟩,⟨(R u71 Z1175 71),(R Z5299 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2177 108),Z5805,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3413,Z6757,Z3413,Z3413⟩⟩,⟨⟨Z632,Z4666,(R Z7806 u116 116),Z632⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R Z5399 u117 117),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R Z2452 u127 127),Z6028,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3649,Z6868,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4083,(R Z7072 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R Z4998 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1761,(R Z5604 u117 117),Z1761,Z1761⟩,⟨Z2825,(R Z6338 u47 47),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z306 7),Z4308,Z7336,(R u7 Z306 7)⟩,⟨(R Z1072 u117 117),(R (R Z5221 u91 91) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1975 u118 118),Z5718,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 Z3200 126),Z6602,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z476,Z4547,(R Z7643 u28 28),Z476⟩,⟨(R u84 Z1225 84),(R Z5325 u91 91),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 Z2271 108),(R Z5833 u117 117),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3469,Z6787,Z3469,Z3469⟩⟩,⟨⟨Z680,(R Z4696 u117 117),Z680,Z680⟩,⟨Z1571,(R Z5435 u91 91),Z1571,Z1571⟩,⟨(R u57 Z2509 57),Z6080,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3718,(R Z6899 u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4115,(R Z7128 u28 28),(R u65 Z65 65)⟩,⟨Z897,(R Z5020 u127 127),Z897,Z897⟩,⟨Z1814,Z5626,Z1814,Z1814⟩,⟨(R u57 Z2945 57),(R Z6412 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4350 u91 91),(R Z7421 u116 116),(R u71 Z330 71)⟩,⟨Z1105,(R Z5257 u127 127),Z1105,Z1105⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5745,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z3317,(R (R Z6702 u47 47) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z518 u12 12),Z4582,Z7705,(R Z518 u12 12)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5358,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2289 108),(R Z5862 u127 127),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3546,(R Z6816 u116 116),Z3546,Z3546⟩⟩,⟨⟨Z702,Z4925,Z702,Z702⟩,⟨Z1637,(R Z5458 u91 91),Z1637,Z1637⟩,⟨(R Z2584 u58 58),Z6148,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3787,Z6938,Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z141,Z4226,Z7179,Z141⟩,⟨(R Z940 u20 20),Z5042,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1857 104),Z5656,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2962 121),(R Z6488 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4447,(R Z7491 u28 28),(R u71 Z368 71)⟩,⟨(R u7 Z1139 7),Z5275,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2112 121),(R Z5775 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3353,(R Z6729 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z4631,(R (R Z7757 u28 28) u116 116),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u84 Z1431 84),Z5380,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2380 126),Z5984,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3594,(R (R Z6845 u28 28) u47 47),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z746 71),Z4947,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1674 1),(R Z5481 u91 91),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2652,(R Z6222 u47 47),Z2652,Z2652⟩,⟨Z3858,Z6983,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3967,(R Z7035 u47 47),(R u65 Z19 65)⟩,⟨Z800,Z4984,Z800,Z800⟩,⟨Z1743,Z5588,Z1743,Z1743⟩,⟨(R u54 Z2723 54),Z6292,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z269,Z4278,Z7294,Z269⟩,⟨(R (R u84 Z1020 84) u116 116),Z5206,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1924,(R Z5692 u127 127),Z1924,Z1924⟩,⟨(R u121 Z3058 121),(R (R Z6562 u28 28) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z446,Z4494,(R Z7603 u116 116),Z446⟩,⟨(R (R Z1205 u20 20) u56 56),Z5305,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2204,(R Z5810 u127 127),Z2204,Z2204⟩,⟨Z3425,Z6764,Z3425,Z3425⟩⟩,⟨⟨(R Z649 u93 93),(R Z4671 u127 127),Z7822,(R Z649 u93 93)⟩,⟨(R u126 Z1544 126),(R Z5404 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),Z6040,(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3663,Z6885,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z35,Z4091,Z7076,Z35⟩,⟨(R u65 Z853 65),Z5003,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1767,Z5611,Z1767,Z1767⟩,⟨Z2839,Z6356,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z317 7),(R Z4319 u91 91),(R (R Z7359 u28 28) u47 47),(R u7 Z317 7)⟩,⟨Z1076,Z5238,Z1076,Z1076⟩,⟨(R u7 Z1996 7),(R Z5724 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3206 126),(R Z6622 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4554,Z7653,(R u76 Z481 76)⟩,⟨Z1235,Z5342,Z1235,Z1235⟩,⟨(R u108 Z2276 108),(R Z5839 u117 117),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3488,(R Z6796 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z686,(R Z4706 u127 127),Z686,Z686⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R Z5439 u91 91) u117 117),(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,⟨(R u121 Z2542 121),(R Z6096 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3735,(R Z6915 u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4192,Z7138,(R u65 Z69 65)⟩,⟨(R u84 Z903 84),(R Z5025 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1818,(R Z5634 u117 117),Z1818,Z1818⟩,⟨(R u121 Z2950 121),Z6428,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z334,(R Z4364 u91 91),(R Z7442 u116 116),Z334⟩,⟨Z1114,Z5261,Z1114,Z1114⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5755,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨Z3322,Z6713,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z526 76),(R Z4588 u127 127),(R Z7734 u28 28),(R u76 Z526 76)⟩,⟨Z1320,Z5363,Z1320,Z1320⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R Z5871 u117 117) u127 127),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3563,Z6822,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z707 7),Z4931,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1642,(R Z5465 u91 91),Z1642,Z1642⟩,⟨(R Z2611 u118 118),Z6176,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3806,Z6950,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4234,(R Z7200 u116 116),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z947 84),Z5049,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1876,Z5665,Z1876,Z1876⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6500,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4452,Z7513,(R u1 Z389 1)⟩,⟨(R u7 Z1146 7),Z5280,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2121 121),Z5781,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3372,Z6735,Z3372,Z3372⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z4636 u117 117),Z7769,(R u108 (R u76 Z591 76) 108)⟩,⟨(R u84 Z1435 84),Z5384,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2388 126),(R Z5992 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3613,Z6849,Z3613,Z3613⟩⟩,⟨⟨Z754,(R Z4953 u91 91),Z754,Z754⟩,⟨(R u65 Z1692 65),(R (R Z5487 u91 91) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,Z6232,Z2658,Z2658⟩,⟨Z3862,(R Z6995 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4060,Z7055,(R u65 Z23 65)⟩,⟨Z811,Z4989,Z811,Z811⟩,⟨Z1752,(R Z5594 u117 117),Z1752,Z1752⟩,⟨Z2735,Z6308,Z2735,Z2735⟩⟩,⟨⟨Z290,Z4286,Z7299,Z290⟩,⟨(R u29 Z1025 29),(R Z5211 u91 91),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5698 u117 117),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6574,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),Z4506,Z7612,(R Z461 u12 12)⟩,⟨(R u84 Z1213 84),(R Z5314 u91 91),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 Z2220 108),(R Z5819 u117 117),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3443,Z6773,Z3443,Z3443⟩⟩,⟨⟨Z653,(R Z4680 u117 117),Z653,Z653⟩,⟨Z1553,(R Z5411 u127 127),Z1553,Z1553⟩,⟨(R u108 (R u104 Z2485 104) 108),Z6056,(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,⟨Z3672,Z6889,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4099,(R Z7097 u28 28),(R u1 Z39 1)⟩,⟨Z873,(R Z5008 u117 117),Z873,Z873⟩,⟨Z1773,(R Z5616 u127 127),Z1773,Z1773⟩,⟨(R u120 Z2858 120),Z6374,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4328 u91 91),Z7377,(R u71 Z321 71)⟩,⟨Z1082,(R Z5246 u127 127),Z1082,Z1082⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5732,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6644 u47 47),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z485,Z4562,Z7660,Z485⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5346,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z5848 u117 117),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3501,(R Z6804 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z691,(R Z4716 u117 117),Z691,Z691⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),(R Z5445 u91 91),(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,⟨Z2560,Z6112,Z2560,Z2560⟩,⟨Z3756,Z6923,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4206,Z7152,(R u7 (R u1 Z89 1) 7)⟩,⟨Z907,Z5030,Z907,Z907⟩,⟨Z1834,Z5641,Z1834,Z1834⟩,⟨(R u121 Z2954 121),Z6448,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4424,(R (R Z7451 u28 28) u116 116),(R u7 Z339 7)⟩,⟨(R Z1125 u118 118),Z5266,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u104 Z2078 104),Z5762,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3326,Z6718,Z3326,Z3326⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4602,(R Z7741 u28 28),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1338,(R Z5369 u117 117),Z1338,Z1338⟩,⟨Z2336,Z5962,Z2336,Z2336⟩,⟨Z3570,Z6831,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z719 7),(R Z4937 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1655,(R (R Z5469 u91 91) u117 117),Z1655,Z1655⟩,⟨Z2619,Z6192,Z2619,Z2619⟩,⟨Z3825,(R Z6968 u47 47),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z194,(R Z4240 u117 117),(R Z7225 u116 116),Z194⟩,⟨(R u84 Z998 84),(R Z5056 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1888,Z5670,Z1888,Z1888⟩,⟨(R u57 Z3019 57),(R Z6522 u47 47),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4462,Z7571,(R u1 Z401 1)⟩,⟨(R u71 Z1161 71),Z5287,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),(R Z5788 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3378,(R Z6745 u47 47),Z3378,Z3378⟩⟩,⟨⟨(R u29 Z605 29),(R Z4648 u127 127),Z7781,(R u29 Z605 29)⟩,⟨(R u76 Z1439 76),Z5390,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2394 126),Z6002,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3618,Z6855,Z3618,Z3618⟩⟩,⟨⟨Z774,(R Z4958 u91 91),Z774,Z774⟩,⟨(R u65 Z1700 65),(R Z5492 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2662 u116 116),Z6248,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3868,Z7003,Z3868,Z3868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33684 ok33684)
