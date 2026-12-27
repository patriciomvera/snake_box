import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s41037 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309873) (lf 90117) (lf 90117)) (node (lf 121506572181645) (lf 8855473069064303984668) (lf 121506572181645) (lf 121506572181645)) (node (lf 450585) (lf 8855401042256591503444) (lf 450585) (lf 450585)) (node (lf 14832853205) (lf 792723701350400036) (lf 14832853205) (lf 14832853205))) (node (node (lf 106507) (lf 1026915279751708683) (lf 106507) (lf 106507)) (node (lf 55528894341157) (lf 6863008545114027376684) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369609413) (lf 1080992561483350122) (lf 15369609413) (lf 15369609413)) (lf 57731139018789)) (node (node (lf 11879587985) (lf 6715317487938654404632) (lf 11879587985) (lf 11879587985)) (node (lf 3288670217) (lf 8043735278220454035508) (lf 3288670217) (lf 3288670217)) (node (lf 43985633099844) (lf 6125039685380314759180) (lf 43985633099844) (lf 43985633099844)) (lf 16175177933)) (node (node (lf 1677910037) (lf 8634085116382599184408) (lf 1677910037) (lf 1677910037)) (node (lf 7449600047) (lf 8634040096878999814198) (lf 7449600047) (lf 7449600047)) (node (lf 118761551593620) (lf 8191237155624174780436) (lf 118761551593620) (lf 118761551593620)) (lf 2105581))) (node (node (node (lf 1204359) (lf 3195211) (lf 1204359) (lf 1204359)) (node (lf 6375858207) (lf 8412526037910170271784) (lf 6375858207) (lf 6375858207)) (node (lf 4161232922) (lf 8855473099850629562452) (lf 4161232922) (lf 4161232922)) (node (lf 6510338079) (lf 7969786166841337839658) (lf 6510338079) (lf 6510338079))) (node (node (lf 112710479126669) (lf 1026919677798285323) (lf 112710479126669) (lf 112710479126669)) (node (lf 99517413499013) (lf 8265096202707324796972) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768159698950) (lf 5903651732698609958920) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 57731273252903)) (node (node (lf 46732801155093) (lf 6715389545532692463640) (lf 46732801155093) (lf 46732801155093)) (node (lf 58827831877675) (lf 8486484157588052852788) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465223) (lf 7453250294686092181516) (lf 5436465223) (lf 5436465223)) (lf 132507192090855)) (node (node (lf 84122774184073) (lf 8633850931400998748188) (lf 84122774184073) (lf 84122774184073)) (node (lf 7583703085) (lf 8855464076158700388406) (lf 7583703085) (lf 7583703085)) (node (lf 119311441649815) (lf 7453340372176197894166) (lf 119311441649815) (lf 119311441649815)) (lf 3252619))) (node (node (node (lf 10000343173) (lf 3342697) (lf 10000343173) (lf 10000343173)) (node (lf 6509830173) (lf 8264979106917989695528) (lf 6509830173) (lf 6509830173)) (node (lf 105015911309471) (lf 8855473100950141190230) (lf 105015911309471) (lf 105015911309471)) (node (lf 1008928926708908190) (lf 8781532989073698357310) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 385035) (lf 100064618807350) (lf 385035) (lf 385035)) (node (lf 88859811120682653817520134) (lf 1035922480349102124) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118760544960648) (lf 7453367386077380771848) (lf 118760544960648) (lf 118760544960648)) (lf 66527500754985)) (node (node (lf 117108525670533) (lf 810731503863889944) (lf 117108525670533) (lf 117108525670533)) (node (lf 1053944579064422562) (lf 8855491096656953032756) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 53331750412365) (lf 8781505939988143390732) (lf 53331750412365) (lf 53331750412365)) (lf 62129856716849)) (node (node (lf 50029859676187) (lf 8264961085922410414108) (lf 50029859676187) (lf 50029859676187)) (node (lf 1080961229026295952) (lf 8855401027962940342330) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 66526426865689) (lf 7453232287984164061210) (lf 66526426865689) (lf 66526426865689)) (lf 3260687))) (node (node (node (lf 1368199) (lf 819740903148535836) (lf 1368199) (lf 1368199)) (node (lf 1335331) (lf 1026913082071089192) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 1080983765390327898) (lf 5033746499) (lf 5033746499)) (node (lf 123709890961569) (lf 1071961172301643838) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 927837191354318982) (lf 1026943867054456843) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 26940786663461) (lf 8264979113515059462196) (lf 26940786663461) (lf 26940786663461)) (node (lf 129206375243971) (lf 666609716033650700) (lf 129206375243971) (lf 129206375243971)) (lf 60480320782378)) (node (node (lf 87421443301523) (lf 7896161310237346398232) (lf 87421443301523) (lf 87421443301523)) (node (lf 130304007577741) (lf 8412634131997808754742) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839151171) (lf 7305631310497920057364) (lf 5839151171) (lf 5839151171)) (lf 811091)) (node (node (lf 981886983952621714) (lf 8634031075386093895708) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12148048020) (lf 8265105227498765598796) (lf 12148048020) (lf 12148048020)) (node (lf 52232909840411) (lf 8191210140623480274976) (lf 52232909840411) (lf 52232909840411)) (lf 3195173)))) (node (node (node (node (lf 286727) (lf 3326265) (lf 286727) (lf 286727)) (node (lf 990878240020267148) (lf 6641602578033813061672) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 434217) (lf 8486484175180238897236) (lf 434217) (lf 434217)) (node (lf 15101305037) (lf 7453340379872779288612) (lf 15101305037) (lf 15101305037))) (node (node (lf 1155085) (lf 94566053412871) (lf 1155085) (lf 1155085)) (node (lf 95119098552483) (lf 8264961094718503436332) (lf 95119098552483) (lf 95119098552483)) (node (lf 15369543813) (lf 6272523563778688778248) (lf 15369543813) (lf 15369543813)) (lf 57181383196708)) (node (node (lf 5570207763) (lf 8486204919017992585240) (lf 5570207763) (lf 5570207763)) (node (lf 97318121824421) (lf 8634031088580233429044) (lf 97318121824421) (lf 97318121824421)) (node (lf 121509793849541) (lf 7305631306099873546252) (lf 121509793849541) (lf 121509793849541)) (lf 15906480301)) (node (node (lf 1677910025) (lf 1026904285978066968) (lf 1677910025) (lf 1677910025)) (node (lf 16040468655) (lf 8412697182392592056374) (lf 16040468655) (lf 16040468655)) (node (lf 52232775721031) (lf 999880487445594132) (lf 52232775721031) (lf 52232775721031)) (lf 7986864223))) (node (node (node (lf 1597587) (lf 3293521) (lf 1597587) (lf 1597587)) (node (lf 14966595743) (lf 810740299956912168) (lf 14966595743) (lf 14966595743)) (node (lf 12819325083) (lf 1080980466855444564) (lf 12819325083) (lf 12819325083)) (node (lf 6376054815) (lf 7969849217236121141290) (lf 6376054815) (lf 6376054815))) (node (node (lf 112711552835717) (lf 1080962875676033076) (lf 112711552835717) (lf 112711552835717)) (node (lf 6641602578041397330052) (lf 8855392013067104190508) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14430101703) (lf 720650714149552136) (lf 14430101703) (lf 14430101703)) (lf 131407143297191)) (node (node (lf 99516071190675) (lf 774702706844860440) (lf 99516071190675) (lf 99516071190675)) (node (lf 102816082665643) (lf 8412724202890844700724) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989323) (lf 765688909446594572) (lf 6375989323) (lf 6375989323)) (lf 132507192058031)) (node (node (lf 119307280507017) (lf 7822230220953321111580) (lf 119307280507017) (lf 119307280507017)) (node (lf 91882494582086001678942224) (lf 1035927977907241014) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 118761685827734) (lf 8781505945485701529622) (lf 118761685827734) (lf 118761685827734)) (lf 3178761))) (node (node (node (lf 11074117765) (lf 3342703) (lf 11074117765) (lf 11074117765)) (node (lf 123705863954589) (lf 8265096200508301541416) (lf 123705863954589) (lf 123705863954589)) (node (lf 105015844126878) (lf 8412724223781565628506) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332690018385) (lf 891817186803892286) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 647215) (lf 1080976068271767563) (lf 647215) (lf 647215)) (node (lf 127004935774371) (lf 7527091336166825705524) (lf 127004935774371) (lf 127004935774371)) (node (lf 14497120392) (lf 74773770665992) (lf 14497120392) (lf 14497120392)) (lf 66528037642281)) (node (node (lf 7822122132367603810436) (lf 7896026202248525037592) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 24741897609229) (lf 7822257256844736544822) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395921) (lf 8191264172823892541452) (lf 53331750395921) (lf 53331750395921)) (lf 62129789599792)) (node (node (lf 85232590957989897410068490) (lf 8855256896282189807644) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1482915) (lf 1008908579166224442) (lf 1482915) (lf 1482915)) (node (lf 14564384981) (lf 7969849208440028119066) (lf 14564384981) (lf 14564384981)) (lf 3227927))) (node (node (node (lf 9739988966106397196292) (lf 1053928083772227612) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11208532131) (lf 1080956277599633448) (lf 11208532131) (lf 11208532131)) (node (lf 111063963566275) (lf 1026943868396666976) (lf 111063963566275) (lf 111063963566275)) (node (lf 9445746397716005191840) (lf 111057654382666) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 5435957261) (lf 1053967664244621323) (lf 5435957261) (lf 5435957261)) (node (lf 3288670247) (lf 8855274923874838855732) (lf 3288670247) (lf 3288670247)) (node (lf 129207314800843) (lf 8781316788803793485836) (lf 129207314800843) (lf 129207314800843)) (lf 130307900137643)) (node (node (lf 118208171548823) (lf 8855392002071987912728) (lf 118208171548823) (lf 118208171548823)) (node (lf 1062944631225090188) (lf 7896161326730020814902) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972369477) (lf 720657311219318804) (lf 48933972369477) (lf 48933972369477)) (lf 8121147479)) (node (node (lf 15944730714125) (lf 963856090218020892) (lf 15944730714125) (lf 15944730714125)) (node (lf 3691307031) (lf 1008918474770874444) (lf 3691307031) (lf 3691307031)) (node (lf 51683154018330) (lf 7969876233336327274528) (lf 51683154018330) (lf 51683154018330)) (lf 3227943)))) (node (node (node (node (lf 286739) (lf 3227973) (lf 286739) (lf 286739)) (node (lf 2214846487) (lf 774711502937882664) (lf 2214846487) (lf 2214846487)) (node (lf 335897) (lf 8486511196778003169364) (lf 335897) (lf 335897)) (node (lf 14832738461) (lf 8781505953182282924068) (lf 14832738461) (lf 14832738461))) (node (node (lf 42334217805837) (lf 819754091852234763) (lf 42334217805837) (lf 42334217805837)) (node (lf 125905692565667) (lf 8855256905078282829868) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182341) (lf 5534689829625983565832) (lf 125908377182341) (lf 125908377182341)) (lf 15369535652)) (node (node (lf 1220755) (lf 6641584554839210524696) (lf 1220755) (lf 1220755)) (node (lf 792726454291169416) (lf 8265105214304626065460) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1062970472097464516) (lf 6272631652368769122316) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 7584211051)) (node (node (lf 2214797333) (lf 1080947481506611224) (lf 2214797333) (lf 2214797333)) (node (lf 12819226791) (lf 981884782378696758) (lf 12819226791) (lf 12819226791)) (node (lf 65427317907527) (lf 720658410730946582) (lf 65427317907527) (lf 65427317907527)) (lf 7919747134))) (node (node (node (lf 872488965) (lf 3277145) (lf 872488965) (lf 872488965)) (node (lf 12819095703) (lf 7896026211044618059816) (lf 12819095703) (lf 12819095703)) (node (lf 1564735) (lf 981902374564741206) (lf 1564735) (lf 1564735)) (node (lf 123710025195679) (lf 8191264189316566958122) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 918828891648401540) (lf 98964099989515) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8412526040113556504708) (lf 963864886311043116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044291) (lf 7453277314084833198088) (lf 127008023044291) (lf 127008023044291)) (lf 15503769766)) (node (node (lf 117110136283283) (lf 7822230218754297856024) (lf 117110136283283) (lf 117110136283283)) (node (lf 129205167038635) (lf 1008905280631341108) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449862223) (lf 7969786150348663422988) (lf 7449862223) (lf 7449862223)) (lf 1080995317913796782)) (node (node (lf 119307817394313) (lf 8412526031313100505116) (lf 119307817394313) (lf 119307817394313)) (node (lf 97318390276241) (lf 8855355991966666555450) (lf 97318390276241) (lf 97318390276241)) (node (lf 53332287348821) (lf 8191327228716233981974) (lf 53332287348821) (lf 53332287348821)) (lf 3293449))) (node (node (node (lf 13221798021) (lf 702645113813434392) (lf 13221798021) (lf 13221798021)) (node (lf 123705863938193) (lf 8634058103580927934504) (lf 123705863938193) (lf 123705863938193)) (node (lf 516129) (lf 1008926171352268890) (lf 516129) (lf 516129)) (node (lf 53332622901328) (lf 972881979022901310) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 1433745) (lf 1053958870097805396) (lf 1433745) (lf 1433745)) (node (lf 127005875298467) (lf 8264961099116549947444) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979639883) (lf 6051198665889813790732) (lf 58829979639883) (lf 58829979639883)) (lf 13282196226605860044840)) (node (node (lf 7822230220957885309060) (lf 8486322012608304431128) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 24741830492172) (lf 8486340043499488362550) (lf 24741830492172) (lf 24741830492172)) (node (lf 12396716465226540220432) (lf 5903633724897170210836) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 140753663541484)) (node (node (lf 120407060603027) (lf 8633913981795782049820) (lf 120407060603027) (lf 120407060603027)) (node (lf 1499283) (lf 1035930176930496570) (lf 1499283) (lf 1499283)) (node (lf 14564384921) (lf 7453223284083444187168) (lf 14564384921) (lf 14564384921)) (lf 3195163))) (node (node (node (lf 92919001325701) (lf 1026913080728420363) (lf 92919001325701) (lf 92919001325701)) (node (lf 1368227) (lf 7896017206044386557996) (lf 1368227) (lf 1368227)) (node (lf 11953940561512599404548) (lf 1053965466160939104) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 6913040483)) (node (node (lf 3288604689) (lf 126452897874022) (lf 3288604689) (lf 3288604689)) (node (lf 7046766631) (lf 8043699249423435006004) (lf 7046766631) (lf 7046766631)) (node (lf 1053962173398221003) (lf 675616915288408076) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 1071986469458493610)) (node (node (lf 118209782145171) (lf 8412679151501408124952) (lf 118209782145171) (lf 118209782145171)) (node (lf 3288719399) (lf 8486457137089800208438) (lf 3288719399) (lf 3288719399)) (node (lf 48384216547348) (lf 7231979442191768993812) (lf 48384216547348) (lf 48384216547348)) (lf 974903)) (node (node (lf 15944663597068) (lf 8412724189696705167388) (lf 15944663597068) (lf 15944663597068)) (node (lf 12282290327) (lf 1026932873280389196) (lf 12282290327) (lf 12282290327)) (node (lf 121510733373595) (lf 7010510435711887654948) (lf 121510733373595) (lf 121510733373595)) (lf 3162411)))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 1106053) (lf 1106053)) (node (lf 4228112411) (lf 7822230227550390878248) (lf 4228112411) (lf 4228112411)) (node (lf 11511308763640348606488) (lf 8486529211176512684116) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 6510338139) (lf 7969849215037097885734) (lf 6510338139) (lf 6510338139))) (node (node (lf 86321394720901) (lf 954862082686615563) (lf 86321394720901) (lf 86321394720901)) (node (lf 125905692598437) (lf 8486421102795223040044) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027664488512300269574) (lf 5903633718300100444168) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 57731273482311)) (node (node (lf 1220629) (lf 8412471985918548705304) (lf 1220629) (lf 1220629)) (node (lf 96768366002312) (lf 8855401024664405458996) (lf 96768366002312) (lf 96768366002312)) (node (lf 8707854107422429315212) (lf 738667311682322444) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449960551)) (node (node (lf 48930482233353) (lf 756690507358601244) (lf 48930482233353) (lf 48930482233353)) (node (lf 3288703017) (lf 8855446061760190873654) (lf 3288703017) (lf 3288703017)) (node (lf 4353827965996922093590) (lf 7010555464011580047382) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 17248944352))) (node (node (node (lf 2483134469) (lf 3178857) (lf 2483134469) (lf 2483134469)) (node (lf 1318945) (lf 8486322021404397453352) (lf 1318945) (lf 1318945)) (node (lf 516151) (lf 8855446079352376918102) (lf 516151) (lf 516151)) (node (lf 122610245099679) (lf 7305793463174249873470) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 253969) (lf 1008906381149601846) (lf 253969) (lf 253969)) (node (lf 56628540153895) (lf 1008900882584829996) (lf 56628540153895) (lf 56628540153895)) (node (lf 13356277897) (lf 7969849198544423469064) (lf 13356277897) (lf 13356277897)) (lf 66527500755045)) (node (node (lf 99516071190661) (lf 8412526029114077249560) (lf 99516071190661) (lf 99516071190661)) (node (lf 837765199746654370) (lf 1026919679140855860) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14966972615) (lf 7453340366678639755276) (lf 14966972615) (lf 14966972615)) (lf 1076488969238724782)) (node (node (lf 972861642219094152) (lf 810733702887145500) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 797232803100295312) (lf 8634031091878768312378) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53332287348761) (lf 7010483408616565243930) (lf 53332287348761) (lf 53332287348761)) (lf 3293453))) (node (node (node (lf 319495) (lf 954846692946640920) (lf 319495) (lf 319495)) (node (lf 1008894837821505688) (lf 1008898683561574440) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1597507) (lf 8855473103149164445786) (lf 1597507) (lf 1597507)) (node (lf 123710025212065) (lf 972881980096708670) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1695879) (lf 116556286296075) (lf 1695879) (lf 1695879)) (node (lf 8486322021408760414342) (lf 8855256909476329340980) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 113813212455107) (lf 7010429357724455305228) (lf 113813212455107) (lf 113813212455107)) (lf 61030076604459)) (node (node (lf 84023517438318590189256710) (lf 837753101628162072) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 95119232770189) (lf 7822338321638029361206) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 7305604288900155785236) (lf 6107603027) (lf 6107603027)) (lf 140753663541424)) (node (node (lf 120409073868947) (lf 8633995046589074866204) (lf 120409073868947) (lf 120409073868947)) (node (lf 1482805) (lf 8265096220299510841420) (lf 1482805) (lf 1482805)) (node (lf 15101272217) (lf 7010555469509138186272) (lf 15101272217) (lf 15101272217)) (lf 3178785))) (node (node (node (lf 10268844169) (lf 810742494416699403) (lf 10268844169) (lf 10268844169)) (node (lf 55528894275619) (lf 8486313016404165951532) (lf 55528894275619) (lf 55528894275619)) (node (lf 117111747289283) (lf 1053967665184194660) (lf 117111747289283) (lf 117111747289283)) (lf 7181459491)) (node (node (lf 10805715085) (lf 128650914381835) (lf 10805715085) (lf 10805715085)) (node (lf 57727649128485) (lf 8633995059783214399540) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388921925) (lf 7305604284502109274124) (lf 44535388921925) (lf 44535388921925)) (lf 15906726117)) (node (node (lf 7896026202252887867526) (lf 8265123213309972791320) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228243499) (lf 8043744286519220420662) (lf 4228243499) (lf 4228243499)) (node (lf 119311307415701) (lf 7969849205141493235732) (lf 119311307415701) (lf 119311307415701)) (lf 8121147497)) (node (node (lf 86322065875085) (lf 8634103132980131954716) (lf 86322065875085) (lf 86322065875085)) (node (lf 3691421737) (lf 1080976068808933452) (lf 3691421737) (lf 3691421737)) (node (lf 999920078253801626) (lf 7010555471708161441828) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326251))))) (node (node (node (node (node (lf 155653) (lf 3326257) (lf 155653) (lf 155653)) (node (lf 720662262378037388) (lf 1035913684256079900) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 991287) (lf 963886876543598676) (lf 991287) (lf 991287)) (node (lf 14832853197) (lf 8781442902787499622436) (lf 14832853197) (lf 14832853197))) (node (node (lf 221195) (lf 1035922479140667399) (lf 221195) (lf 221195)) (node (lf 55528894275589) (lf 7527091331768779194412) (lf 55528894275589) (lf 55528894275589)) (node (lf 13758931077) (lf 5460866824533992112136) (lf 13758931077) (lf 13758931077)) (lf 57181383442500)) (node (node (lf 792721505079361672) (lf 7895909108658213191704) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 7046832169) (lf 8265096207105371308084) (lf 7046832169) (lf 7046832169)) (node (lf 43985633099788) (lf 6272613637970259607564) (lf 43985633099788) (lf 43985633099788)) (lf 16175177901)) (node (node (lf 18143619768329) (lf 8855446045267516456984) (lf 18143619768329) (lf 18143619768329)) (node (lf 11879702699) (lf 8855401025763917086774) (lf 11879702699) (lf 11879702699)) (node (lf 120960574849172) (lf 8781532965983954173972) (lf 120960574849172) (lf 120960574849172)) (lf 2105565))) (node (node (node (lf 1335431) (lf 3178833) (lf 1335431) (lf 1335431)) (node (lf 10805829787) (lf 8486313014205142695976) (lf 10805829787) (lf 10805829787)) (node (lf 34088820228122) (lf 1035944470581657684) (lf 34088820228122) (lf 34088820228122)) (node (lf 6376087639) (lf 792726999885283370) (lf 6376087639) (lf 6376087639))) (node (node (lf 112711552868493) (lf 1035926877187244043) (lf 112711552868493) (lf 112711552868493)) (node (lf 125906229502117) (lf 8412670155297269645356) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893165251) (lf 6272586614173472079880) (lf 13893165251) (lf 13893165251)) (lf 61029808136231)) (node (node (lf 46731190509573) (lf 6862963498122637312024) (lf 46731190509573) (lf 46731190509573)) (node (lf 90067113590792198824411146) (lf 8634058110177997701172) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 765688907835981836) (lf 6376005711) (lf 6376005711)) (lf 132507192090831)) (node (node (lf 119307280507029) (lf 774704905868115996) (lf 119307280507029) (lf 119307280507029)) (node (lf 62125695672337) (lf 1026920778652483638) (lf 62125695672337) (lf 62125695672337)) (node (lf 122609976533143) (lf 7969849206241004863510) (lf 122609976533143) (lf 122609976533143)) (lf 3293443))) (node (node (node (lf 11074084997) (lf 3162479) (lf 11074084997) (lf 11074084997)) (node (lf 6509830169) (lf 837761897721184296) (lf 6509830169) (lf 6509830169)) (node (lf 860289795624386718) (lf 1035945570093285462) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1008928926440472734) (lf 7453376422963449479230) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 647179) (lf 100063611633675) (lf 647179) (lf 647179)) (node (lf 88859811120685952419553286) (lf 1053936878858616876) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13289160840) (lf 882780299124572168) (lf 13289160840) (lf 13289160840)) (lf 66528037642341)) (node (node (lf 117110136348821) (lf 6863008534118911098904) (lf 117110136348821) (lf 117110136348821)) (node (lf 1417261) (lf 1053941276905127988) (lf 1417261) (lf 1417261)) (node (lf 62127843434573) (lf 7453367388276404027404) (lf 62127843434573) (lf 62127843434573)) (lf 62129454063665)) (node (node (lf 32437539397651) (lf 8412535038512355262492) (lf 32437539397651) (lf 32437539397651)) (node (lf 1080961228892078224) (lf 963872582892437562) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 66526963769369) (lf 6494019610548032061466) (lf 66526963769369) (lf 66526963769369)) (lf 3293455))) (node (node (node (lf 1630343) (lf 954848891969896476) (lf 1630343) (lf 1630343)) (node (lf 2617548835) (lf 8855473075661373751336) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 8486529217773582450784) (lf 13356277955) (lf 13356277955)) (node (lf 141302345441441) (lf 999906875724660804) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1187857) (lf 1053965467167572064) (lf 1187857) (lf 1187857)) (node (lf 2751782949) (lf 8412553066105004310580) (lf 2751782949) (lf 2751782949)) (node (lf 129207314784459) (lf 7969660049559096819724) (lf 129207314784459) (lf 129207314784459)) (lf 58830449360938)) (node (node (lf 100615582834835) (lf 8265096191712208519192) (lf 100615582834835) (lf 100615582834835)) (node (lf 792728653582860428) (lf 8486421108292781178934) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839151123) (lf 720657309608706068) (lf 5839151123) (lf 5839151123)) (lf 7919648850)) (node (node (lf 1286173) (lf 954848890963263516) (lf 1286173) (lf 1286173)) (node (lf 1499191) (lf 963882478497087564) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 855771897110446112) (lf 50033349713947) (lf 50033349713947)) (lf 3227941)))) (node (node (node (node (lf 155659) (lf 3350935) (lf 155659) (lf 155659)) (node (lf 990879889489035404) (lf 6715389554328785485864) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 434201) (lf 8634058127770183745620) (lf 434201) (lf 434201)) (node (lf 15101304989) (lf 7969849213937586257956) (lf 15101304989) (lf 15101304989))) (node (node (lf 24740957921293) (lf 94567060668460) (lf 24740957921293) (lf 24740957921293)) (node (lf 99517145063587) (lf 8412535047308448284716) (lf 99517145063587) (lf 99517145063587)) (node (lf 125908377247941) (lf 7231754255613330292744) (lf 125908377247941) (lf 125908377247941)) (lf 130307497435301)) (node (node (lf 1812127763) (lf 8855139800492854706200) (lf 1812127763) (lf 1812127763)) (node (lf 92919941079177) (lf 8855392017465150701620) (lf 92919941079177) (lf 92919941079177)) (node (lf 112713566560397) (lf 7453205258689818394636) (lf 112713566560397) (lf 112713566560397)) (lf 8855504637150434525356)) (node (node (lf 48929945346057) (lf 8855473066865280729112) (lf 48929945346057) (lf 48929945346057)) (node (lf 11745452199) (lf 8486484158687564480566) (lf 11745452199) (lf 11745452199)) (node (lf 52232775720983) (lf 8191327227616722354196) (lf 52232775720983) (lf 52232775720983)) (lf 7986733119))) (node (node (node (lf 1597603) (lf 3342673) (lf 1597603) (lf 1597603)) (node (lf 10671579287) (lf 6863008542915004121128) (lf 10671579287) (lf 10671579287)) (node (lf 105015911211163) (lf 8412697199984778100822) (lf 105015911211163) (lf 105015911211163)) (node (lf 105784551419033653416149022) (lf 8191210146121038413866) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 112711552966797) (lf 1080962874132037643) (lf 112711552966797) (lf 112711552966797)) (node (lf 8412526040113757855906) (lf 954857687056285740) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15503843527) (lf 7453223270889304653832) (lf 15503843527) (lf 15503843527)) (lf 15973802182)) (node (node (lf 117108257235091) (lf 6715425574329711493144) (lf 117108257235091) (lf 117108257235091)) (node (lf 129204361732267) (lf 8486511179185817124916) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731147) (lf 8781415867995595816972) (lf 7449731147) (lf 7449731147)) (lf 131407411994831)) (node (node (lf 88520954912905) (lf 7896017197248293535772) (lf 88520954912905) (lf 88520954912905)) (node (lf 97318524526761) (lf 8855491097756464660534) (lf 97318524526761) (lf 97318524526761)) (node (lf 999917878962077846) (lf 7453367393773962166294) (lf 999917878962077846) (lf 999917878962077846)) (lf 3211529))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 123705863954585) (lf 954855488033030184) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015575691422) (lf 8486511200076538052698) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332690018337) (lf 8781541996272953114686) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 81605370723245044590002182) (lf 1008922873824018516) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 100617059377319) (lf 7822239241346715402292) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 5534689831825006821388) (lf 1663051) (lf 1663051)) (lf 13282196226605860044900)) (node (node (lf 7822230220957885309074) (lf 8043600154838469885976) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 26941055082509) (lf 7896044233139708969014) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418129) (lf 909804097522712588) (lf 62127843418129) (lf 62127843418129)) (lf 62129386946608)) (node (node (lf 102815008792731) (lf 819740902141902876) (lf 102815008792731) (lf 102815008792731)) (node (lf 1482899) (lf 8855464078357723643962) (lf 1482899) (lf 1482899)) (node (lf 119311441764505) (lf 8191210137324945391642) (lf 119311441764505) (lf 119311441764505)) (lf 3277079))) (node (node (node (lf 9740061023700435124228) (lf 774711497837576203) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11476967587) (lf 6715425585324827770924) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 8855473106447699329120) (lf 1613893) (lf 1613893)) (node (lf 1153045214564941984) (lf 972888577166475338) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 2214731785) (lf 1080989262411497479) (lf 2214731785) (lf 2214731785)) (node (lf 26940786663433) (lf 837768494790950964) (lf 26940786663433) (lf 26940786663433)) (node (lf 129207314768067) (lf 6272568601973985820684) (lf 129207314768067) (lf 129207314768067)) (lf 131407411765419)) (node (node (lf 118209782161559) (lf 954846691940007960) (lf 118209782161559) (lf 118209782161559)) (node (lf 1062946280693858444) (lf 8043735279319965663286) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 46734814781461) (lf 7010510426915794632724) (lf 46734814781461) (lf 46734814781461)) (lf 8121147447)) (node (node (lf 18143888187405) (lf 8412697168098940895260) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638307581975) (lf 8486529206778466173004) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033282596890) (lf 8191237162221244547104) (lf 50033282596890) (lf 50033282596890)) (lf 3260711)))) (node (node (node (node (lf 548883) (lf 3162439) (lf 548883) (lf 548883)) (node (lf 4228128799) (lf 6715425583125804515368) (lf 4228128799) (lf 4228128799)) (node (lf 991273) (lf 8634085149367948017748) (lf 991273) (lf 991273)) (node (lf 8265136760400524181660) (lf 7453277330577507614758) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 80999653353768227677749252) (lf 918833285130780679) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125906229436579) (lf 819749698234925100) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670172895966150788) (lf 5682263782215928414216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 129757741613220)) (node (node (lf 10403111059) (lf 6715371531134182948888) (lf 10403111059) (lf 10403111059)) (node (lf 96768366002340) (lf 8412679166894570913844) (lf 96768366002340) (lf 96768366002340)) (node (lf 990904631520952460) (lf 7010501415318493364236) (lf 990904631520952460) (lf 990904631520952460)) (lf 7584211047)) (node (node (lf 1677893641) (lf 6641584557038233780252) (lf 1677893641) (lf 1677893641)) (node (lf 16040452263) (lf 8412724203990356328502) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 6125057705276382412822) (lf 52232641372183) (lf 52232641372183)) (lf 7919616062))) (node (node (node (lf 2483101701) (lf 3342681) (lf 2483101701) (lf 2483101701)) (node (lf 14966579351) (lf 8043600163634562908200) (lf 14966579351) (lf 14966579351)) (node (lf 4228341815) (lf 8412724221582542372950) (lf 4228341815) (lf 4228341815)) (node (lf 123710025162959) (lf 1071950177185366058) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 918828892453732493) (lf 954863182198259719) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8412526040113757855876) (lf 8634058105779951190060) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023109831) (lf 792708306576998408) (lf 127008023109831) (lf 127008023109831)) (lf 130857387475110)) (node (node (lf 86321931657349) (lf 7896017195049270280216) (lf 86321931657349) (lf 86321931657349)) (node (lf 129204361715875) (lf 8486529193584326639668) (lf 129204361715875) (lf 129204361715875)) (node (lf 13893198023) (lf 792710507210866700) (lf 13893198023) (lf 13893198023)) (lf 8855513644349823500462)) (node (node (lf 720660063086346376) (lf 8486313007608072929308) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 132503030833321) (lf 918836586618650682) (lf 132503030833321) (lf 132503030833321)) (node (lf 66526426882133) (lf 972859989864153110) (lf 66526426882133) (lf 66526426882133)) (lf 3326217))) (node (node (node (lf 7231862348606289805445) (lf 756688302966505483) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 123705863905425) (lf 981877085797302312) (lf 123705863905425) (lf 123705863905425)) (node (lf 4228259873) (lf 8634103167064992415834) (lf 4228259873) (lf 4228259873)) (node (lf 53332622901280) (lf 999903577189777470) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 1695889) (lf 1053958868151468043) (lf 1695889) (lf 1695889)) (node (lf 127005875364007) (lf 8412535051706494795828) (lf 127005875364007) (lf 127005875364007)) (node (lf 99739700883462732043010058) (lf 6124985642184786214924) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 13282196226605860028456)) (node (node (lf 1237015) (lf 8633895965198249279512) (lf 1237015) (lf 1237015)) (node (lf 26391299260428) (lf 8633913996089433210934) (lf 26391299260428) (lf 26391299260428)) (node (lf 12396716473473078771728) (lf 7010438369321756573716) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 1153054011731837104)) (node (node (lf 120409073885339) (lf 837755300651417628) (lf 120409073885339) (lf 120409073885339)) (node (lf 1532067) (lf 1053944575440011322) (lf 1532067) (lf 1532067)) (node (lf 15101272277) (lf 7010510433512864399392) (lf 15101272277) (lf 15101272277)) (lf 3244315))) (node (node (node (lf 10268778629) (lf 92367030124551) (lf 10268778629) (lf 10268778629)) (node (lf 1400995) (lf 8043591158634331406380) (lf 1400995) (lf 1400995)) (node (lf 13758931139) (lf 1080987063925211232) (lf 13758931139) (lf 13758931139)) (lf 7181475939)) (node (node (lf 5436088337) (lf 126451891093515) (lf 5436088337) (lf 5436088337)) (node (lf 57727112241161) (lf 8265060178308352278580) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053962173263995074) (lf 6125012663782550487052) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 129758144315562)) (node (node (lf 118209782210711) (lf 8486466127796380549144) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228259887) (lf 8634031089679745056822) (lf 4228259887) (lf 4228259887)) (node (lf 46734747664404) (lf 7305766418486741418004) (lf 46734747664404) (lf 46734747664404)) (lf 7986798679)) (node (node (lf 17594132365324) (lf 8486511165991677591580) (lf 17594132365324) (lf 17594132365324)) (node (lf 105015642742935) (lf 8855473095452583051340) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245001371) (lf 7453250307880231714852) (lf 122610245001371) (lf 122610245001371)) (lf 3195179)))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1204357) (lf 1204357)) (node (lf 6375596059) (lf 7896017203845363302440) (lf 6375596059) (lf 6375596059)) (node (lf 1531963) (lf 8634103163766457532500) (lf 1531963) (lf 1531963)) (node (lf 6510338135) (lf 8191210143922015158310) (lf 6510338135) (lf 6510338135))) (node (node (lf 95117487743109) (lf 1008905281637974068) (lf 95117487743109) (lf 95117487743109)) (node (lf 99517145063557) (lf 8633995055385167888428) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027736546106338197510) (lf 7010438362724686807048) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 61029942616135)) (node (node (lf 46731190509587) (lf 8855193843688383250456) (lf 46731190509587) (lf 46731190509587)) (node (lf 96768365985928) (lf 963869284357554228) (lf 96768365985928) (lf 96768365985928)) (node (lf 1062970472097415308) (lf 7453232280287582666764) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 7449960527)) (node (node (lf 5972959257) (lf 6641602571436743295004) (lf 5972959257) (lf 5972959257)) (node (lf 26941055115281) (lf 1008906380142968886) (lf 26941055115281) (lf 26941055115281)) (node (lf 4353854987594686316566) (lf 792716004769005590) (lf 4353854987594686316566) (lf 4353854987594686316566)) (lf 3162371))) (node (node (node (lf 4630618117) (lf 3211625) (lf 4630618117) (lf 4630618117)) (node (lf 6509830175) (lf 8633895973994342301736) (lf 6509830175) (lf 6509830175)) (node (lf 516143) (lf 1008923972329013334) (lf 516143) (lf 516143)) (node (lf 1008928926708973774) (lf 7969876249829001691198) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 385041) (lf 1026920779659116598) (lf 385041) (lf 385041)) (node (lf 56628540203047) (lf 8486529189186280128556) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564253833) (lf 8191210127429340741640) (lf 14564253833) (lf 14564253833)) (lf 57731273498665)) (node (node (lf 117108257235077) (lf 8486313005409049673752) (lf 117108257235077) (lf 117108257235077)) (node (lf 1053937981860438178) (lf 8634112153373526245428) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 16040714439) (lf 7969849200743446724620) (lf 16040714439) (lf 16040714439)) (lf 1974385)) (node (node (lf 972865490711134344) (lf 6863008536317934354460) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1080961229026328744) (lf 8855392020763685584954) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 66526426882073) (lf 7305631313796454940698) (lf 66526426882073) (lf 66526426882073)) (lf 3162383))) (node (node (node (lf 581639) (lf 1053925882802143243) (lf 581639) (lf 581639)) (node (lf 1008894837821505680) (lf 8486529186987256873000) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4765294659) (lf 1035947769116541018) (lf 4765294659) (lf 4765294659)) (node (lf 141302345490649) (lf 8781623061066245931070) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1433759) (lf 117656804851798) (lf 1433759) (lf 1433759)) (node (lf 8486322024707362447494) (lf 819754096281436212) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 120410416455883) (lf 7231790286609372577804) (lf 120410416455883) (lf 120410416455883)) (lf 58830516477995)) (node (node (lf 84023517546404981246148614) (lf 8043699234030272217112) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 130303739125901) (lf 7896125297933001785398) (lf 130303739125901) (lf 130303739125901)) (node (lf 5704933443) (lf 6125039689778361270292) (lf 5704933443) (lf 5704933443)) (lf 140753663525040)) (node (node (lf 837756402579759250) (lf 918820093944234012) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3557072917) (lf 8486457149184428113996) (lf 3557072917) (lf 3557072917)) (node (lf 1008925627905638552) (lf 7969786161343779700768) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3211553))) (node (node (node (lf 11342585993) (lf 918828887084204043) (lf 11342585993) (lf 11342585993)) (node (lf 29140078370853) (lf 8633886968994110799916) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840311491) (lf 1080989262948466788) (lf 125907840311491) (lf 125907840311491)) (lf 1876069)) (node (node (lf 11879456909) (lf 131950456012912) (lf 11879456909) (lf 11879456909)) (node (lf 2751766537) (lf 8855355988668131672116) (lf 2751766537) (lf 2751766537)) (node (lf 44535388921869) (lf 7453178237092054122508) (lf 44535388921869) (lf 44535388921869)) (lf 15906726093)) (node (node (lf 7896026205551489900678) (lf 981868289704280088) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7449468971) (lf 8265105215404137693238) (lf 7449468971) (lf 7449468971)) (node (lf 121510330671253) (lf 8191210134026410508308) (lf 121510330671253) (lf 121510330671253)) (lf 8121147481)) (node (node (lf 121506572230805) (lf 8855464061865049227292) (lf 121506572230805) (lf 121506572230805)) (node (lf 3691421721) (lf 8265105231896812109908) (lf 3691421721) (lf 3691421721)) (node (lf 120960977551514) (lf 7453277329477995986980) (lf 120960977551514) (lf 120960977551514)) (lf 3178801))))) (node (node (node (node (node (lf 286725) (lf 3178809) (lf 286725) (lf 286725)) (node (lf 990879889489084564) (lf 1053928082765594652) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8120623145) (lf 8265123246295321624660) (lf 8120623145) (lf 8120623145)) (node (lf 14832853149) (lf 7231979450987862016036) (lf 14832853149) (lf 14832853149))) (node (node (lf 352267) (lf 1053936877918584843) (lf 352267) (lf 352267)) (node (lf 88253503491431971867082756) (lf 7822239236948668891180) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15369674949) (lf 5682227753418909384712) (lf 15369674949) (lf 15369674949)) (lf 57181383442468)) (node (node (lf 1204243) (lf 8264843990133075312664) (lf 1204243) (lf 1204243)) (node (lf 57727649128457) (lf 8412670159695316156468) (lf 57727649128457) (lf 57727649128457)) (node (lf 42336164282380) (lf 6493974566855176880140) (lf 42336164282380) (lf 42336164282380)) (lf 15906676941)) (node (node (lf 2214797335) (lf 1008889887468552216) (lf 2214797335) (lf 2214797335)) (node (lf 11879702695) (lf 963870383869182006) (lf 11879702695) (lf 11879702695)) (node (lf 990910679573102740) (lf 909808493958610964) (lf 990910679573102740) (lf 990910679573102740)) (lf 1941725))) (node (node (node (lf 1597575) (lf 3211601) (lf 1597575) (lf 1597575)) (node (lf 10805829783) (lf 8633886966795087544360) (lf 10805829783) (lf 10805829783)) (node (lf 3959767066) (lf 8855491114249139077204) (lf 3959767066) (lf 3959767066)) (node (lf 6376087631) (lf 7231979454286396899370) (lf 6376087631) (lf 6376087631))) (node (node (lf 95118293049477) (lf 1053941277911760948) (lf 95118293049477) (lf 95118293049477)) (node (lf 125905692565637) (lf 8486457131592242069548) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430036163) (lf 7010483398720960593928) (lf 14430036163) (lf 14430036163)) (lf 4353927054535982596166)) (node (node (lf 46732801187861) (lf 8043555118842196099096) (lf 46732801187861) (lf 46732801187861)) (node (lf 90068884478223274941366282) (lf 8855419039062914973748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449747535) (lf 7969759128750899150860) (lf 7449747535) (lf 7449747535)) (lf 132507192090799)) (node (node (lf 88520954929289) (lf 6715425576528734748700) (lf 88520954929289) (lf 88520954929289)) (node (lf 7583703081) (lf 8634112154473037873206) (lf 7583703081) (lf 7583703081)) (node (lf 122060287959238) (lf 8191210135125922136086) (lf 122060287959238) (lf 122060287959238)) (lf 3318163))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 87046200935750735069642768) (lf 918826691014000680) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105015844192430) (lf 1053959968602800214) (lf 105015844192430) (lf 105015844192430)) (node (lf 1004422578034032798) (lf 7969885257028256448574) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 385055) (lf 1026932871938015243) (lf 385055) (lf 385055)) (node (lf 88859811120685952352403462) (lf 1080958476622889004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118760544960648) (lf 909801896888844296) (lf 118760544960648) (lf 118760544960648)) (lf 62129454227497)) (node (node (lf 117110136283269) (lf 7527091320773662916632) (lf 117110136283269) (lf 117110136283269)) (node (lf 26941055131685) (lf 1080962874669400116) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192783) (lf 7453376395475658784780) (lf 62128917192783) (lf 62128917192783)) (lf 62129789796432)) (node (node (lf 50031738724379) (lf 8486322014807327686684) (lf 50031738724379) (lf 50031738724379)) (node (lf 1499317) (lf 8634058113476532584506) (lf 1499317) (lf 1499317)) (node (lf 12691900407449987498008) (lf 7305676349792728727578) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3326223))) (node (node (node (lf 1122313) (lf 1008892087498440732) (lf 1122313) (lf 1122313)) (node (lf 2885984291) (lf 1035920281325846568) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 8634103170363527299168) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564942040) (lf 8191327254005001420868) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1140957193) (lf 1053965465221333003) (lf 1140957193) (lf 1140957193)) (node (lf 22542605918217) (lf 8486340042399976734772) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416439491) (lf 8191020978444014092300) (lf 120410416439491) (lf 120410416439491)) (lf 131407546245323)) (node (node (lf 118207768879251) (lf 8412670144302153367576) (lf 118207768879251) (lf 118207768879251)) (node (lf 1062946280693907620) (lf 8633995060882726027318) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 102157552558725185994768402) (lf 7969714097152671875092) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 991351)) (node (node (lf 18143888236565) (lf 8412679153700431380508) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228309031) (lf 981896877006602316) (lf 4228309031) (lf 4228309031)) (node (lf 51683154083914) (lf 8781505950983259668512) (lf 51683154083914) (lf 51683154083914)) (lf 3162407)))) (node (node (node (node (lf 286731) (lf 3178821) (lf 286731) (lf 286731)) (node (lf 1302559) (lf 8264916056523206393896) (lf 1302559) (lf 1302559)) (node (lf 991285) (lf 981901275053113428) (lf 991285) (lf 991285)) (node (lf 14832804045) (lf 8191210142822503530532) (lf 14832804045) (lf 14832804045))) (node (node (lf 42334217707533) (lf 819754091852234759) (lf 42334217707533) (lf 42334217707533)) (node (lf 125905424130211) (lf 8486322023603420708908) (lf 125905424130211) (lf 125905424130211)) (node (lf 117111747289221) (lf 7453115184498247565320) (lf 117111747289221) (lf 117111747289221)) (lf 15839568068)) (node (node (lf 10134659219) (lf 702645112806801432) (lf 10134659219) (lf 10134659219)) (node (lf 97318121824393) (lf 954862085102796852) (lf 97318121824393) (lf 97318121824393)) (node (lf 121509793849485) (lf 8191075021639542636556) (lf 121509793849485) (lf 121509793849485)) (lf 1957999)) (node (node (lf 5972893719) (lf 1035911485232824344) (lf 5972893719) (lf 5972893719)) (node (lf 12819226795) (lf 8634058111277509328950) (lf 12819226795) (lf 12819226795)) (node (lf 48934106488855) (lf 7010483406417541988374) (lf 48934106488855) (lf 48934106488855)) (lf 7449862207))) (node (node (node (lf 873787397950718084) (lf 3227987) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12819095707) (lf 7527091329569755938856) (lf 12819095707) (lf 12819095707)) (node (lf 12550758555) (lf 8486484176279750525014) (lf 12550758555) (lf 12550758555)) (node (lf 123710025195735) (lf 8781505956480817807402) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 774704907479523460) (lf 98964099989511) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8412490009117514285188) (lf 8486466138791496826924) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503909063) (lf 7010510420318724866056) (lf 15503909063) (lf 15503909063)) (lf 15973802150)) (node (node (lf 99516339626131) (lf 6862999526919656341528) (lf 99516339626131) (lf 99516339626131)) (node (lf 102815948431523) (lf 8634085131775761973300) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989319) (lf 7010555458514021908492) (lf 6375989319) (lf 6375989319)) (lf 131407411994799)) (node (node (lf 119307817394325) (lf 8043591149838238384156) (lf 119307817394325) (lf 119307817394325)) (node (lf 132503030849709) (lf 1053942376416755766) (lf 132503030849709) (lf 132503030849709)) (node (lf 122060220711062) (lf 882787995705966614) (lf 122060220711062) (lf 122060220711062)) (lf 3227913))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 88521223381137) (lf 8265105207707556298792) (lf 88521223381137) (lf 88521223381137)) (node (lf 860289795624386718) (lf 8634085152666482901082) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332689952801) (lf 7969903271426765963326) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1187975) (lf 1026937272333533268) (lf 1187975) (lf 1187975)) (node (lf 127005338443943) (lf 7896026217641687826484) (lf 127005338443943) (lf 127005338443943)) (node (lf 58829040083011) (lf 5682263784414951669772) (lf 58829040083011) (lf 58829040083011)) (lf 13282160193960349040680)) (node (node (lf 7822230218758660702340) (lf 8264961083723387158552) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 26391299309604) (lf 8264979114614571089974) (lf 26391299309604) (lf 26391299309604)) (node (lf 62128917192721) (lf 8781559983183671934988) (lf 62128917192721) (lf 62128917192721)) (lf 132507192107185)) (node (node (lf 120407194837147) (lf 8264979100320919928860) (lf 120407194837147) (lf 120407194837147)) (node (lf 1532087) (lf 1026922977675739194) (lf 1532087) (lf 1532087)) (node (lf 15101272279) (lf 855768598575562778) (lf 15101272279) (lf 15101272279)) (lf 3293463))) (node (node (node (lf 9740061028098481635332) (lf 819747500218302504) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1351843) (lf 7527082324569524437036) (lf 1351843) (lf 1351843)) (node (lf 55531042086981) (lf 1035951067651424352) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564909216) (lf 118754235842640) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 3288473609) (lf 1080989262411497483) (lf 3288473609) (lf 3288473609)) (node (lf 57727649128487) (lf 7822338320538517733428) (lf 57727649128487) (lf 57727649128487)) (node (lf 981897982156300482) (lf 7231799293808627335180) (lf 981897982156300482) (lf 981897982156300482)) (lf 130857723322570)) (node (node (lf 100615985488019) (lf 8043744270026546003992) (lf 100615985488019) (lf 100615985488019)) (node (lf 1433647) (lf 8265096208204882935862) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 7453250299084138692628) (lf 48933972254741) (lf 48933972254741)) (lf 974951)) (node (node (lf 17594132414484) (lf 8634058096983858167836) (lf 17594132414484) (lf 17594132414484)) (node (lf 12819292327) (lf 8634103159368411021388) (lf 12819292327) (lf 12819292327)) (node (lf 122610379350219) (lf 8191327234213792120864) (lf 122610379350219) (lf 122610379350219)) (lf 3309863)))) (node (node (node (node (lf 548899) (lf 3211591) (lf 548899) (lf 548899)) (node (lf 6375612447) (lf 6862999535715749363752) (lf 6375612447) (lf 6375612447)) (node (lf 991257) (lf 8855446078252865290324) (lf 991257) (lf 991257)) (node (lf 1826911) (lf 7231979452087373643814) (lf 1826911) (lf 1826911))) (node (node (lf 81000833945388945089052676) (lf 918833285130780683) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 99517413531813) (lf 7896125292435443646508) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 5903624711100845686792) (lf 1630279) (lf 1630279)) (lf 129757741613220)) (node (node (lf 1237139) (lf 7527028270378879615000) (lf 1237139) (lf 1237139)) (node (lf 792726454291169416) (lf 8486466143189543338036) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1062962225558880396) (lf 7453223273088327909388) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7584211023)) (node (node (lf 5972893717) (lf 6715371533333206204444) (lf 5972893717) (lf 5972893717)) (node (lf 16040583343) (lf 8486511180285328752694) (lf 16040583343) (lf 16040583343)) (node (lf 4353854988144777773126) (lf 7010501420816051503126) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 7382745150))) (node (node (node (lf 4630585349) (lf 3277151) (lf 4630585349) (lf 4630585349)) (node (lf 14966841503) (lf 8264961092519480180776) (lf 14966841503) (lf 14966841503)) (node (lf 4228341807) (lf 8486511197877514797142) (lf 4228341807) (lf 4228341807)) (node (lf 123710025162911) (lf 7231979457584931782704) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 918828892453707908) (lf 954863185621057590) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1368103) (lf 981879284820557868) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 792708308187611144) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 130857387475110)) (node (node (lf 99516339658901) (lf 8043591147639215128600) (lf 99516339658901) (lf 99516339658901)) (node (lf 129205167055019) (lf 8634103146174271488052) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966972619) (lf 7231979437793722482700) (lf 14966972619) (lf 14966972619)) (lf 1080995317913600174)) (node (node (lf 7969714099905612644488) (lf 8633886960198017777692) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132503030833297) (lf 8265096210403906191418) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106603545) (lf 6125039693076896153626) (lf 48934106603545) (lf 48934106603545)) (lf 3195149))) (node (node (node (lf 73735) (lf 810731504870522904) (lf 73735) (lf 73735)) (node (lf 725166411895472272) (lf 8486511172588747358248) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 401441) (lf 8855464095949909688410) (lf 401441) (lf 401441)) (node (lf 53332622835744) (lf 104460584615998) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 1302663) (lf 116556286296071) (lf 1302663) (lf 1302663)) (node (lf 6715398561535624495238) (lf 8486322028001467220020) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99740291179273090748661770) (lf 6272559594774731063308) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1925227)) (node (node (lf 47832447000599) (lf 8855256894083166552088) (lf 47832447000599) (lf 47832447000599)) (node (lf 97318390292645) (lf 8855274924974350483510) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396716473473078755344) (lf 6125012668180596998164) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 132507124990128)) (node (node (lf 120407194820755) (lf 8412634117704157593628) (lf 120407194820755) (lf 120407194820755)) (node (lf 1532051) (lf 1080966173204283450) (lf 1532051) (lf 1532051)) (node (lf 123709622493337) (lf 7453232291282698944544) (lf 123709622493337) (lf 123709622493337)) (lf 3277083))) (node (node (node (lf 11342520453) (lf 92368037412904) (lf 11342520453) (lf 11342520453)) (node (lf 1351717) (lf 8264952087519248678956) (lf 1351717) (lf 1351717)) (node (lf 14295802051) (lf 8855473108646722584676) (lf 14295802051) (lf 14295802051)) (lf 7181492323)) (node (node (lf 5436219409) (lf 1080992560946429963) (lf 5436219409) (lf 5436219409)) (node (lf 3288670245) (lf 8412634130898297126964) (lf 3288670245) (lf 3288670245)) (node (lf 1053962173398212802) (lf 6272586616372495335436) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 130857655943338)) (node (node (lf 6715326495144419672198) (lf 8855401009271242670104) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7449485359) (lf 8855392018564662329398) (lf 7449485359) (lf 7449485359)) (node (lf 48384216432660) (lf 7453340371076686266388) (lf 48384216432660) (lf 48384216432660)) (lf 7986798647)) (node (node (lf 88521223397525) (lf 1008892086491807772) (lf 88521223397525) (lf 88521223397525)) (node (lf 104465886920854) (lf 1035940072535146572) (lf 104465886920854) (lf 104465886920854)) (node (lf 122060556427466) (lf 7969759141945038684196) (lf 122060556427466) (lf 122060556427466)) (lf 3244331)))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (node (lf 4228112407) (lf 8043591156435308150824) (lf 4228112407) (lf 4228112407)) (node (lf 34638576050203) (lf 8855464092651374805076) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690001951) (lf 855775195645329446) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 112709673787525) (lf 1008905279020367883) (lf 112709673787525) (lf 112709673787525)) (node (lf 125906229469349) (lf 918828890037256236) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027736550504384708614) (lf 7969669054559328321544) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 61029942616103)) (node (node (lf 29139004497941) (lf 756688308335345688) (lf 29139004497941) (lf 29139004497941)) (node (lf 1400875) (lf 8265123228703135580212) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 7231889365801174908940) (lf 1695823) (lf 1695823)) (lf 7449960495)) (node (node (lf 5972893705) (lf 6715389547731715719196) (lf 5972893705) (lf 5972893705)) (node (lf 62125695672361) (lf 8486529194683838267446) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110881991) (lf 7231979443291280621590) (lf 122610110881991) (lf 122610110881991)) (lf 3187075))) (node (node (node (lf 4630814725) (lf 3228009) (lf 4630814725) (lf 4630814725)) (node (lf 2214830105) (lf 8855256902879259574312) (lf 2214830105) (lf 2214830105)) (node (lf 516127) (lf 8855464093750886432854) (lf 516127) (lf 516127)) (node (lf 8265145767599913156766) (lf 8191237178713918963774) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 647185) (lf 1035927978913873974) (lf 647185) (lf 647185)) (node (lf 88858040197222780681601030) (lf 8634103141776224976940) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564237449) (lf 855758702970912776) (lf 14564237449) (lf 14564237449)) (lf 66528037642343)) (node (node (lf 117110136316053) (lf 8633886957998994522136) (lf 117110136316053) (lf 117110136316053)) (node (lf 1053944579064430763) (lf 8855473082258443518004) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16040845519) (lf 8191210129628363997196) (lf 16040845519) (lf 16040845519)) (lf 62129856913489)) (node (node (lf 972865490711117960) (lf 7822239228152575868956) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8855234388183685070992) (lf 954865383637680186) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 66526963769429) (lf 6272631660065350516762) (lf 66526963769429) (lf 66526963769429)) (lf 3211535))) (node (node (node (lf 1122439) (lf 83571944390680) (lf 1122439) (lf 1122439)) (node (lf 1008894837821472912) (lf 8634103139577201721384) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5033730115) (lf 8855491117547673960538) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179297) (lf 999903577860980798) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1695903) (lf 117655797940235) (lf 1695903) (lf 1695903)) (node (lf 8486322024707295297670) (lf 7527109350565335220276) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509478091) (lf 7305577262904345001996) (lf 129206509478091) (lf 129206509478091)) (lf 60480320979018)) (node (node (lf 84023517546408279848181766) (lf 8486421091800106762264) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 97318390243469) (lf 8043699250522946633782) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704933395) (lf 6493974571253223391252) (lf 5704933395) (lf 5704933395)) (lf 974947)) (node (node (lf 981871590655615122) (lf 8412670146501176623132) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3557064724) (lf 8634031101774372962380) (lf 3557064724) (lf 3557064724)) (node (lf 1794139) (lf 855771895499833376) (lf 1794139) (lf 1794139)) (lf 3277089))) (node (node (node (lf 11342651529) (lf 954857684640038923) (lf 11342651529) (lf 11342651529)) (node (lf 55528357437477) (lf 8855247897879028072492) (lf 55528357437477) (lf 55528357437477)) (node (lf 125908377182403) (lf 1053968764695822438) (lf 125908377182403) (lf 125908377182403)) (lf 57731139264581)) (node (node (lf 10805715081) (lf 6198808653873847435288) (lf 10805715081) (lf 10805715081)) (node (lf 7046766629) (lf 918833288083767348) (lf 7046766629) (lf 7046766629)) (node (lf 42336231399437) (lf 8781343810401557757964) (lf 42336231399437) (lf 42336231399437)) (lf 15906726061)) (node (node (lf 7896026205551422750854) (lf 8412724187497681911832) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228243495) (lf 8412679167994082541622) (lf 4228243495) (lf 4228243495)) (node (lf 120960776315076) (lf 855765300040679444) (lf 120960776315076) (lf 120960776315076)) (lf 8121032793)) (node (node (lf 88521223348365) (lf 1026906485001322524) (lf 88521223348365) (lf 88521223348365)) (node (lf 8120623157) (lf 8412679184486756958292) (lf 8120623157) (lf 8120623157)) (node (lf 122060489179290) (lf 792723699739787300) (lf 122060489179290) (lf 122060489179290)) (lf 3211569))))) (node (node (node (node (node (lf 548869) (lf 3309881) (lf 548869) (lf 548869)) (node (lf 990879889489084556) (lf 1080949680529866780) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8120623129) (lf 8412697198885266473044) (lf 8120623129) (lf 8120623129)) (node (lf 15101305045) (lf 7305766427282834440228) (lf 15101305045) (lf 15101305045))) (node (node (lf 614411) (lf 1080958476085461003) (lf 614411) (lf 614411)) (node (lf 88255274414891845003001860) (lf 7896026213243641315372) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14295801989) (lf 5903588682303826657288) (lf 14295801989) (lf 14295801989)) (lf 55531914428452)) (node (node (lf 1543675923) (lf 8412417942723020161048) (lf 1543675923) (lf 1543675923)) (node (lf 7046766601) (lf 8486457135990288580660) (lf 7046766601) (lf 7046766601)) (node (lf 43985633050636) (lf 7010483400919983849484) (lf 43985633050636) (lf 43985633050636)) (lf 15906676909)) (node (node (lf 48930482233367) (lf 8855464059666025971736) (lf 48930482233367) (lf 48930482233367)) (node (lf 12819243183) (lf 8265123229802647207990) (lf 12819243183) (lf 12819243183)) (node (lf 1761367) (lf 972858889278717972) (lf 1761367) (lf 1761367)) (lf 17181802716))) (node (node (node (lf 1335443) (lf 3244369) (lf 1335443) (lf 1335443)) (node (lf 12819112095) (lf 8855247895680004816936) (lf 12819112095) (lf 12819112095)) (node (lf 12819325099) (lf 1053958869091172436) (lf 12819325099) (lf 12819325099)) (node (lf 6376054863) (lf 7305766430581369323562) (lf 6376054863) (lf 6376054863))) (node (node (lf 112710479093893) (lf 1053941275965161483) (lf 112710479093893) (lf 112710479093893)) (node (lf 125906229436549) (lf 8634031084182186917932) (lf 125906229436549) (lf 125906229436549)) (node (lf 15503777987) (lf 7969714090555602108424) (lf 15503777987) (lf 15503777987)) (lf 4353927054535982596134)) (node (node (lf 86321931657363) (lf 8264916047727113371672) (lf 86321931657363) (lf 86321931657363)) (node (lf 90068884532267569981440010) (lf 981883682867068980) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 8191120057635816423436) (lf 5302214727) (lf 5302214727)) (lf 132507192058063)) (node (node (lf 119307817394327) (lf 7527082315773431414812) (lf 119307817394327) (lf 119307817394327)) (node (lf 62125695639569) (lf 8855473083357955145782) (lf 62125695639569) (lf 62125695639569)) (node (lf 122060287959190) (lf 855766399552307222) (lf 122060287959190) (lf 122060287959190)) (lf 3326211))) (node (node (node (lf 10000375941) (lf 3309935) (lf 10000375941) (lf 10000375941)) (node (lf 88521357631641) (lf 7896161319033439420456) (lf 88521357631641) (lf 88521357631641)) (node (lf 105015844192414) (lf 1080981566367072342) (lf 105015844192414) (lf 105015844192414)) (node (lf 1843297) (lf 8191246185913173721150) (lf 1843297) (lf 1843297))) (node (node (lf 647199) (lf 1053954470104891403) (lf 647199) (lf 647199)) (node (lf 100616656707747) (lf 6863008549512073887796) (lf 100616656707747) (lf 100616656707747)) (node (lf 14497136776) (lf 909801898499457032) (lf 14497136776) (lf 14497136776)) (lf 66527500738601)) (node (node (lf 6641530511650192507012) (lf 7822239225953552613400) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 26941055131661) (lf 7527109351664846848054) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 909804095912099852) (lf 62128917192781) (lf 62128917192781)) (lf 62129789796400)) (node (node (lf 85231410240267290920763402) (lf 8633895967397272535068) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1532085) (lf 8634085135074296856634) (lf 1532085) (lf 1532085)) (node (lf 123709622509781) (lf 7453250302382673575962) (lf 123709622509781) (lf 123709622509781)) (lf 3162391))) (node (node (node (lf 79790579942186610048679940) (lf 1026906486007955484) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 2886000675) (lf 1053934679835361320) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 8855464099248444571744) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714764448) (lf 972886378143219782) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 2214731789) (lf 123154362990688) (lf 2214731789) (lf 2214731789)) (node (lf 57727112241189) (lf 8633913994989921583156) (lf 57727112241189) (lf 57727112241189)) (node (lf 129206509461699) (lf 666609717644263436) (lf 129206509461699) (lf 129206509461699)) (lf 131407546245291)) (node (node (lf 100615985504407) (lf 8486457120597125791768) (lf 100615985504407) (lf 100615985504407)) (node (lf 1062946280693907596) (lf 918834387595395126) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1744981) (lf 8191075026037589147668) (lf 1744981) (lf 1744981)) (lf 8121147495)) (node (node (lf 18143888236557) (lf 8634040082585348653084) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228309015) (lf 8634085144969901506636) (lf 4228309015) (lf 4228309015)) (node (lf 51683154083866) (lf 882793493264105504) (lf 51683154083866) (lf 51683154083866)) (lf 3211559)))) (node (node (node (node (lf 548875) (lf 3195205) (lf 548875) (lf 548875)) (node (lf 2214846491) (lf 8412490009113151242280) (lf 2214846491) (lf 2214846491)) (node (lf 8120606745) (lf 8412724220483030745172) (lf 8120606745) (lf 8120606745)) (node (lf 14832803997) (lf 855774096133701668) (lf 14832803997) (lf 14832803997))) (node (node (lf 42333143932933) (lf 819754097288069172) (lf 42333143932933) (lf 42333143932933)) (node (lf 99517413499043) (lf 8633895976193365557292) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840311429) (lf 630578719991365640) (lf 125907840311429) (lf 125907840311429)) (lf 15839568036)) (node (node (lf 10403094675) (lf 6346436649659320827928) (lf 10403094675) (lf 10403094675)) (node (lf 97318121808009) (lf 8043744285419708792884) (lf 97318121808009) (lf 97318121808009)) (node (lf 121509793800333) (lf 720652913172807692) (lf 121509793800333) (lf 121509793800333)) (lf 62129856929895)) (node (node (lf 18143619751945) (lf 1053925883742339096) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040452267) (lf 8855419040162426601526) (lf 16040452267) (lf 16040452267)) (node (lf 52232641470535) (lf 7969714098252183502870) (lf 52232641470535) (lf 52232641470535)) (lf 7919747166))) (node (node (node (lf 1089541) (lf 3342675) (lf 1089541) (lf 1089541)) (node (lf 14966579355) (lf 7822239234749645635624) (lf 14966579355) (lf 14966579355)) (node (lf 104466155389082) (lf 8855419057754612645974) (lf 104466155389082) (lf 104466155389082)) (node (lf 123710025195727) (lf 909820588586516522) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 918820095555379332) (lf 98965107179572) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8412526037914533249156) (lf 8634040091381441675308) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127007486173379) (lf 7453250292487068925960) (lf 127007486173379) (lf 127007486173379)) (lf 130857387475110)) (node (node (lf 117108525670547) (lf 7527082313574408159256) (lf 117108525670547) (lf 117108525670547)) (node (lf 129204227498147) (lf 8855446060660679245876) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731143) (lf 7453277316283856453644) (lf 7449731143) (lf 7449731143)) (lf 1080995317913796814)) (node (node (lf 119307280490633) (lf 8264952078723155656732) (lf 119307280490633) (lf 119307280490633)) (node (lf 132503030849705) (lf 1080963974181027894) (lf 132503030849705) (lf 132503030849705)) (node (lf 1777753) (lf 909809593470238742) (lf 1777753) (lf 1777753)) (lf 3260681))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 123705863938201) (lf 963862687287787560) (lf 123705863938201) (lf 123705863938201)) (node (lf 516145) (lf 8855446081551400173658) (lf 516145) (lf 516145)) (node (lf 53332287299617) (lf 8781560010671462629438) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1302673) (lf 1026937269984591883) (lf 1302673) (lf 1302673)) (node (lf 127005875314855) (lf 8043600170231632674868) (lf 127005875314855) (lf 127005875314855)) (node (lf 58829979623499) (lf 5903624713299868942348) (lf 58829979623499) (lf 58829979623499)) (lf 13282196222757368004648)) (node (node (lf 7822230220957683957892) (lf 8412535036313332006936) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 26391299309580) (lf 8412553067204515938358) (lf 26391299309580) (lf 26391299309580)) (node (lf 12396644407632502292496) (lf 1071933684510949388) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 141303419363505)) (node (node (lf 102814874558611) (lf 8412553052910864777244) (lf 102814874558611) (lf 102814874558611)) (node (lf 1499299) (lf 8855473085556978401338) (lf 1499299) (lf 1499299)) (node (lf 123709622509721) (lf 6493992592248802672672) (lf 123709622509721) (lf 123709622509721)) (lf 3326231))) (node (node (node (lf 9740061028098951421958) (lf 819747494782369803) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11476983971) (lf 7822230229749414133804) (lf 11476983971) (lf 11476983971)) (node (lf 11953868503918561476612) (lf 8855491120846208843872) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1153045214430691488) (lf 999917871512141912) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 5435957257) (lf 125353386246244) (lf 5435957257) (lf 5435957257)) (node (lf 2751782921) (lf 7896125296833490157620) (lf 2751782921) (lf 2751782921)) (node (lf 1053955576194228418) (lf 7453160222693544607756) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 130857723322538)) (node (node (lf 118208171532435) (lf 8265105198911463276568) (lf 118208171532435) (lf 118208171532435)) (node (lf 3288719403) (lf 8412670160794827784246) (lf 3288719403) (lf 3288719403)) (node (lf 48384216547396) (lf 7010555462912068419604) (lf 48384216547396) (lf 48384216547396)) (lf 974935)) (node (node (lf 17594132414476) (lf 981870488727535644) (lf 17594132414476) (lf 17594132414476)) (node (lf 12819292311) (lf 8855464088253328293964) (lf 12819292311) (lf 12819292311)) (node (lf 122610379350171) (lf 972865487422292000) (lf 122610379350171) (lf 122610379350171)) (lf 3326247)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2080595991) (lf 7527082322370501181480) (lf 2080595991) (lf 2080595991)) (node (lf 8120508441) (lf 1008922872817385556) (lf 8120508441) (lf 8120508441)) (node (lf 53332690034775) (lf 7453340380972290916390) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 81000834017446539126980612) (lf 954862086109429812) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119098552453) (lf 8043699245025388494892) (lf 95119098552453) (lf 95119098552453)) (node (lf 56630687883331) (lf 7010429355525432049672) (lf 56630687883331) (lf 56630687883331)) (lf 1892455)) (node (node (lf 1269907) (lf 8264898033328603856920) (lf 1269907) (lf 1269907)) (node (lf 92919873962120) (lf 8634040095779488186420) (lf 92919873962120) (lf 92919873962120)) (node (lf 1062970472097464460) (lf 7969732107153134878732) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 7584210991)) (node (node (lf 2214797321) (lf 8264898035527627112476) (lf 2214797321) (lf 2214797321)) (node (lf 1450033) (lf 8634085132875273601078) (lf 1450033) (lf 1450033)) (node (lf 4353854988144777773078) (lf 7969741119849947774998) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 17248952545))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 8191210140627843104918) (lf 8412535045109425029160) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 516155) (lf 8634085150467459645526) (lf 516155) (lf 516155)) (node (lf 122610245099727) (lf 7969849220534656024624) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 139275) (lf 963870384875814966) (lf 139275) (lf 139275)) (node (lf 56628003282983) (lf 8634085127377715462188) (lf 56628003282983) (lf 56628003282983)) (node (lf 14564253893) (lf 7231979435594699227144) (lf 14564253893) (lf 14564253893)) (lf 62129454243941)) (node (node (lf 117108525703317) (lf 8264952076524132401176) (lf 117108525703317) (lf 117108525703317)) (node (lf 129205167022243) (lf 8855464075059188760628) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040714443) (lf 7305766414088694906892) (lf 16040714443) (lf 16040714443)) (lf 1080995317645164718)) (node (node (lf 972865490711134356) (lf 8855247889082935050268) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 132503030800529) (lf 8412670162993851039802) (lf 132503030800529) (lf 132503030800529)) (node (lf 66526963769431) (lf 6493974574551758274586) (lf 66526963769431) (lf 66526963769431)) (lf 3244301))) (node (node (node (lf 188423) (lf 819738704125280280) (lf 188423) (lf 188423)) (node (lf 8264866511433774596240) (lf 8634085125178692206632) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 4161142816) (lf 1026940569861783642) (lf 4161142816) (lf 4161142816)) (node (lf 53332220182560) (lf 8191327250706466537534) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 1433735) (lf 116557293224020) (lf 1433735) (lf 1433735)) (node (lf 8486285992611741450374) (lf 8633895980591412068404) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99740291233317385788735498) (lf 6493920523659648335884) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 61030076801099)) (node (node (lf 84022336846697872777953286) (lf 819738703118647320) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97318390292621) (lf 837769594302578742) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 7010456383720266088468) (lf 5839167571) (lf 5839167571)) (lf 1153054011731837104)) (node (node (lf 120409073901723) (lf 8486421093999130017820) (lf 120409073901723) (lf 120409073901723)) (node (lf 837769598329962642) (lf 7896161338824648720460) (lf 837769598329962642) (lf 837769598329962642)) (node (lf 14564368537) (lf 7453250305681208459296) (lf 14564368537) (lf 14564368537)) (lf 3293467))) (node (node (node (lf 92919001391241) (lf 92367030124555) (lf 92919001391241) (lf 92919001391241)) (node (lf 55528357404707) (lf 8412526040109193527340) (lf 55528357404707) (lf 55528357404707)) (node (lf 15369543875) (lf 1035953266674679908) (lf 15369543875) (lf 15369543875)) (lf 7181459523)) (node (node (lf 9731940489) (lf 128651921129578) (lf 9731940489) (lf 9731940489)) (node (lf 26940786647049) (lf 8486421107193269551156) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 7010456379322219577356) (lf 1679437) (lf 1679437)) (lf 16175177963)) (node (node (lf 7895918115861830975622) (lf 963853891194765336) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3154468903) (lf 954863184614424630) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237781) (lf 855765298430066708) (lf 121510599237781) (lf 121510599237781)) (lf 7986667575)) (node (node (lf 88521223397517) (lf 8486529180390187106332) (lf 88521223397517) (lf 88521223397517)) (node (lf 450613) (lf 1053954471044661324) (lf 450613) (lf 450613)) (node (lf 122060556427418) (lf 765702103586127908) (lf 122060556427418) (lf 122060556427418)) (lf 3309867)))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 1597573) (lf 1597573)) (node (lf 6375596055) (lf 8264952085320225423400) (lf 6375596055) (lf 6375596055)) (node (lf 4161232938) (lf 1026937271326900308) (lf 4161232938) (lf 4161232938)) (node (lf 6510338127) (lf 8781505954281794551846) (lf 6510338127) (lf 6510338127))) (node (node (lf 95118293082253) (lf 1026919680147488820) (lf 95118293082253) (lf 95118293082253)) (node (lf 125905424130181) (lf 7896161321232462676012) (lf 125905424130181) (lf 125905424130181)) (node (lf 12027736550504854511622) (lf 675614717875765256) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 65427989127239)) (node (node (lf 46731190542357) (lf 6641602569237720039448) (lf 46731190542357) (lf 46731190542357)) (node (lf 58827026571307) (lf 8412697181293080428596) (lf 58827026571307) (lf 58827026571307)) (node (lf 5436465227) (lf 7305676342096147333132) (lf 5436465227) (lf 5436465227)) (lf 110620845065368920025317422)) (node (node (lf 88520954929301) (lf 8486276978811053899804) (lf 88520954929301) (lf 88520954929301)) (node (lf 3288702993) (lf 8634103147273783115830) (lf 3288702993) (lf 3288702993)) (node (lf 122610110881943) (lf 7305766419586253045782) (lf 122610110881943) (lf 122610110881943)) (lf 3195139))) (node (node (node (lf 9463472261) (lf 3309929) (lf 9463472261) (lf 9463472261)) (node (lf 53328528777241) (lf 819747499211669544) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228341815) (lf 1026938370838528086) (lf 4228341815) (lf 4228341815)) (node (lf 1008928926708973726) (lf 882809987549134910) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 253963) (lf 1035927976698888203) (lf 253963) (lf 253963)) (node (lf 88859811084653856798556166) (lf 1026915281094344748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14497136836) (lf 8781505937789120135176) (lf 14497136836) (lf 14497136836)) (lf 62129454243881)) (node (node (lf 99516339626117) (lf 8855247886883911794712) (lf 99516339626117) (lf 99516339626117)) (node (lf 1053944578930204834) (lf 1035926878395613236) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1071978770998051014) (lf 855760901994168332) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 62129856913457)) (node (node (lf 1269787) (lf 8043600157037493141532) (lf 1269787) (lf 1269787)) (node (lf 1080961229026328720) (lf 8634040099078023069754) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287332377) (lf 7453223280784909303834) (lf 53332287332377) (lf 53332287332377)) (lf 3244303))) (node (node (node (lf 1237127) (lf 810733703893778460) (lf 1237127) (lf 1237127)) (node (lf 1008894837687255184) (lf 8855464068462118993960) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 5570601027) (lf 1053962167626055770) (lf 5570601027) (lf 5570601027)) (node (lf 141302345490593) (lf 8781650082664010203198) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1695919) (lf 1026943869403299936) (lf 1695919) (lf 1695919)) (node (lf 1384489) (lf 7822257255745224917044) (lf 1384489) (lf 1384489)) (node (lf 120410282221763) (lf 7453151215494289850380) (lf 120410282221763) (lf 120410282221763)) (lf 60480320978986)) (node (node (lf 84023517546408279781031942) (lf 918817894920978456) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 130304007577765) (lf 8265060179407863906358) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107619411) (lf 7010483405318030360596) (lf 6107619411) (lf 6107619411)) (lf 974931)) (node (node (lf 981886983818403986) (lf 8486457122796149047324) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12148056213) (lf 954875279242330188) (lf 12148056213) (lf 12148056213)) (node (lf 52232909905995) (lf 7969849211738563002400) (lf 52232909905995) (lf 52232909905995)) (lf 3178789))) (node (node (node (lf 6198790635083801870468) (lf 1008900880973791243) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 55528894308389) (lf 810742498980167724) (lf 55528894308389) (lf 55528894308389)) (node (lf 14295867589) (lf 1080990362460094566) (lf 14295867589) (lf 14295867589)) (lf 57731139264549)) (node (node (lf 11879456905) (lf 6641530511643681980440) (lf 11879456905) (lf 11879456905)) (node (lf 57727112224777) (lf 7896161325630509187124) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388872717) (lf 6051252709085342334988) (lf 44535388872717) (lf 44535388872717)) (lf 16175177957)) (node (node (lf 1253401) (lf 8486511163792654336024) (lf 1253401) (lf 1253401)) (node (lf 7449468967) (lf 8486466144289054965814) (lf 7449468967) (lf 7449468967)) (node (lf 120960776315028) (lf 8781505944386189901844) (lf 120960776315028) (lf 120960776315028)) (lf 66528373178456)) (node (node (lf 121506840682645) (lf 8634112140179386712092) (lf 121506840682645) (lf 121506840682645)) (node (lf 450601) (lf 8634040113371674230868) (lf 450601) (lf 450601)) (node (lf 15101305051) (lf 7969786163542802956324) (lf 15101305051) (lf 15101305051)) (lf 3244337))))))
set_option maxRecDepth 524288 in
private def p41037 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f72407c84f101d1f8642787e08acb20b42b247a7905e159200bc7a7002d1e8e3d180168f371e6c00b4ef380b23bca783c10b00ae3c1a765c60f1d953f3607b803f1e053d360308f4c80ff017403f4e8180c23a0216ac06105a90b7603082dc85b3018416c42d780c20b5a16dc06105b505d602f817482f7017c0bd417d80be05f20bcc05f02f105de02f81769cf7018473d4fcb8f321e1a7e4c05f044a06940ba4fc78e120d926eac4531ba93f1638485108c4b188c31287fc9f87197412c44b580c612d27e0c2290c893efe1f487ec9d6f010c75b4fbd8052124a7ddc10f00593ee6539840d15693ede11280e09f6b00ac2494fb3834216a27d8c26905593ebe25685a89f5b0e141e04fab971e100c6304fa98ee21d8a3e0c38f0e71178e2f1876281971f040654fa789f62faa7d2c5d90cdd2d4621b8b509f47157c7444f9f887226ea3e4c53b01c11efe07f80e08f77015406580550f761efc426884b0f521f240338f9f02ad3e863a085509f3f0b7c1f182d49f3b204c3d44f239e460782780cf0101953bce1bb8ef29f372054410c84f10413e661c180e09f2f015406587bb109a1ea4035800505653e561da80e09f27012c0574f1781963c5c0ac4f9187e611327c7c061070a03827c3c21901063e1a7c6c04901693e2e32385529f130fac3f64f8782160fac3fe4f8587c611327b9c0ed0a4e3dca793c51f00aa3c9a7c1c05509353e0606587bb109a208c2a84f7f871e0d02034c055000e01a23e2c7c501953df602580ac9ef701540c181589ef31b6426b4f7788ca130a7bac64d1d253dce18287a180aa1e827b8c7bb019501be02a806e9edf032c3dd884d0f5201aa159c2b3057d3db621b8a2a9ed710e45a54eed9dda01ba7b4c18301d60bac1b887ec9ecf1a5c39c4f1d80aa01a278ac055006a01a277ec64d0aa51fb602a8f15106e1fb415e8011000a3bf278ac0550f621f3478e4f019e2a0b0a3cfc01701963c043cf47f7906e1fda7b2c3890e713d8e02f82330b3e05da408c84b10212076405881c9ec309ac15447bd8f7a032a749c0cb0aa63a4c3dd4f5f87121d427aec0cf07711ede3d687b6864710741914f5b8abe185c2f34ee780c23b9a7acc08506453d5e1b583691eab0e0c1a04f538b5e19a23dcc7f7106e1ee279bc0fb06ba3cda7a8c26f07160d027a7c7f7002e20dc3d14f4d870a0b527a5c4ad0b593b9e1c28ee69e933c643fa47c38f86032a7a3c40d17a53d163b78f438c361e4a7a0c22d08993cfe08781e09e7b0e542244f3b887e108203fc0fd034a01fa79cc53d0c811f9607b87e49dd7033c77547f1909a1fc23f4c84b0fd11eb642587ac8ffb015c0658f1702bd1fce3f987fd07511ed642787b49ddf3bbc1d44f37809202b279ac28906253ca6042805904ce3ca419287e71e67213c3f94f3198be10345914f159e2a1fa2797c0591e513c4602580b08fcb00fc05647a5807e0104104479d8fca1fb43ce87a50f52206c78848178f7e032a3d0c0cb0f761efc3ce87a10f52205c788cf1100d53cb642588169e571fb441b881a9e53099c15f4f2788c2126a792c4610b261282791c02706813c860c48f0c9e3f015c07683010312032c3dd87bf0f3a1e843d487c91e3b019c00181568ffb213c3fe4f1b844e1122789cf1301953c6642587c89e2f1f2478ac84b0f7d3c4e3e08eaf02ad20063d288009e23001c24d47c7909a1f1a787c057006603ac0c18f0d80ce3bb60658eed0f511f5642287d49e1708b42244f09871a112277ccef90fc93c1e10b81569e0b21343f24f0380ba01fa3e8c84f0fa13b960678ee4902721344094f01909e1ef277fc65d097d1fae1c384488fb31f6412247cb8f9621143f54efd82ae019c77dc7c71df321343d44ef78f4a1fb277ac6730db90ace3f680cb0f4a1f0a155c2ab003a0aca779c26705793bc608981e09ddf032c3fd8eed909a1eea775c04701593ba603083911dcf09a416a4ee581a21122771c7650f213b8600f802b0551111e2408510888b111c06d84449dbf11fc76ec60d0af93b6e03e83189db308fc3294ed7838a07b276ac7650f253b4e2068a769da309b40164ecf8ede1e4a766c7710f253b2e126813704093b262e5860f026e15fa763c10107713b1621783d3067505563bb85b902aa165a761c38d06713b061c5833a9d7f1834382848b0a2111be2378017101a21343cd4ebd8df63aee30184e30a213ae634687850af93ade02e80ff061e01fa747c4671d1d2fce299846709e92fbe086814697d72fac5f786b70d862fd25f7cbf90d722fca5f5cbf117de1af45f54eb587521f9442687fa9d67033c069864084af034c06e82569d632064757c8450f953ab606c802c9d5714d427a4ea981fa0894753c1a504a93a963a8875b07123a8e29e80e09d43182428b4e9f845218f274ec6190ca93a6e304851a84bf033406a825a84b3097c06782589d33036c12d4e9782020efa74ac8131d2721344114e9187121cda747c53309d918fe14e86948c7718fc06e863a9d1b0a9c149802c9d1718443c34e89899e1792373c6e7071e0cf2743c26f06713a1626786e09d07133c2f54e818d5239ea600cc01182a16cc61c4c018b6e16f46004e7f8866107a73ece5f1c8e1a8c70d4e7b84de0e2c16e4e798c2e39de2af85e49ceb100c2098a350b6e28c2739c403082628f2738c3a10699) (q (ReplayFast.packedGroup 6 0x341e89c8d5f03d2341a67bccf71b7144fe30c85e6a27b37246ef81e71a7544ee12782069aaf15642b84cf79aae07ac67b513983ca079c66c5137871609bc16b51359df6055a899c38504d20c2416b51318e32446a897c321083d44b6042836f0f8544ae293846109423e6c26b51298cba190a893c6a3093d44960858f16a24713bc27a91218c0617da294c0870a52210288fc37d0442205a732c2e504c60a126f5c13907c137a66f486490c9e37aa6f4ce650c9a37a288ec22d0856076a88dc76d0f214466080822701c1445e080822901c144561c1835504d60ce2889c0fd00863c0a888c6730d0d443e27d84f919b544363388675173d417682e84988317338c0c58ccaa2171bd437d84eca21303e467050658a42419424f51078db21fca882c04d02991ede35482dc81271edc0495103871a0382880cbf31d1e43fe37d86eea1fb041c0858ccca1f7045c0f04f1780ae3c5a87cc26506923d6287bc0d301a21cd287ac36f04ca0d1419250f38a5e1a6c24d50f18456044c0be50ef88563b0a876c385061a0ef2875c75d0f1d0d861b083c381f602c21ddc3c301a20eea874c3210e2238b2873c6110156082a872d0e521ce28a43628b38a1cf1b243618a20a1cb2d1451386c7166d438e29e8e90a1c313e43284d9787ce365a86fc6710d0943762ab85b10ae1436e21c8ecca1b31b1c3bf50d78c0e1e1a86ac6070af9054608781da8297054400d814a91e71c443c848a3914623ca869c46b0add434637b8786a19f1bfc3ad50cd8c0e174c2bf50cb8c32194a864c6010afd431e2719046a18b11b428250c38c363d14860c4510ca542fe23f8582a17b02ac28d50bb83a6082285cc16b0b59228e201840d114542de2428580a16b12142c250b38f2e1e1a858c7970cdd42be30a878ea15b01f40de50ab8c2a3b52854c5af0cc9429e2d98570a14b1c4437050a3886e108a850c60309c617d284fc605212d42762e888bf80fa1322451c8bf078a228a84dc16b0ba2169a84cc16b0b96169a84bc1d30bed42562428eb88bd318642f4509388a21e4a848c80f1049423e0a08582a11b11ac28d508b810202148425089810e02143704f95875a3e527a9c2391ea5421e128824901c142161d0834ea10704940f850818d861dfa83fc5d30cc941f619886eea0ef021c0409076a0f7021c0429072a0f3050c1f050778a8e140a83ac24103dd41ce33986e2a0e315642f54f41871a10ac7a0506f80b2206c7968ef7102e003415f506d80360aa2835c6030bf541a627884f508ca3a6a3dac7b51029419e24d90659f3a01aa426c0570b262134758815ea0c700d4076830500d54186305820aa0bf00d424d905d9f3a3c7282dcd4d0d46351282cc03f015d415e0898fc8a0ab18dc2fa50538456044c0ed50518e121462827c73d0d361c7a826c3e702ad19b62ec86678cda1e0c333504b822e0f1c0ed5049843a0fac0ab50478bfe18b42fa504582ea05f42cf81bca087043c11181f503b5025e074803b09fe025a820c77d0da140fe37c86f28fe70d1413287f29e573cac7794f8386ee099c20e83eb1f0540f62e68664a077162c0af50398c1e1e1a81bc387077d40d640e8498a0673be415f50319ee20afa817c2ef1de540b6019806ca0573d241934f839f060c9a814cf2b0581409e02f823101c140963d9882b0aa5408e1198174a0431bec379501f8dee1a3280ec38907713ede02f8fb6a03719c4343501986f6205a80bc60d0f0d405620e8219038d404e2249011879a112a1afc35f0de53a8e11a8ea2a01f04440a4500d8de61cd2805c5c91dbd402622d8498a00f1c8c0705005821a05f204ac245012a1ed43ed5003857e400600a849a9fff14f47f74ffd86e21a7439f871e9d470e547514f2b9e56127a7fdc6f70de53fe61f48f069fef18342bf4ff58d42352a7f9c26d05593ad61b8869d0e7e3ad415f4ff18b26057a3ecc8410fb13fbe1ca87369fdb118c25a47b98f72024a7f5c5870d2e12d27f4c26d05613e0e7c187f49fcf1a847f2c45b09353f8e37e83649fc304340ba4fdf872a1f227eec4810d191fce1b787f306493f6e37d87869fb31f1c7834fd78836110a7eac6fd06cd3f4e10d88409fa3019c77d8f069f9f0e5422547e3850a1f8c3fa4f8781fa06ac0208f029f071fa47794f7b83063c1a7bcc17f00dd3dce1618f719e56126a7b4c7ad00d51eee03087ba8c4b088431242b380b20aca780c0591e013ca60438f728f3b016c3ce4f0f84223c3a191c08506453bf62918efc9e4b021c7bc484f86fa3e1a426c5291e49212e1088f7a909308447b448478a423e0a422c3771e5101ae02a806a80cf0154033406d80aa01b20e3c083038d0af602c82bc812f020404b4325810a0c920e4c0830391127602d849c8937016c24d40938102024a26ac08709a9126602d84988943016c250449f80b6127a160c05905810b1602c82c4857f016415f42c380b20b0a0afc05702bd056602b815882b7015c0ad415d80ae05720abc05702ad134e04384d2812b020404a48438a8e1402193c085064d135e04384d68acb212c2b2483d909620f23f1c84b0fc521064268f708f3721343cd481f909a210a405c84d103d1e9e40587a6907f202c424483790162102419c80b106520ae405882a906b20dc4234831906e20fa403c837100d20be4228834905b211441847dd908a) (ReplayFast.packedGroup 6 0x12419d838d070621ac47ccdc11b7e23e4469c31510e121ae0438081010a07dc46988f9062a21ac1a8887190e20a0443548f991f232ac1758dfa91f30b841728cb091a7385c6ea8e1286c321e442d88c70dfe21ec45084f7016e003c00080c30106021c04080850a6a13bc278802b003e119c2f982b111a633d46de8dc501620d8407b8dc319460bdc03587a91026126c472c6750dc5234e04180811d820cec068838f016233f467c8cf30d46232635a88a2918f21ec45084f7118b221c3858087010202141a8850504ea22ae2358690914f228444386ff20f62202450c7070e06226683d88ec910b23d4381888490b721e444c887b010e020445586fd114e41dc28288a108d611b442d90d511a522ae44c887b010e020484588ab20ee1414450846b08da48cc43e485b9132176442d48ab914e220437c888490b723e4207885a914f1c1c37e88e89143020404288e50dfa1be443f889d11c122660438085214921ee040808511321c1c37f87051192421443d48999132020404288c50e121c04440908511d9226645088990dfa1c2483d88c691430204042889d85020d4244cc87b0df641ec442489584fe451243cc8791142226444a86fb2461226644c80870102140a44cc879114248bc45580870102229c44a8547113a1414235846d24662262453d22d245e22ac3a08087010a1bec37088a690f348bc455922d0e0e21e291bc76f0f1d21e61d08878a46b17242be52338ba64352918d07b114d48b691688ab245f1bdc37f88a720f62282916c087010a48b485288a6a45b020404286fd069e21e2915c38505b548a6013801b055d489e13482d8a0cf419c16052258df21a3a885d10b0ddd22f61f488bca447060c8e952219df63c72773c3091dcd40160bd900503791e76833879ca43f098c17182bca43b14f490dc2350c811fe613387f8a43301340a75217882a1034496521588da44422ccc5b30aae1662909c6070afd48460808666a41f188c7d1520d81f60d741df520b861e03fc1e05209984611b45fa40938062024a903c64f0aa54816131837d0579416607b9058a407010408681a102910ab613582aca40308bc0a851ff8b7a1dfa891c6eb22453b061378ec0a3fb0df41f28f00812703940498066a3f700f43408470a3f314d42f98640a3ef1bec27086eca3eb0ee438183c0a3e7040412a825d07720f048f8c60b23df1e5c66251ed8462112a398c26905b91cbe39780df0e6147ae19883649d270dcc07a87431d2547a62da85b90b76305a8d8c6a32361479e308820aa3cb18342c140958ab215ba01bc0370129478e2f981dca3c30f8c7a04d1b8102021c68d51df8baa09528eec21f23b7164c0ac51d98c06145a04ac1eb012921261f588488d4b1c4c35251d784ce0aca797c3771e5d33163818786991f331427e8c8ea3ab19c434151d386fa3e228e8c211199536ee2fa81dc9a1347446dd81e91a1147460f581e519f1473e3e38156a24b1d943c750bd89c61bb2650c7092179325621b8ed49927036401291ce89a711842694c87842e4492642cc85192a320c0f38c92990b321464381e9194132160f581e51909473e38086f709dd419e00a800520cd473637f868ca397155c2b751c980c60174263505f88b6417a70dc4391c3532660c68c989923061464851c79932060464a4d51832e064c0c48d50a38b0b143e5815ea387035c06a806100be0fd48e0c3cd0891225e1aa83b890a3225c42851bf8c0a1e1a8dec06300c21ac2143c263102a206c3f08ef710620a1c16083fd0d9d46ee1868f03003a0b52034c7af103201a424c51b986e20aca7dfc1891f7d1e763ce82bea36f0f341a051b58c0a082a8d9c26323630dfc15f51af8c1e15f27b4cf69104d46b6486840d11fd46ae39586aa9f230e447c851a981a6034439c51a788ca13b28d2c27105a9468e0568e8b016146862f081c8a33f085c085815ea2970334232804f005921162f98e8e8ff30ddc16247558eaa1e043ac43a7843a057a1d1c60309b64152192c0870db2099c19282b3057e21143f783a3073720fc38f432587360c943fc8f33107e1ef41d3871e87370e741cd914b0e3d4676208840b1451466e20a8954a33306fc2105197a10e46228cac4cb0db9216642c9195120e04844ee5195823a04944b24859927226c408f8b0490a3214442c812510a9225e44b885f0242218a44bc11f023a225a8c9c05f01c146464a886b9129d463e04881f2a31b1d9c3bf518b8ce61a0a8c4c60b0cd5461e1139102a30b45e43b086dca3071d943bf51818ec215ac343517f8f0a081c1028047016114662718518a2fb0244283517b825609528bcc6190bc945de38786750db945d638480ab06cd45ce23b848900593ef600d8fbca2e31754864516f809602d28b6c3970e8d45ae819806aa2d301f418d516787ce37c28b2c6750ec536b621f912e99e319c43b14ced9b5a33c427c8cec9b5b13ec27e8dac9c3736941f48e1aa2c7151c3285161872e0d4a8afc76107c204642b9515d8dfe1e1a8adc6110a2d456638686f4a2af175c2bf51558e1a1e428a9c07d0ba212b4262515180fa06ea8a7c1190411453630385c70afd452e41a87c29a5b0d241a28d2ca293344c1a38df8a28f19cc34251458d8a1a128a1c6730642450626786e2a2730c842124d0786421b7a67bcd0719ed36e62ac86191d11))) (q (ReplayFast.packedGroup 6 0x34be2de85b1163534b6111825a9a5709cc0164d2788262892691c56d1b12192c6b14d218b7a16fc4a04d1f8466411268ec0ef240d039e29b9122806f039c01b46a58eda1a92034c0ef00d1346e1778fbe9a2b34b48a44d1180b2447a685c0ef20c9213610f884c9a0714bc8274cfd85da3ad22ccc7690b3133ee37e91ea99eb0e148dd4ceb8e224612657c21b234132ae20a919c8a33180c28c4ca1843e40ea649c0331cc93226297912691f30e1c88c48f5845244a2470c21d2099233e3cb875a91931c043ad432386f20c8a463c0f31df923162958f249133181467e48878c02425a442c22f23f1220611791e290fb1844650487b84623e4243cc0ff21d9216e35b90de8f6f0e4c3db4759846a3f3a373c6ff0d1d1abe37c86ec86c30e2c743425784ae0204042835110f9095e43e8281119d07de38186f70e0207dc06980b3016223a400f84f283ef1c0c37b870109e213bc474801f016902de44288a10161026604c86f710b61be447688790dfa221c14080b68187012415840b7810202141a888868133216c43c887b09ee1abc04c88c50e0e226204cc09901060204043825719f6021469083611a921c0c7608d1b016e037c19e842b1a72030c3c68d4c8187021c04087270a76352c45186a11a8902de04c825706c202dc0408099010a021c12b8d210e063b0437f808319f621e4068833b067a09ac2158d1503ee0edc47c8caa816f021c0408d490102021c6a380b71a8a018c0408085010e34840418cfb0f021b9c6a687591f3208b43c68d38816f020404280871a421c0c7608d1b0dfe21e405b800f018602fc060849511023454155826b05be0cec158838f0086416c646906f108d220624a8d1b0dfe1c0c04380811102323402e86e720b62322373c703010602040438cfb010a34843a686e7071e10ac07082231955220644080b70186030404380811fea1e7212bc87910b621ec27b88c704ae2312469c4ef10ff11942c1425790f2216c463809910f613dc04080850dfe095c069888509de00ac00f846508ce0ac468881f700f6130a12bc6ff10f2216c1b088c7013221ec27b87850f0202dc00780010102021412b88f511a6324c29b85331a56347c43f8d11195e322403587a9102643cc694487f81020214691808319ea349c1ed8cd503ea340c335864d10fe0a044704c938132021404080830f0a21e443d84f706c2216c463825711ea33d464986ff0d5e1e0427884ef039a00ac00f80e1056234440fb83af010e02143ac870d0dc123d643580df06760cf4015909709e521ae27884ef0056425c19f425790d621e404c885b06c2231c37f88d301020214693887b09ee348c47a801f09de14cc68f82571912010c0208d1107b6335247ac09901020214691887910b60d8446386ff11a6020c67a8d2710f613dc3c088f50a6e14cc68f8257191232bc68881f707b63354087807d028d32be155830f0eb1095e05b800104ae01aa47ac081010a1bfc43c878509de00ac014846508ce0ac468e8d1103ee130c03e8d29028e1a0466a858310b1234e040808505be22041558d1084af02dc00780c3010202143d487b3102620ac24c85531dfa164c2c486471a0633ac69281a704ad228600e801f10e30cec06f84ee90d721e442d88c71d821abc43d84f710e2037c1c784ef08ce21aa438cec110f613dc19d802b09de14dc299886b810e021435988e5114507de4408870831f1a8c3ce409990f2216c1b086af10f613dc47a88a1118a063c3c2878101f219ac07b80fb01a21abc450887b09ee021c04286ff03ee02644358e311c5e375c326907b11c121ae0688ec106760cf4135886a8fbb1d842f541f7816e00040438085016a0074024833b1c6237cc6578e2f1bae22047b48efc831f1abc450887b09ee231443d86ff09ee02c40238049007e02cc0f180b7000202fc0418087010202144698e311b8e37cc6578d6d03ee22046eb818f00ce1ebc3ee82450c9a140a469c4f70162012401f801d01663b0419d838d0706342c44088d29a17020c0438dbf1bf638240fb84531ba133f60e985f891eb21e442d887b09ee23d406980f709de1194651c467098523d643d84f7118e3c44058801f007e13bc29984c291d31e1484b488184fe09ec44048c791421abe04080850d5d229e45380b1016a034c84b84f0914f011c2c1488581a2034c19d802b09dd0d8642d8879010202141b086af91ea221437f889d11d10d8643c885b010202141b086af118e09d41a888a6918f02140438df30102348443d88a109ee328c05a8047118d328e04380850106371c0408d2103f2231e1ed8d6c8d5f0d8443c885b118e1bfc450808701023b0435780d106760cf400e826b10d60edc07d8d4b1a363454173887090d71bfc0418087010221ac68d8cfb1a2a34bc21582e1195621c447cc0fd062921ae37f887b09ee020c04380f7016a23e4215886a8d5f21e442d88a11d820d8446386ff001a030404380811946346c3578d2f19fa0aac13582df05620cec6a5804300a20e3c6468d431a9a418c34e90328d5f020c040808719f608bc7608d1b0e9a0e0c6a58d4d06761a7401188a31f3214e43574cfd8102021c68a808319f608bc68d86ff1a5e0b84438831500ba1d5467cc53d19630e3c0704cab810e020469c8d2f08a6342a651cec10dfe21ec27b8083010e02cc058801d007e) (q (ReplayFast.packedGroup 6 0x31bc36191830b5e16cc2e08c3713020ff42d5816b172d317662e925b140a42044fc525b824a49642de8d571dfa314a92cd14918bd491692c925b248a2c0292dd25b214a2cba92dd25b20e633ac58f525d99d62c9a92dd149164949665a18b3516822cb458490818eca16f48405257a0e6352292ac7610dc5494e2358572a4a309040f9524fa0e6452462a524d8ce21adc3414c5da2923172925c5590ae549265968b0922922c8a923c76d0e261e3a922cb0b19d62c0a921c31906aa0c5a704c37d1a350d661ac85371c1249063c18750a47f1024530523d88723d1291dc3d50059382629b84d901b2382291cc7970ea138263aa83d51c1146ee5918b2d229315648bc4e0986ae146c1968e08a28b188c61a508b9e8a30c2709ca1f08262cc2603c40d18bd0d6643384f508ca0d641aa83b30d26384c1968329063a132c8db8c0723d5384e18e84cb2375301e83983f7081228da1acc86709ea11943468867180e0d648a24dd587ee2dca603c86709ea00941948bf3063a132c1b580890146143407090b31baa08e411285ad229248ec8398e1320e648e46038e79211548ee6b388e3245b48c49164dd58996219c27a80250052007c0a7842d06d6143419480a301c242cc2138dd49b8f371c50251e38c32461612086529bab0cb4194831d236e08dc91d91e320e637546348b93087210546f3816912f937566ea89dd180e46145b751e3a3c631c45cb8439082a35b40b48980a3c7478c5b98c0b230a278291dd23b20e623da91dcb23136a2cb48c28ad6a47341cc91889eb1cf22792918c12503e548be1fb8b84a45b27b473c89e6a29345245918b2d1cf22c5a8fcc0f51f0147ae204840d14cd37566ea8d48a3c737546a351bba24641cc59c91a1882628828cec4131325451627a84652289461630c8241087237828a4d073163e2ca473c8b12a28b146c3c1875aa27f41c4894c40d18ad449e3cb866aa14741d4609503b8ab244fa433c86709be180c05590a30bee0744893903b06d529762048a5ca24f428c88f50ed8b7a15d281dc26b21da40ea891cd271685447e1c1911984e60d02802d005037543b6028887ca147180c84b48678c06219c2fb508ba0e62ff25e0c4371781421621b8bcca0ef09ac349506595c62c4c82dc4371e89413e2068bcca09b10dc20f5045824a437281dc34101ae00b2819d027036d274620f89d09feb09ac3474fbf9682420459a4f91881a3c9683990a518f53bf63619182987b41cc8528c3c9d6b1034743c3f7174539961fb8bac9bcf384c2068de69cc7100c4e14de79e8a30fa6b6c8e3081a35b26e3c403138d35b67a28c449a8b2d0458b8b350eca16cc84048f7967222a62018ad2913f12042614867863a132c0df88671b7a1e5c45488f7113e42940df831d081a379a44fc40d063a227a47bc4cb063a3514852831d1ad922a6454832d03b2136c6de87970c06137c26588f71b8d38c62068c7a91ef0c7447b90a5081a23ea47bc40d11ed22a66de8797065a076430184db09be0c7426588a91b8f361c01680a3139922a645290a5115136265038125185135b68518ae894af1c4c88d49b78446095246fc22301c1219e0df84db136e219c46f90531b8e3d446b68a57081a0fdc1fa8b9a94af0c742128ae091bf137c46f8a57113610344734a57865a0764301802d091e146a46fc32d03b2180c26d84df063a132c6c488df1b0e00b47188e2f1c62319452b8c6e9c630ed428d805106d5295e718836b0762146c52b846b04fe1b143444e31852e102452b4e2fa0e642946334d89863a132c6c448e3881a31c246fc8e320e6237a70bd0731c2710346344e09890600b2433c9b710cd37ee12086569baf103460f4d67881a309a6b1c1bf1769353683990a5166d234683990a51839219e43384df1ba2375a466c38f0ea9227e2128bd290d306dc25e81b290cf180c28d84df063a076419688cd0c06146c240832d03b2180c28d846b09be0c7426584831b8a00b40668d2d113e219c0928dfb0482359c3248d6290cf219c8398868919b132c2408483005a234483988cc90a3017c02e81b510a235326fdc1250ae937ce20189a49bd3090c47f4de7884a2f526ebc2730682035c08b802c9bab04941208d5d9aba113c6af4dd1803a006c1a080db03b5371e06880cf0682009c0ed4dc5821e053a6e1cb431b83100c56b4dbf95b2100c5a24dbd8c061e1a4b0c5b712c1362e0d985da976b09040f649cd8906146a44fc89f20e622924dbc1bf09b6137c18e84cb01120d6428580a9014626dc4328d870d2636245da908313992ed62128bb4939b10944e64d89965241cc5964d878652075c07048659136219484188ca936f0d6404489b70d2a06fc18e84cb1b0e41cc83a89dc9b0f41d44f04d6d871a4474116802101c135965829073161126de1ac8695136d35366b28d870c9a362a4e7c941080624aa4dbc089136e06fc18e84cb1a9a420c21289d120e6273a6a6c1bf063a132c19481d701c23534841907310cd353684188689a9310344fe4d47881a2812695c38f0e6926de1ab8089037e0c742658d2b004e07641a0838f0eaa351c83a90a5136d351e4da82411a8d348e2d78d230c92193c6f4856d1acd348e6918e630c96379a6a3c1ef1369350e3718673084a2b8a695c089037e350c6954d45a1462b9a6a1d07510bd34e656986b915a9) (ReplayFast.packedGroup 6 0x10bc1e68fcf08960eb43aa4c138eca1db463b48cb80320f540ee489f881a303460186191d9d2196204899890c72cc458e8b110eca4922428c6190f25097e4dc91e3164d00661ac80190c06137c26d85f703b2075c12f805d00c6227a12fcf95250e0a441b2401986b2180c2fb81d703b206fc26d84df2166006412f88cb1826303c60b8f95250e0d94144827514921b1c8a3425fa51e218c6c58241011207ba00cc3590c0617dc85981bf2522006412f8dc51b16022428588651a4621426c5c01900460d9c1b483b3055d214630185f700323714031805f0b5a097c02f805d1b162142948c35909b6180c2fb81d703b2137c947cf95250e09b41b2528d872a1d52943cf95005a4a160548366a4ff18248595279a4c213d261ec0cf187949ae120823d12f923464688f2524d6183423f851b06ae1d52792c8d11e4a183406c90bf065a02ac939926910f949ce2be857f08ca04bc016526988ca15e401681cf041145ee31185e49e4b0cb44688f250ba645ea92fc76f2493188c3c9517b81b242fc306857d0afe199c23284f5005a034c06e917a9e4b3c943068fca90ff00b40a3887ea20b102c4c44f2591a23c9285fc60d091a02a428d4fbb81ba112a7aaca0518be478c6384f258c1a11fc28d83570152294401484f51c5f14dc3aa4dd18c4644926c3c57d0afe11947dd4c3d83ba034c01484f49857186c6154c0b88062e4a5ffc40d18f12f2e00d801f03ba037427a4bb78c1a2eda468c8d1177311fc43e48d18c1a17dc4688dd1176f294408790be91a3136c26f81d303b2234400c8a518c1a11fc76f85830bae051a468c1d9065a18346c3802d0146219e246851a8f1703740ba435990ce2fcc18e84cb06b218440558bb90f162edc79281e10412081c7aa824f035a067c2d58a51179649a44684bcb8996304c6058e7917fd29465f980ab0c222edc79281e10412081c7aa819f035a16ac1278a51063a132c93490a520e638bc61e905b17953d56882814d06d600747aa4f25804e00a41a080df09e92ede06d80dd24bd294618e8bb714a13c8e2048a689d5300a400f814c8f17219c5dc878b1d521034934831d09964a146134ea9863a132c9348d64978b104c50c478b90ce0d645dc878b081a49a4265831d01563aa45e28f2320e645246344f23a4d20c7493f478b81563aa45e2831d09961e2c8a4907324d22ca23c5c31d099649a43c54ea98c2241a489380df01ba093c1a0801d004e07840a68208978b2f14206927918bd2f1e00f82ae978b02ac30884cb24922d0c834927301be03747914bb986b2219c5dc8bc7081a4a1c5dc832d01b20c742658f25178a3aa4852840b13213c96943831d09963c92945c403173d4a262018baaa50f4a1c2068bb89d53093c8738133024e3aa40164bc5865a02ac5e240d9804a0362943cc5f176e309a941c24f2503102c4c74bb78ab202ac30884cb176d49de2ba856f07b646025e3c86706b22ee4196831d178e49dc940840d09964a0c942d073183d4a0e7a384cb20e6132c8a4923918d14a061968bc7063a103493fc4cb24f741cc62b527790ce0d645dc92771ace3d1c91c927aa4fb06fc838527b881a49e62ac84cb22f231c2927c5af0b7e16c44c7924f188949de6038bb8a4bb2d1492e8b30a4eb1dc421c8790a4e727b41035271961a49be2018acaa4c7100c5675129848e0382827c2cf0d653d1e29b84f51d53119443e4bb99772350e240887c978f18443c380ab0f2e2f1643e847b178a036606c84f4978b184423d848f09ea00b406980dd039e0824103812704b92ee618e84cb177235925dfc41512712ee6265831d0f1615640558611176f41c40df8209023215cc4ffc46b10f927b612789d1882a24f23c5cb2320e62c7a1acc86706b20c742658d4313da1e2c4e8926920e6429460e89fb24c62f2a4e8c31d099649a483990a518a91e2e43383591a8649ac7a88bf3063a132c5db8bb913c2156493489f913a217943c587630ce21ad44ff4bb997e60c742658f471772156409285710ae645242f285af08d62f1c3118bbf098216ac7548666976f219c1ac831d14a341345e249ed863a132c93489ed20e644a45288bb71e8e2772528d26913da132c18e9073225249ac7a88bf314a2239435989f694a3132c18e907324c6413a171c2e30d4d27b6934831d13da29445dc89e11e8f07142124a51a4d227b46a384cb24c63d1a4f6cf5113da302c629812507ba09d413f8a5124db0ecc189526b8a6e0e3c92f47dd8fba1b8a6a1c86706b2350c934cff50682037c933c4f524cb11943464d43863a132c6b2926520e6350c5718b1f038a26c2932cae7164626d4931c1c520e1498629b8750a4bf0d0401584f4a4b7173c2d243599fba0d62927c16b0b55491635e918c9f7f0a643474f9188062b52753c40315a12b662018ad89a9b185c3294d45879a39924c0c3cd1b810d661ac886717e60c7426589811f2235324c0c9811a8a359c206860918be28142ac81250ae215cc2f285af08d6188c62285ab0a36199c260822501463a9a6a2cd6516861d947df8d450b5e170420185ab127a05ac56b4c5d98ba1b8a840c5cd0b4931be29b873493d716bc2d24981a48a26044688e2f249e31bc675907313d531be0928f250dc616f462ec7610ae126064c08c251826309c60d86c3230616bc2db85a517fd260662e8c7118ca)))) (q (q (ReplayFast.packedGroup 6 0x244282846b0d193d4e8b0875497ff2bcc2de840317fe2b2260dd1e3183535962018a6a986f19d438c86dc983717dc3c381bf0f2e29d42de82410ca62ed4201861b023e29ac53890b9123d21c6438854909962ce457e846d0a0a23960488a7e90e3132c4388783258922868aa87508fc71f8c83948718a9221c2449d0451de921c626591e3251e106c43888930fc711b43398ef506f6141490a86830122023c13290f90d8e1f8a449c8710996478c947808514da0c7c77a870d0e361d44449873b0f2e17dc57981bf0b7a090432986570c4241d40748f8090e32bd453b8091254e41d40f78b290472449a435c1bf20e906ae2a488711fea30dc47281ab1ace1034760831d23c6132c7a941ab8a9221c47fa88a1016e478c4d4860510d6074c10384e50412124c0a681ab035a1302472cc370a9221c47fa831d1aca306c760831d23c6132c4724d658996152418e88711fea30dc6b24c1b954e2f7496f8c1a91cb41cc47286e125ae306296dca9b25b30a041ee4c5d8a6e038261bc54910e23fd4760831d23c6132c61b8c5d1ea6427c5024f53a0e61b8c37086750e1a1ad463b4c63849e053262ecc370a9221c47fa8ec1063a10348f184cb25b2427c4da4c378a924b6c4388ff5063a478c2658c3718ba2b0c5fb92df18f1317618e91e3099641cc9718c5d0bfe1b84472870d0d56318a62ec125063a132c8398c6925c21e5c7a98c5ca5c7132c18e9073024a0904970cabf231e2fc261bd2d520e61b848228c36a5bf0a0496ec09106a14b6e2a488711fea103426591e3063a3b0496a92d9a0e61b8461b92d78e1a1ad2438c027005221c2947c40d251e4b5653d8b3515f24b4e23692d1812214127fac8a124ca13bc7fa8eaca51f103494752cf809202ba965d26f1b8b3714586526f881a49ba2a4c54925961034966c3cd1b894b2e58683cd24dd4af62068bcaa4cf0fdc5cd4e13859e1ac22a4d2a10a913016709840d1809493e1e68bac9b8f21944dc45498a92371c1e983d525492ffe1208bb50ca6047c30d892f21722bba2a4cbff1b8e132c2a4924f18e21034596524fa49e31a495e8be8a49f103459492bd15e515266e391e3213e132c2a4926718f22d0c5fb8a05024a11b42808575249e192486d8baca4cf16f42068b352306100c93386b915ae10541d98b3b059e4b2676d893c8a932ffc6e3909f0996152496489fd257a276a964c241259204945da81f3037e0224217836708624b1a964cb3915fa4af62368505257a4442963c39708ad4b161e6840315a64b0e77a92c18e1a1d422a4cdc7213e10342a483cd1be54afe28292bd84ea4aee04483688a9316f41a1873b099609041e6840315a62b24448888d20e63bd4329865706f6149420986210f1a15247778456a5730ecc3aa52b78d72460a69cc4031a72460a95ac7191de937062068dc0a5670fdc5b352b188062b22957c3b3255b0c6c954d05906d52ffe5ff832d1b8e4aa4952868f00520d5494d84eea557102452252a9865a1e0c69392a4a54f06fc2fb52a58d1e1a3415284651d5a13ba951c413142d4a863cb929f8bfe1e1a94dc5370ead495e8b9868c9a4f07642fb49e78b5e16cc2d289e6986f2cd44728b3297ff0c746e391e30996349c94f8c371a4e0c746e391e3213e132c5ff89eb25352ffe61b8d27063a371c8f1909f099627ac5ff86e30ec215c40929256986f349c18e8dc723c6132c61b929fa53e41cc6b3529f9836239460c86e1208b1c343554c379a4e0c746e3909f09964114839929b186e28145fb8c45024a11b494ec5570ae530de2d78c370f2e17fc332529ba0e6351c092840d17ee11b42ba50459a4e427c26590450f2e17fc854929b024a352294dc40d187e4a662ab8570a08b2ffc18e9257081a31a48228c3ea52f09042d89248a52b155c949c46d0add4a462e885a4a51f1b8437190730e1a19d43558b32a45b16f48c14d27a45a1e0c265831d2116349c3ad5267966a1b1c51252498c36194a916c42d0bed478e233853309dd349e1d98d2720e6468261bc5bd0b6630dc8398c32a12f434c261508b967241cc5a14de7897e01142634dc78c06425c00c48cb8a6e1ce212fc3f7081a2dda00cc25f0032232c06e92669b8b0fdc5bb4c05881229625e5c3f713952f1e1fb8b90913f28a41ff8ada84bf0d6400c825f0a1a0d9c1b483ad0766227c80880dd09ea2c061368bc6913f10bc1e98bcb055d097e859835900322fcc26588cb079a097c4d68d671602227c6028c0f182e2fec339876516f3157c3b14b01960208c42d64b01885e08ac2d6489f913e2c0421c8e7916d12c0621c8b6a935b2c045658b03161a218e30c84391da9097e1ac88cb0032037427a84650a3602241e68bf30996097c4318b79135a10c411885ad1b1615646f386730ec61d943b88b9a9b1710346284d6d8446089c2174b79879a146c04489ad086208c42d691491e8a422c2018b78935b0f3421781bf210641c44df840313dd218e1ac83cd00322fcc4318431046216b46b6486381ba13d42328bf3099610bc11585ad0a36238c044922d0482371a12fc0191196037427a8029003e053c232835917e6132c4d68431044e08c422085ad10c6348c12f914924c526b606e84f508ca2fcc265842f079a06fc11585ad0a3602244d68b3115a22c745888765087249224d6d07120ea26b2465c3591196) (q (ReplayFast.packedGroup 6 0x7740d5485980122fcc265888310b2499427a853724c21aac3cb8893986e2c848a48b2a90b3078c58f85592292179459486230c121e5c58986650b5e173c42c857091072fcc26584f324ca2c7c57a85591d1245243118b2921022c4a202cc370d562bda0d5d011085d002600481ab0e021c0c3c288e9080a2f744f08aa7012217dc0df81ef0472449c8514405835623a400484050dfe27742658ef511061c644ef48838dfe27742658ef50e1a224a3f1c353155e1b723dcc70d0ea91c762c98ce4880b1ee420281ab00121bfc2658c1f0fc60a0438e870117bd1f8e3818aaa8f731034202471d8122351c77a44058356002437f8b051612132c77a870d0e32224c583409981fe33d2004c1ab0e02478c37f8703099623a4004809913f226d44d089e713b1026638086ff0e061e1404c92d5024a4b640928a9a81332fb459a928f157900262658009013221c40d586ff11d21c746a484048e3b0264202800903561e14947455b9062206a04cc405035623a404c8701081a276a04cc405001206ac38086ff01320a04074c12507b902662068bf080131014441899b0012132c20d808f88da3bd4839871d242a1414280828321f203a43dc40099106266c23681ab11d210143f1869701321cec20d84cb024a1414047846d0ce63bd4839855b0e3a00247ac92150d0615d43fa827f107a41022adc46d1dea41cc1bd855a933706ac3818701080a103454e488383561c0c20286ff081a2afa3f1c0990e06132c3f1899b110630dc4cf488388da1c0c20d84cb024a1414047846d1dea41cc38e87191106156e90a857304f243e42ad855d1e9d266e3808703256a2a623f1c6ff0e0630dc55d440583561c0447491e30dfe132c3f1899b080a21c4380840315f9101657a89b101222ce4282846b098610142038a2100fa24e24cdc7e303561c0437f84cb079a2b244388ad28fc706ac381870111d21bfc20d84cb133629dc53687e314fd2a8630d878e91271c048f186aa8a9310344e542578b7a2caa0d5c8930356095c206909f13c50c7e18e86e284af427c4d441ab83563f7444982570f2e132c18f8d67081a4b0c60f431f96124b0c5824257899615240d5889325c6359c12b831f0b5e078c301840d183e0a04888846b25b52a7e23588be863f16bc5518aa715562a8477a85b70e322a7c60c8aa484af13dc39d8d6725ca095c2068c1f11aa305c8398ef50482194c18f871b0cae18843c68f81073e115a972c40d15554b8e5848b0516062c341208ef50e322c1c97085af0b6e306457f52e18e1a194c3c692dfa58e1d52449c1ab1fba224a7afcf5f0eb53d967b2875aa5b7146c3f284c8a5af036c12a4893a5ae224c84f89b907ee0f344e552d7881a224c962c3cd213e37ca8b0c70d0db943161db87549ac703ec3aa4893835615244498d63081a180c86287970cca102c2ec898ea18b04948b08c70a11b05ac2d34e87811207ca6b1c5490356224c26590c51ac60f347434d63a586049430185031ac606fc1409083222202248465161a54e2ed2862c549081a224e4498dc3879a370a47bc6650bb22742449c4cb079a224c96188f69feb1c6459f48938f2e224a7a9c3b7075e0382449c4cb11ee41cc77a8503037e3d4c56d8a7f166210e44494f539ea63fd421c8ad09feb16f4120878d0ca53d4e6b288931d4d306625685a497b7090411e893693af02744e64893848241d41a3845690d70fdc5b241aba13e06ac43589e123c6132c61b89df1126277493284ef0a6e1aaa449c4cb13c230dc4ef91e3112521ae0d5886b1ace2c224eac5af097d21ae0d591e30a92132c4ea926509de14dc35589d7186e2f6c04892610f2e140c4358c1093af30dc55249d58356152426591e313aa2c342658c371556275c1408ef50e1a30640488f529833478c3558bda93af478c60c83cd0d56275c5b749d5881a27526a3c353155f1c341cb875493ab29bc5768b0501223bd43868719160e141423587550d66130c1c2830d01fe0ee20d5d09f0a9206ac55789d51a8d279e140846d140a1a1c3b089e70add27562a4909f03562abc8f184cb13aa499427785370d5610345ffcc37140527562a4909f03562abc20689a323c6132c4ea8871186e27dc1e686ab1386275e386927493ab478c26589d51dea30dc38686ab13ad2abe8f184cb133626d455789b3a4ca13bc29b86ab186e26ca557c9b50996269c4d8887188da41cc2828349242906ae2a481ab10e22abc93284ef0a6e10345fb8ff515852abe2a481ab10e2103409291e309962a6c5578091218a31e2557d2db17d92a6e54d8abd08da15d42b985af0aae16945574871a3c6132c53d92d524ca13bc29b8bff168506ae8f1854910e206ac93284ef0a6e1aac265840d17ea3fd485ccc3715812fd661b8bf49feb024484181bf0ea2140e3c185f6835721c40d58549024a132c2068ff521721e0c2ff85f122c210bc04892c308620f3428181f3174631a43268ecca1733fd485c9161251f02449539082a2c3132c9618bf0a17304943cb85f7037e420c0488bb517d13fd60928ff50f06358a7fac4cb25862afa6b1c7970bee358c55c4c1b8b6616f461948718a9221c493284ef183614dc92092610f2e2bf453f85f7166202444354c1ba4ca13bc29b91e318362ffe9208bfe9837499427785372482306a5ffc4cb0bee1e1c0df879717fe) (ReplayFast.packedGroup 6 0xd640f784cb004a229c4ed89f513460a043f1911108d613fc2be85af0bae195c121890c914f002430088871a4e17dc0eb802513da217c1ac81ef09962a9c55c8be905020244282846b114e15f42c185d704b226140a3823d135a33fa553c6010bee06fc55e4a9787ee2a4a4f6c009110e217c3008d270bee075c1ac81ef13da1e5c33285d5220927b644389fd0c0217dc0df8c6904822ed408c811d0afe2a9c2d7924883df06fc2658a7f152e07bc3808797224e27b433241ef93722ce4598908b048207b40f781190692160c2359110952f26e40df802515fa2cc453bc09120e927b62ea825502021d6a1acc40d258a217c00488870c0217dc0eb8d2706b222a6380847f176e160c023851a86b306fc265802503e2090483a8bb5115204641ac8ef4804b279c277802b004a007c43f85d51b0d279e3cb80d3224e477c33241f194ea2bcc048850503e2234623581190b0522a657a809114ed217e42f89e709b6137c38180090c0217dc0eb8d2711a222a426589ed1dea1c343aa83cd07ee23047ca49ed8e0623bc7ca928706ca0a2491f48a98e0622bc54b485f93ce1c0c00486010bee075c0df8d27110e234420684db09be1c0c454885f1f2a4a1c1b28289233922a638184db2542132c454889b16523e543dc8ef49153132c12083cd11523bd49708bb50b5e27b254bc3d3250d279e38180090c024a842fb81bf110e279c54b8601079a499c5e58abd84822ed408c811d0afe160c2d7846b0ca6186c55383db22212a9e4c485cb187d2a5e20689e693db046486449e7a3c6132c4f38b391dea1c343558ff493cf0f3445491e309963bd438687190d563e424d6c60100a2256e026858286b315fc2d792e080331bfc93240098032002458483cd1ba907de83b833a8013002400c81f706b2224c265895b081a30dc611495b8dfe2fcc355868d0a6e11ec27a48938dfe4994279435986b200244498797003226b44ad8bf3099613c429b8ef50e321aac61149ad881a07da4adc70109964b0a449c01903ee00242068c0d182e186486d83cd16ed21ae26c923a86b300646eb81f790d61e5c00c800906b207dc582435980322c34004886b0f2e224c3808609224e256c1ac8abc92b71c049304893803200245f984cb09e214dc95a86ab160d21ae00c8009079a26b21acc0190e060d641d98bc490b315642ab8c308f1308e422b41f78dfe279a047cea71661006600c80090e0213c43c28789224e1c0c06f84f300560cec00f802901ba07dc265808f1106093c42c8f30811f21ac00480190f0a1c0c0fb87010f1213c489380df09e600ac19d801f0052037426588930836220c0f1824f029a08240df808f10e24b64090907112b5023e838808f152d224e435800900321e1438181f70dfe1c043c484f1224e037c279802b0676007c01480dd0996220c127814d041206fc89f486b8996002400c87030e0213c427980df00560cec3c2878903ee1bfc89380dd003e00a44418aa7049e21660a6927d0411023e438808e8f13002400c870109e6119437f870317e6132c3c4886b0ab245245f38c6508da27542b747898012006438084f10a6e2fcc449401990b200643c4879713da2d0c5029283231127b63cb840d136a27b48c44ab3a5821e3a435cab31646314c62f8c4d05021d942de886b164249dc8c0867d8cfa1d8a590cc5f245a313255bd1eb22451e260048019099646ec603914911c5006600c87890f2e002455b8609224e2af429b9238957b13d4834801f01f2468a55bc7890f2e002455b40198f121e5c0048abd00323d1c3a84abd8f2e2ade93084f0933f08e4333478980121e245f9926509ea14dc449c6ab0996224c4cf4aaf986e31b2449c4cb081a224a4efc7190eda1e3a3c4c00917e6132c5578ab70ab210344ef86731dea17943c48762957746043b14ab797e6132c20689df1dea2a8c386871918b60fdc35982cf17212abe5578ab722922cc255bc5590eca452459486730ec52abe58f8b1d164e16f48c18ef50d721b1c201870d164228748278ace954f2c7c578887114e52a968098ec486b300641ac9174954710245294a9b80fa131a54cc27514bb022418e836890b3002442c92651fba13ca435d2d91531216642c800910d6297409284cb081a2b0c63c8c5f25a6156492c8bf718e215c43cb860921512a665599149156d29762658b2325aa15648a485e5165a188c3cb8609207a2c5a435c1e30012036400c84f3005600a492b800903c60064279802909e2037c06e85371106216400f814f08ca034c2658a99024a2a6c551879725360ecc1e6842714ba21ac2368d831b021e346b84aa384b63d546918c709537132c004885903c600642068a9996462be459a855908da15cc83881e90a09279e932927893c306fc21749a18b7a2e4a42cc00917e6132c4d0885924ca13d429b92610d561e5c4cfcc3718da452462d48599342078c4cf801910b2049400484cb13c21e5c30486650b5e4b0c6ab8c5693c3132c09289df25b22ad48a48ab893bf31a48a48c5693b30a048a349a1881a21624cfc00909e600a401584f10a6e037406f885903c60364441831d081a1d44265879724ae41cc5f88c571b72385a465cf5f1195266e304866490b300245f984cb10b23bd438686ab1dea30dc590914916561e5c96048e9899613c427980df01ba00a4839831d1107))) (q (ReplayFast.packedGroup 6 0x16e44a050a38cea1c3c36f50119282100456d4ff5882a24ca471c60f11c6221c0e9857d0bf634e429a85c90c85314e35886ab059a1cd2587c61b0c322c3a471c60f246a238c81e8137028647346298ff5028204bc84583d30d220aa4808802d21522c9435e90a2964b2bec5928b412173133c60350a99fea42048c150a3976e129c35886ab08d20b34637508b882a24da840d077126e16ec58850778b8616dc499503d8c1e160a808c05d00c6130a7facb43164e2bf4267925c98a747346294fdda1e206ca325c64b1ca6193c6f0464b8c9619246ee4fcb9bbe39443268e569f770f4c91d4f9184ba081a3c5cbf309e21e2c2d64f81881a0fdc20589569eab081410480f904b93d3e30b8e889e8f1034798c3f7081228fa792c38306753afe14f86909d0b1da43b58b7a91c7183c471888703a617ec29a8d390c8648d42458e1788ca13ba6eac711224933ae30792349437133c67548e3890a286c20688e3239a1f8c6ea8c609baf186c91b4dd598be1c4455a8be50a8e220a50dc40d11c6286c8e686191d7e375460384cf17f21c443c787950eba1d7c21886df0bce278618e89e09bab18643078c8117ee151c32885af0af9362e30c90db249d361e30781370bae16126c1c2cf0d59238e6c5848511c610346a387e318e6359c5f44d818c4648da6b3c711099e3a1455086dd063a10c43b0842f037e3a0a6b1c7130d7a1d126a4c40d24cd351e24291cc9437286c29a88850c8234e606d8d23846a3b1267fc7051fb933d63828e8a98a71c14626c6111f95286e443860f143613cc2328583023230f61ee8c2b84ea1a42603c6190bd245e40df87610ebe1b8c3c98bff863a234250dc70514352fd6311878e87f70fec4c24bed87ee10345f3c3cd17352a9e3b7879095431c4436e875d0f2127b61ee835113d702248a7498181224942441c3a10e9121fe140868890d71db43898aa090bf157c8bd47e38e0a1a320f8c00903e22d0c0f88009130112360ba85ac83e300242068d44835716bc86440d98dfe1a52012c61918550026004802501b206ac3038797224e19942ea89ed09e213cc06f80dd005600a400f8465154e21fa0d5c025091a13c429b81f117e6132c0d58c370d562cfa0d5c02503e212342798465003e00a401584f10a6e034c06c8bf30012132c435885f0c1e160c09b87e303560c745f690730dc619d463b41ab8e06037406f888307660abc1b481f9035526ce205897a9107037406f901306ce07e4217485f804a123427884f30052037406f81f10996220c18e89eb20e649ec5f88c691366186442f49eb804a123443584f300521c0c01580d924ad21ae012848d03e2002443584f3003213c429b8bf309962f9c4f54bed89861d54359830d1e052f9e30786ab0ce642e40f7c28103dd27ae35589ea90d7009424684f3005613c406f833b005221aa5dcc5af0ca512360f8848d004a2cc4593861921b60f3456d48a98482115a246c009091a2ee4246800903e200944544bdd88722e42454c60d079a22a45ee8673178e499c0f7828117962a4a5eecc5718d22e8c5e5c61921b522a61e988a893d730dc63b448d80121c040f880250996123479283cd178e499c30c91790bd21d7c0df88d10f2521ae06e8882891b03641e689eb091a119427a83d310d527ae30687010b06146c0238eeb015a034461e89e788963b12474c04701f602b2453c6230c3230ea0f8c02503e213cc23284f101ba037c00488a7081a00940f884f308ca00ac278853717e6002426589e713d623a43078583026e30dc5db83cd0eaa1acc1d98f4c977f100c20a892a93d7279c206802503e213cc232800913d6183c2c1813717962efa4f5c025081a07c44f3870309e600a40158bf309964a944f54bcb8e061a324f3c40d004a07c42798465005200ac278853701be2fcc00484cb0676279c3078583026e30dc3558bb7882a24ea4f3c0dd01be220a0f8c3d300120094306870101b207c485f8bb70156279c28d4bb78012009406c870103e242fc43584f50052294250dc48b0d19219e2098a1a83e30024206802513da183438080d903e222a41e68bcb10ce49cc2d78bb690cf18344334bb78ce622a45db8d3897972c7c594886315a52ede5f984cb164345843554867814e219a454c60d0e02036424592650a3613d4053886a83e30024206802513da2fcc26581f113d63bd438688a8957b037c7dd48a980120364454848d08ca21ac27a49eb963e26c459486191cf2090458989eb0ca5229e3038797224e229c553c58303ea1e1c3818aa494f301f426149ed8c1a1c0485949e7a4d249ca4d9c31f11052346218842e91531834380851b0b06011c6b180ac914f037430389e690bf1d8474447e38e06495a0fbc623186507c630687010916499428d84f501be034c06e81f7015a006c44141ef87ba23443434025801218042fb81d7037e349c44381ef03e2217c01287e323c61bfc265926509de14dc3558bf5155e42e453b8bfe90bf00240f7848b23991016146868e83e300240f88601110e22a42fb41f183de07c42068009110e478c37f84cb136507c620680090c02221c69385f703ae00940f781bf23c61bfc26587e324ca07c427790750a6e10143558091186e29e23f1c6ff0d1e0a44952435985221a3a0f7c009110e18042fb88a913da19cc004888710be180469385f703ae) (q (ReplayFast.packedGroup 6 0x17ec318862f13ce13bc068801f22fe318c8f552d58b9a42c2961c62d213d49a656282811689455e2e693169acb1c446b250c188162c3283bc1cb1a713b1603e8dc38bb213226b2d2d50ade1a0497b4d458ede1dc45c24c338c4643025fec0d30c892efe38892d4961f093c7c045e3849e3e920aac5590abe300a047c08f0bc605549878c6892e3183c2bf488792fa16ec619419f8b6e221a0aac155011e178c0cf48878b8625c23c5c5b717f9067e1e683c72615055604785e3079a2e8c3b8843902aa214462b4155833e4b0a047c155079a35241e683c7011e05563c5840d0f1605546a24863826e455a3c5c155078e370a1fdd2690f1505561fd8155079a218c7648f811d920f341e38bbe90c73b141fd819f078e05541e69263263a16f44318aca833f0f1c443819e87f73b141e383cd02aa4b0c1fd8d65161e498c83b8db887f70fec762c40d02a90fee9618155078e4c6498d415587f6055476483cd1f023b12808c7431ddd3b161fd81551d920f341e39010910f3b2430783cd07aa0f4c44381d30bf618e476289e70282035c068802d04ba137c058820682ab05541e68a9702aa0fec307867303dd05561e683c702aa4b0c593532788162612992c70108fe1442991c2c90d614c8616392e2a60711ac2be523b88f2160a8b0c11922c142a63889302a0ef19cc2db907721524a942358aef24761a1a98fc415123d4c7630c8db8a6372c3c6dc53198b6e34bc57f52e380fa0c5a966cf8120214586235858482ab0fec5a18adb1636185c2af8e8902aa2bf49528940936726cc5934c078b9215fa55ac28b053600b2519c2cf094e1ac24f6c403146521c62018a2e8c6f132c2f243fb8bc60fec63483c7079a2e8c0cf90db0c32315a1fdd2cd078e18dc6388ab916620f345cd87710ce60fec8b0876287f70f345cd88e703a618142fd84cb10e22fa497283fa93c31c043a846378c6e278455a861921b60f3454949e18c6e4b341e383cd25fa4bec81d81bf0ab219cc97187630c22301c4f087710db227b456d5317895a12fa971d2fb25b64aca31bc3c7033f18140e983cd07aa4b0c84f85fb0c6e18e44f380d701a24b8c97284ef23c6007c8f580b1040e06b40cf53158e021442989c7010a354c4638886c525ed4b361e392cd16194c3e1e3930d881a2ca2985c403261310345695307881a2c12933d26716614c162068d64a6071b0c97b5263881a498a980c07d09894bfe54b8a7ea5fb39945a152b3a5662bf297dcbc7164d4be618e92b4a5ef451c3a3834525694bd607a874106ea3bba979c5c10b6625ba978c7011d154bbe20a8946a5db0c741a652d5a5aa3bd2975c76f16f14ba631190daa5cf029c8f352e58c0a074c26f92c11f754b8e12e9282a5c318543c952db899e21c27a7c55f1e9d4b663af85e6a09f12b482750eb8a8e195a4f0c61921d618643ca903b0dbe10c44f052d589960e841a98089222211ac28952c588d61a1a617c6190c3630ba4f6c28113d925b630c861b12d93b161028f5501b6089c762419f833e16a2961c60503a6427c2fd8d39227d4b0609980a704114ad633986de85730ae435352a588fe361a3e4c0630f914a6e0e985fa8eef1ddc3b1528f8eb63adc26152878b4e16a429c8640a50708141038047029949f61c991a48bc70f1c2f1527b81a6190a45cc403117149e62098a2ca4e7129423452698a6a13c2930c29d0d2149661ce8746a3bf424c32950f9a3d642e602582088d9f20c43674d678e2249d25f3c3a10e8d2c962448690954b133c61b48e38e261d1a223c705088d178e5f385e321722cc22f1cb2511c6178c0e98cff1ace2f9c302909f0c2a1e643c38aa5047243e42de8652954b34e48bf80d1154943e65848dd516152c9667f85e31ace2f9c5978b2d164a427a870c7110ee21e3a860c7110f1d2f9e2068be7217333fc2f18d67213e18143cc878703a634e430a83cd218242e42a38655047245fc06889e6a1732d9c21c90b8a183436c5d750b997ee1c443ca4be7881a178c84f861521b62f9a6b3c1d30c0a359a822c53509dd362e08c91ea9acf4734244847707a60f5475684ef0bf52c9630a8dd48bc7178c5928b2708060f345674b2591c6178c5928b0d19fe2bf459885591686133c53f88af1d12185c58d8d8b168a151c8bb83a1167e1d242569044964b33fc2f188e31ace430485c85bd0c32025423591cd1baa2c9285cd0b915d9430658490f90b7a36e68608ed49acf2cb444d8af31ace2cbc6c5c6ff0d1a0f4c1ea91728bc733fc20685e3079a2f1a557c4ad098d178e8ef8db91b1616bc2ac85e317d2133c7448aaf0c2a30644534d8b9b1631c26dcd1df012a11ac87092590bc740ec1e68db90bc549665f48d67239a31ca870c09518e22fdc92c861921c1477e47191dea4bb12b4355525589f61d22927c70d0c2a449291fc4ad0d6148ee26785010a0a19241a492550bc9178e5fb8b67180e1dc430c85e30dae1e3a91bc5590bcd47ae102820901f202c28efcc0d182e309c85c8bdea377156474151a38ebe15ba34ac29f0d29284e2018413142546763b5876716e145ee3b88790a2c331442ac8c16a29f102448e49cf9f02273a89fc5350c8539b67368def0c9a39ba891c05f00ba06e2471c48511c543e630c8b229d97183c09b8ecb1e22082285fc6231d1142a630785af0b0a04dc8408b311636) (ReplayFast.packedGroup 6 0x1a342029172a75f04f49d54b53838a2d4a9d6c41512a54eae2ea9212a7530e8422b53a7823e15c29d2c389222d3d967b28750a7472dcc2d98b80a74301f40b585d103713afe1e883cf237a28cc8b98ebf26714e7e30c8ecca73b036c06e8734a73712cc39386aaa7330ebc34ac7290ea9123e37f848f0d294e5e1d787250ea94e56050851681ef03dc0584d2588fa1a324bcc9791c6e11546ef424d819e093469253939a923a9a9c5c60527154b3699492cc9fbb3f74101539187ea0c24347531b8eca4c6a9c7c43712854e3611a8448a71737142fd9055045e03829c4c7210e520d02999c22303c13146453933318a132ae1b4836b075a0d02488c91119554e1e30d8650922310344885385a25e31129c1c2a726314aae9558afca7032a8c593537f86420d329bec62d0bed4dee09b9170a6f30c740df84229c4311f42c14dff8e421bba6fac31d26b934c68d487549a4b07841034d179a2e388469883491bfd345e68b83450696349268bcd17068e37d2540c439086e2a029bbc43708414dd609a825ca6e707442fb536581be4d929b8c38307121bba9b7c6ff0d1e1c8488a86eea6db0e0c19c536b845605da7b0c68f1ec24da6028868c9ebb036c7ae5367a35240729b2c0d307714d8e135833ea0db08ac08981749863009c8364a73986229cc622536188ca00b29afc159001621029a0d34114fd376e3c98ecd1bb52ff60678bfca6bb1c34377531b8ede4c6a89fd13f0bf54d6e1ca8738a6b3164c64353578dfe1abc379826b267d4d5626f8510a6a318140e8935126a741142fd53518c0a37142fb84ef03a23ab29a7c1cd0bed4d3623193189edb10e47b6534b9a3e06ca9a4c6ff067e4cfc357534796364d162048a4e978b10345e25343886e2ef29a0caeb06422d0a99fc6f30e4a0ce299ec12d00593d863798f610d1d4ce61e79338a67708cc0dd41b582c606d299cc3d100594cde1c982d6864b0dfc19253358f1e1e543b6843717a1219e2068866a667186c618532b83a217ea50ac40d0826285298ec4370f254c661e583c900594c5e5e9871917a14c3e0e68247040904be307802d025e15fa859c60b21654bfe1058209048e078297ec7952236316c30c8c6ca5e302ac8ad528382d60fd2938c13507c13dae21b8f6aa29f16f45a45129849e199a6edc76d175125e622784511bb525b64b689790c4625ba655d3191956453a488ccab0826244248ed12907fe100448e512992ae104451f4913882a100c2098912a0ef292c2048b0ca0d310e421b8b569a8b1d946a2505181a6037412e4fb38452190a798c24d2251375630890509b8b18142fa4d3984660fd2619c3f5113d2f1e21b8a56977f11241fa489f93ce227a56cc2352025227e798889e94272d141d28a2893cf10345094155879a05524e7c539098d13663b78c3283f307e47504155811e05543cb92f083f341a426c8eaa82ab177c0aa81f9078e023c2d7860b26564ca20fcc155078e4c141e381550bbe370404789cf049e16bc305866d1f4a185483b8d3903f22b645df81bf13ce081496080d71f7611cc2528fb309812efe85492371f552b665df83fd24e107e6047860b049e3e943c0866d20ee191406f853513ce3a8428890f103f221a24e7c08f0c1616bc4e792c307aa4cc40318bf3094a3eec0538ad8977f37545ba49cf939e2efc2068afe939f17044e74bbf8b76103449841558bbe0f1c97f85af1dbe4bf4339808f0c1605549618dc5262e0a045e385591f522efc5d741558b5e055469c931c82ab4bf43398155261d34e6047860b03a634e484f865f13ce035c9414d39811e34e41248666a63b16bc98e808ea65b0a04888531d8c164c7433752b1894a131a56cc4830a25177e2ef808f0c162b641e692b10afe04dc99653318b52408c2d2532b9d9204dc127932b21e20812997c6b90d862cf2996c3c7265310544e746e3863a1b8a56cc3cd0bbe0f1c9588ad91d924b3256cc08f0c164ca456c90f1259a4cae09b81b695b32b641025329811e4c7612792cca6371db4621531999562502958c5df0ba6023a371c4cb0dc53bf606880cf089539965608281167d318e140827f14212b6609b92cc94fb093c3374a73899e2f8a2efc5df078e0f346e08e65079a0f1c2ef808f14fa1e5c9788ad9081a4ac42368c63012a29ca631d2db24c52b66047860b0f2e1e1c9788c6294fb0f341e385df081a2b6477e8a7c95b310348548ad89ccb177c1e383cd24dd35962068a6c91431d944504c0d870e112a541c40315051c2e2068b0a8bbf1c2c2ef4b0f8bb242c2385c08f0c161e5c3c392f1079a0f1c6318d651b89177e1e683c7011e182c587870b0f0e30342ef8d659aca2f1c2ac809508da2fdc5b386731f51359657e8b4314fe4b6c5934c0d811e0f3430581d3213e17ec318862f0cbe13bc10389e7003e034405845df984e2ddc6148c0d0ce63ea43888ef50bbe4382587c08f1cca4b0c1e683c70c1637146b28bc70ab20254235857102322c3c10281bf0bce41c430a84cb23124b963c085109acb2d0c5a28a7f164e15646b25283878e0f540e985fb25ca4a0a732c3cd078e4c6498d81550ce639920aacbc702aa35143b1531b879a023c30581d3213e17ec31889e701ae4b947c0531996864c5e5a28d6715b54c3e5938b4316362b6c0aa86730eed318e1e683c707aa023c30581d3213e))))) (q (q (q (ReplayFast.packedGroup 6 0x45426c7c439086e2d3a5a8c43916a1329ea8382da9933326465381891b1d32660ce8c98aa1341a48a7c43729a610e48a74f4986463d248cf55078e620c6aa82d19112ad05ce0b985a6a69f18149a755038c2214426c2c95f081a24ba27ed5031b0a13f4670550389fe13e466f550186e63dba7b4c0ef1ed25002a7fc18302b953f622d90f2a9f714ec9df86a9005612d2a7cd20918ed53de108858d02b9481e2909206820f041c28a54f5803a02baa79c5570b6615baa78c6eb0ea153be2068a20a9db10ac22454eb80a2124aa74c047029d539e27c94010db25396412882109a9538e027814ea80313e4a0054e1881a288aa6fc37f05e63e5aa6eceaf0f5e01b2a6dd13722660da2a6cc5311e1d535e39086aca9ab092c333542595a22a241408b92932f265ca1254d3886e10e45a64997848608f44cb5425922e090447e51c7845209726a8c11703b532466a88c91238d142628485ed28495346305824f161d48c60489230a99f121434854cd8ba642c2a65c485246553262429234a98f1c2474554c5886e1e42a61c6f70e7136de16783189ab334140f48db69a0307a46804d099a123562a60c6d1106e1fbaa5fccd10d02336aa5ec5ff0bf552ee38692b4a9733cb424d54b78e0a1a3a1ebc02b00520f5a962c761258a40f2a5ac29524e152ce09581650b9606e2a58c02920d64f342fa54af866233eca56c36901f602baa55c29506c952a635e8746a94f1994a52c7850ea1528e2e890aca94311b48c5549f872a1bbaa4ec9850a8e257aa48d4911619526e13a831aa93317343168664a92f10542068938a92b1ae44c55493a65e2ccc35e8b36a68b10349a2549188da2bf2a47c4a90b513a7e2f98e9ea91b09fc4cc548ba3aa2cfa3d3c3b31191005e3d380169f3b3e74036480d90262032a44c2dd0621521e20189c8a80f16bca0354858a7a1aaaa41cc110b86259aa40c5bd0b8225fa090c9e3024226e2a3fc5bd0b82260aa3ecc290d6e308aa3dc5af098d51e60ba802705b951de60e86b9184151d650186b7140d51ce25584c6a8e30ebc1658318a8df4e943a8546d8112141aa35c409167112ce25985aaa8d317242d354678ee210fc3c854658dfa1bba15cc7750571518e04f836aa78b0e5c9e25461864239c2a2fc27d228d517690085f4a8b7011c05a5459930a100c4a654578e0e0a8c347545585321c1c34754538c1a122c2be53a58a7a4e92a28c6ff0ea1513e2e98492a89b00ac011801d1f7527de36189f6a89705ac2d454498c021e1aa23c619224903de2ea8584807f00fc07b5445a29a181c2e39443809e15f2a20c7110dbd50fe08785f6a87b1c84376543b87ca50da679c90d080624020f2c1eb03ca33caa1ccc43131a16d4611543786fa0b0aa1ad32327f600b20c7c52f031d50ce072806aa863084c07987c4a85b0b3c18952d98c324b643c74d618d86462a6accd5919b935566aa8cd29ab335840f38d589aab35540f38d5a94b7296ca168a6114d21adc532542f94c228a41408a1098eb09ec13e8b3894b731d4a178a5f0d7a296aa17c6b90d86298a63ac6c10d8e1b2463a542da85a31ec35f8c76a85b1aec3628c7ea84300cca10542b860a01baa14c0331e3932760c2819703363272a13c2730671509629a91a6a84717740ee542185ee019a9e6c22f03b532460c882391aa232427c1ccd9199633346698f8319a9364e1f28d929f9712f433742a980860abc9e682a893e73f2c3508e070d0238e2484c9f3048624227e5cdf10d023852325c64b1f953f267e4801b00fd507e137838b05a93eb607f8fac9eab3d541128204a6d7044c9b54bef80822fbaa0ec0fd04b9506e29984670969506634e91b30fde20dc36642878d420a1c24d5417a0de126ca0ac00f002a0acaa09c6f90ddd5046271906aa81f04340bc540d87260b6aa05c62f0cc95026201840d1591501e08c81bca80b05ac0dd5403827a0f827dac0511f6a0ac26b2d3fb26712a0e54e8a831ac9500628f8550a7ff01441584a83953a0f1454153fd8c0e1e5c83f53b780fa4eda9fdc4b10d61429e2ab90a6a7f31b0c9fbc77f0eba1a129fac13d0bae16029f9c60d0a354fc639186eca7df13ac2fa53ed895a16aa9f5ce7b06254fa62ec9128a78b19cc9e28684a7cf01449b053e58ca21cf43c753e397520fdc59f53e1866a0ca404753df8446076a7d0c0f51f413dbe02a8f6ea7bb0aa41e38ec2a7b70c2c13482d4a3f713e48fd502f87d240ba9ecc52708c212629ebc11311014f5610b81589fe3087c7f84d2b8dd634aa7dfc6fd1f7d4f4e2a38654a7a318042fb53cf81da01aa9e6c7070d194f2e3d78f1ca793041c2b185969ee314bc1318f70a78f132c3764f5b838a3d6a431c60f10c52efe2eb90c891cf035c06a806100be0f1c5df48b98c0217d244dc8e71136239c1e288b89137103444d53c5a56a09d418e8364a0fb1bf483e53c388d6130a9e0c4850d1946de1c78273236d4efe3549336a77b0f141574dff8dee37fa6eac0ab1ba94a6e302929aa64b183499245198df614629bec5ff26f94dce302937286b31c1c1ac4f138c0215f2143c2fd050d145602b8f1286bf0d541af45138a2a1e14289505d87ca48127b8c6a31ee246c2034c18300d23abc425801300064172643c083190d4eee0218ed0a77342cc04753b7895a4ed62e884c6a7670ecc14a831aa763) (q (ReplayFast.packedGroup 6 0xa1c669830d01323c0c1e2801d266e1a5c348849b1442246440d840f0d9d125e0ad8ce3097a336c22d81b119d208ec39e8cd71d6e1424668415b82b6125a284c2fd107d125e24a89d482b703f402e852100b60114365800f002a118466f815b105a14dc28486a1092e334c1c98fb701c2332c1068229044e339466c86491d26335c81487cf0efa063441985c48a1303f402e8521093e161c2c685891996339411281a500fe4dac8c993a51d460b7c666839319ae336410c8cd301ea46e20adc0450d96118466f85af0a421254674823b0d36335c3be815b093e161c2c68589199633940d2807f0a120c342bf86b32871056e11d8cd70e7a1a6c365801301fa206440d8eaf1062410416f82f105fa3c0c03f8cd319a205fc6658ee70b1a0f8c0ad46cba0ba33a411d869b21e61cf466b881b106241043be82df05e20bf43658cd319a219ec77382692779417607e8521105a126c24c86a10b1a16246698ccb19ca0e4c112853d232520b607e805d0a42206440d8f2d1d5e3bdc413882d2052335c97a9436a05303f402e8389274a23e40708fb719ca33641118ccb21fa0f9c7f8482d9e5a209c40d8ef7103220b407e852101be14f467285890c9250dc66b877d0b8a05fc0c68eb71e06332c66882df061a334c350905d04c640a466c83e323d950de07a87430aa54bd63248ce5045203841b6838f0726335466982670d420bb415f51d799c612f466d4fa18d2e021c66f808519aa08ec674838f0a6e3cae3758738907f1a6ca5f90f30ab7156c36647ff8a661aca21ec08523ad0d467a08ccc867b0bb467342e985d21d0407a827506fe1a8c2979417067a1ffc41383a90aa610f431087930ede1dc47958350867b1a8c2978f2d0fd2126c00a91b0831f03d41bf82eb031d03c60788215067917be2908ce085670acc66a8f2f0fde20fc38f86d50db2337c2f98bf2856714e411a805d071a440c21580fd199e08446658ef120a617bc04f9426817302e434e82ed1e5e1fbc41f8ffd0db23e8466f42618e7e1a74176837100b209840068015000a099c66a838d06760d041a1842b075233343ff8f2d0f5a43cc0358cdd19064bd4672853104360aca97ac0630a7208d48818ce101fa149497a820f199d3ff67fe8ec38a4a338267ec3e308950cf639f869d05da0dc415980850106003466a8ccd19fa0afc215838d06861fbc19e883f0daa1c7a159c37100b20acc777826104ce0d0c66a84271d85404e34e855529bd3e86176873f0d3a031c106837119c208ec66e80630a66119ca1b951719b2404c8818cd51e5e1fbc415883f1f421c7c27b86d509dd545e110821919ca17cc666543788ce14cc39f8e8f09ea13dc36a85511ffa20d4414501399c208ec66e846700c61c341cb87550e7e083415a9013199a083c10b821b199e332c67285a3286e05dc0bd801b267150de07e81a704a60c6467190c9180229a2809c69d018e17cc672821f1996044c809911d19aa3cbc3f7882b22d718842a95013a13e3b92424cce10d2e0dc42aa8065072e3e5c29085250a4633746748ce500c6107466781031d4633644248ccb0466545a2aac001001a45aa20ec697045214e403186a919a6339c1b882ed0aaa038467080fd19063be420e8cde9df3021c28f8f96883b339c07e8c830d52334c17686970452404c66c9517199610741f58cdb286e3be48315517894e12b4176869700c63ec41f194371e0a1ea4035802f2671404e25680fd045214e447a86430992094c20e83ef02f5155667386a919a60bb41b88697071e1cb466a808504ce3cbc15987ef105608a429c84ad0c86191c67087430a3e155466f84f723c52ec60378c82883b118c3548cd319ce018c9d28cd705da332c20e9045108a1b543758bb11f0510763548cd300c6339c9d28cd706e213dc67080f50e862ec466c821d08392ec611483952025107603193a519ae339c3548cd305da12dc23282290a6a336420e8ccd0be6211427a95170e5a3e2407080fd1905107666c8063274a335c67386a919a60bb425b8465045254642d195171f62411439086eb19aa0f3420e8bb0aa333e2425c8c82aa2f018c2328483095a4ce47d8c11502f93e26665818b1f11340e673823b860608ea3fdc45319b108ee34d83750e8203d4290805b0476126c40d8f2d106220d441386cd0da2340c2a9907b0ff6205a11dc74106ea03d434d852100b6003c11d849f10363cb44188827102e1b442a987fb887a188476a423b801e1d041ba80f50a42016c11d8827102e154c30e876f087a1e4a11dc45b19b60054003800f0e820dd407a87fb07520d0c34d852100b61eb43f4883d00d60afc36686d11906334c33d80451f6233441a28cd51d821b54681883f103e1f144118553047618742db86529f630c2c7d847fb8d360dd43a080f50a421ffc3fd88031e5a207c41590f3093e340c7d0855308b2118430d86d509ee337c8228ce4a0bf335c1ba87410a420b7c07a8ce72a2e546440083a90686113c22a8cd9199e089c82f551990361ec4879800700d5417e0c78cd3072209a434d88310d9a1b4433d841520be112466d83c727fd545e032831aaa2b1154667551385e2339aa88c73d19c1543e29280ef06021d04812806e813f027c105550d80ea13226c2cd850816105457e52fd8f221d9497e550b8b82170c60755078e060ecca5551518ba2) (ReplayFast.packedGroup 6 0x3f441e8ce91e92335c0d28eb71e06334402282e7297e5444a0c41a599ce1a741bf81b1034a338c66582f10efa0fa416187ef106e1a74a8886d09e93339c34e837f05da1cfc2078ce31e920694665877d07d253041614f499e923374673873f05da444c25c8fad99a252fca0c483d99a620f466b8f4919ba14ec07e805d243e03841ca85089e93339c176840f23ae338a207cce70362444c67084bb19a2103c66e483d99ce20f467084bb050e337241eccd3107a0f8c671805d19ce4e94672838901fa3b1c1a18ce1050e337429d8ca111f21efc7db8cd519b2088c6658267199a162c7a4483d99c6017467393a519ca0e247e48ccb0b163b1c1a18ce1050e337429d8ca111f21efc66a8cd90446099c1f58f49199912ce673883d01fa3eb478181b119c612cc8f9ccdd23af056c6704fad85be0c2c6688ce709663374539cce1081f103c0ad91d6907b339c0228cdb0086334425982fd19ba103c67044b380ba03f4113839101c2338429d8ce90e7a14e4672851d0966335c18180f52a021df43248553104e20f436990410d2e1b2c25c94be8967017407e8227072203842998cdf0a72339429d830d23ea3eb48f98ec70ea206c40d287830f2e536c6718ccb0a2e096c78d84b30dda1df42c5909f14e5487e1138508994314ec07e805d230e0e3c66c80e11f6e0df41148223199633941f590fd19421f3477b921f19a2545ca8cc44f19ad545e18783551d8d328665095018976338a7efc6a10d3a33747ef8ce8a9bf03d467051c588a6333a006c21d00ae0fac00688170ffa1fa400882c4801b002c00691c48f970b143e5919ea3f31d048fc43258a560c927d8c2110426200e66583f319b10b9604286a919ba016c67380e301a6033c06882e5190603f43df8ce1199e335c290874306de0d1417c8eef075208544018ce51056044c9038ce285cb339c071803305fe01ac3d487b105ca200466b836f068a0ea468ec74319c10b9667082e50a42149466e86a919d10b960808ccf19c2038c06787c7102600cc34b808505ca337468588470b0e004c68e80c506f20dec66c8ce91f62332c0c1859302ae33941f187589f630fcc7d84d1d80aa3c3c4208ccb041e084c6668cd907e643c2172c101199e3384019855b0d2e09d43d487b10f663c14418882b05ca334c3548ce919ce0bfc39e86cd1a3a52fca1cc4b719c50b96132837705ca0afa7c5c0ff190600cc0808ccf19c2038c0688211030650e46698f8b0a3e14841388cdf19ba0b5c16e941b05be0f8c2c380671df653fa7c5c0e301fe320c0808ccf2872334c04280d11f163374a6f82d705ba0b7c787837928530fb466c4f8b8202333c07f8c8303060844042805519c2038c06980cf00d2164ca14858719ca1ea43d987ad108220ac814837b19b233a47ff873b1f16190aa6fc0e301fe320c0808ccf0056060c108805501a612d42c394290f521eb43e3902902ba51e666c83e31df950e610883771a354f5e0bf818302ea332a7ebc36f068a3f5c7ac535f8d36339a507c5870b26283a82bc21f043608546658ccd199e415c10c8c82a5eb204c3e392f507c60fcc665818902b94bd67408e7b19ba47b634b849e922f339c3a183970472040c03c807b0976338c327819b0606245a8c9c5a319c93dd62918f74a1e7346c66949179236245c3cb875b0f0a42c2848c6d50681417e41388231e324d7a3dfc05d0f7d41762288cd8a06341849eb5029810a0de440b4f1580be05ac8148f15037a338405e80c70a42147c291852519ba337c6728ce928364e9420e8cd69e2b40a464180bd019205ac0bf83e319c2148428f852519ba337c67484b72836336c34b86a91e2a334c3d482ef1e0a0b0a814cce100be148428f8cdd19be119c03993389f43114466741a980ba03f425e822919b612ec66e8ce108b614846738287092e335c29e80e106da0e3c1c98cd519a6099c35082ed2061044e1068211041e332c66681a90b3e044c0bb4f6399c606a47b14e93846605da170c2e104c60dc429080f50a7a14dc6728cdf010e3a4c66782150a5246e2749c0870a42016c749881b1e5a3bdc40b82bd043e086c1f18ccb20ae3332749c461093614a63508ce68433016c66b80f505ee00cc03587a910263c1410c8cd306e2098c0c782bd19d20f8c29e853719ca337c29493d9043e086c2c38ccb21e2333210cccd701ea0bdc019806b0f6220043d488130a3a3a4c34b8fa119d214f429b8ce519be021c9ec85870b2616246658ce3034e51e49b583f3199a336410c95009f43335c17b80f506ea417c3a0913707520d1466a4e939e4e337c29b8d0319d1283e0be8cca93ab09bc134836301fe0e148fa8368907f1494674482d84de335413a80ff19ae0d8c1a284b919ce1a44a5f82f9141d205607e80ff101f333c38ec45519ad1b3e751871c8d9709a418582d68a13113c66c440f88b6148424b82870d02335c07a8743081e1a8466983930a121264365853719be500484891fa8d9703f402e8fb701c2332c114871c8a131a0401e845b102a203c8fd8cdf103a1ecc40d88310ab6320c24b82870a6e335c3a185090d99156e077806a8a131a6c67486a119a60e4c030881d0f663cb4290805b01ea418c7d08c8301fa03841068227102e0dcc66c440f8ab6126a143c49702b6338c25e8cdb08b606c407e85211d6e3344a5f803d05fa))) (q (ReplayFast.packedGroup 6 0x61c0ae87cf1e32207441588330932127c64492070b8a003c40b8371295105760c3802319a653dc0d8815c9ef7089c1188ccf0306332a076c02319a60bcc0768ce500de1ea43d687c71a223364118822d199633342c590fd27a906a60cc802319a601641068f0d01063334115822d0351212e179837f202503b60118cd3041a08cc11a8229199603b466c41a99f1233620aec3eb19b103b69118cce8047008c0768ccf02b608947e48c8281db057407681a88e3b1e143ad40ed832e008e0ae80ed0f8e1c7466b830d004633647d0822505ce419a085cccf02b6320a011c0ed0f8e212c0ae820d046208b40d88ccb21fa3374085815919d2008c3db471d88aa113c667822719b106c61068231045a08d466590fd23b63392076c15d0f5203b438e8c8281db339c0ae81b101da335c184902d19a103b6076942a909705744258c83230e0c2466b8ce701da3dec3d4942a9ef7212c0ae918719060c2466b83e31ef5461e4258c8307c606c4668803300da1ea43e38a7319b20f8c3e38fa120cf08941118ccb1e0e33327bdc7c70a1229ce1138231045a333c7bd8cca901f056c407484b82ba1c760ad884b199d05768c3815d14e6056c66782710e39110675787af00dd0b6e0c48c8284c30614667415d9996320c0ae82db199505760c48ccf044e33641148ce504e2057413042db990606c4075818305b633a40ae826919a200cc03387a90f8e4174106822d004643f40ac42db9906060c07581b1041a3b0c16d90670002000c019851519a20dd41bd905d19ae110466a5067830606c416d80eb041a419c033800b2269419e83380550362083407582db1fa23c346668381045a3362539c0db234906c606d91b914e64f6c0d84a73a37247cc5398ccaa3e74d648f991b8a6b30b7c06d82d504d206c28f9d1f305a2054c6738045243f0c0c66b51f381b61b2c0d8c1b119a146e68dc8ce6877b0ef466b51b9860e320a0aec0db05ae4efc66e82d507c61a5c10691b919ca14b48c38ccb0b2605728c3c231044a461a8ebcce5237308d48dc471d808a1c728dcc229230f4174667415d82ba1f3c40e86ce8333338c0c58199044a333a833c197199e08947e4c18919951b3e2c9849e82170b7c0858227199e1b3c0c181a99096320a085ccd90352042a3ddc7a90f8e2382085cc830312320c66c838120ba333c1118229199a339429887bb00663344184810b01da335a3ddc22321fa0b7ca6e88e08d9f08b466680831096320c36787bb1f92419a425c30d0e391eee11a8ce50a6208b4666808321fa083406d8c8301d61b3c9ac87bb19b91b3e4258ce685b71c341f180cf01b60b54a0f82db04d23354668808506f645ac7e486cf190545ae1f38cd89ef73dec666506784d23342819c45319ad042e0858083041a0f9c28a484b81ba033c06d80d5190602ec1bd838106ea335466c8cd704de461c118822d046a333c6658ccd21fa33940c1844119a200cc17f80671fa21ea43d883e30f8e20c416e884b23ba1a5c2c58cdd19c612dca5f95110d991106773844122291eee0418c870f76162c01a8ce3096e336a05cc06301c2440c1c8838719aa334c66b808504ce3f7c07680b923713ff61bf82f30a3a14e42998ce519c2337c077916b1df13e7634d8f9d093d3f261138235199e536467246cf85920e4400e815b1e061b3c66e84bb095640ca367c4950d55008e1378cd504d233440118fc90d520b943678cdc9f9309bc66a826919a2161c01580231ece33742c9858d19ca338c29e8ea31f1623d40814fad8d523d9e29d84b49e930dec674836f19ae0b947c54d0385e61a848334ca18a6a3392022cccb02b6333c7d880ff061a0e141f182d70d2e0114781817f036e21a425d8cdb19c2337422d8521093620647578f0702ba33342c98ce5045e52143df404599ce010c0228691008a010ca5f8cd11996056c667830d030a0bf4039891894e7056c41ecccf103f0fcc82e47cb85f6334234cc1011f6d163e29080330ab61ecc41587a9102603bc2c78ce90e7a1a6c2a98d0b1e4e337c29a861b19c9163e019855b0f52204c29b853d19be339479393d90b1e1a7c34c87628da3332c259c3f30a11125e39e8ce6881f0c346818cd6850f056ca8a41b185fa339a0adcce70022056c66e81b1050e0c2c5398cd085cf0f9c665428799ce06c42078ce302b647ca0d8c15b19ba339c1818cd7050e33820adc0110966336407e815b19ca08a429c8f8f2a31056e0d8815a84c31e3467441b1802206c413893be836300442598cd903530c34a8c415b99d20044259878d19b100460ad8ce30022069625d8cdc8023056c67181a919ca12f466d81b1034a0b7c6698ce701fa1a8422d852d0936206c7968ef7104e3cbc66a838f0022332c7db853719c2337c1438cd701ea1d0ca00401199a6069416f8ce70d42056c67184bd19b6116c0d48ce50a5a126c40d8ef710323abc1f482c100223fc20adcce10362069416f8cd319ce03f402e815b19ba14ec6508cd506ee099c13080e11f6e08a411382231996339466c8ccd1f06162c1f587cb0daa3d9a130c1b1072a0e24a8c8cd8836306c425e8ce319ce12e48f941b199ce334c674869d06fe069416f81b105ce338c7d6830f19ae1df436888391e0a207ca1d82bf29be336413086d51ff90b9e67384bb19c2125c66e41b1aa22339a0d2ccd319ce) (q (ReplayFast.packedGroup 6 0x20ce34e8ce6858b400416247a18f1a33a2207c52f05be103c641935f0f411e363c68ce4889b03b467042e589ae106c84840bb8176045466540bb86da008400682e514e633a4013883307a20b7439580e105aa113466e80c5020a02ec03d8c83031200348ee815919ca161c2c6864319c619744234261801a3fc40ab815f19ca161c2c6864319c6197413040bb86da00341728a7319d2009c41983d105ba1cac16a82df0d2e113466e80c9017600a400d87cf1d5e20743d7849b0d9e127c003846108b633942c3858d00d6337c66d86450c86338c64186e50be65044a2793db0d1d32261438c8294e70e0466c836d001a0f44225444d906621ec6748381089a336243dc027109b0f443db444d86da0084006844d19be14cc07083d11df911361e884cb05ca20cc1b680290036008401387b70dda1bd437e8fbb06710b9641982e519d20dec66a884b1ea10de6426815e85cb20cc1b68105004e0b9429d853d0a6e33746728cdf06f20b741f1844d1996164c7f8884d9d624f62226c02710660db41bc82dd07e633648db8a7286f300a400d80211f760b9434b853719be14f4672853b19ba20cc1b68105004e00341a08cd506f23364226887b07c61cce4268cca85cb20cc1b6802900360084013800d01c2212c1a08cd506de335c39982e519a24ce477347338e660edc16b48339066212e014802100363eea419ccd3001a0df466c83771e1233520d4c52519be13f40d486d908ba5392412c69d06fe0bcc15f87ef10563ff2009c39300660b7c076800d19ce20cc0358f8f0f5204041db88130f8e333c0cb884b1996211c00988250e6d212e667884b20b929ce1bc8cd490970fcc77e4847999e0844470947902ad011610e87ad00ae03b48148cd50f52204c0a9800d0016004c420837d06e6334c66b80451906209489b913305be334467388331f1e11440808cce906714ec2c78cdc904b1a5c354884719b90116137830d008a507a411c21d00ae03b40c185c510221ea43d688130f8e53fc0ab85870016004c2a78ce929f63374290884720521a5c89b8cd4902303b478e45c5843a015c0768001000e000c019815719a21f3c78c9133103a1a5c4238cdd0d5233a42a7c5250702205a220c2eb279d0aee66e935f19ba116c290849b1e5a209c24b88c68363336c66e845b0a42016c076800d0a6a0aec67481b1199e130c02e80ff0f7e3e3c7cc838719a6335466c86a3042652e481441b199ba1484076800d02b604046418f8f19a61a8c1bf81b0857714d400683890f7e130a15bc81d19b603b40d28cdd0a42481c22d90090e761d0424d858919d21a5c6728fff0ff5069632781a519ca148c106d43719cd06963278ce7286e14940d28ce8835303b466f84fd0a3e153a0d2c06308a6336448b8ea2833314ec006818787121efa073c0ed19a6337413191b10fde20ac0ad8ccf092e481a011c085068a3bba008c5250021003e006836d06ea003a008c21100ae03b4327873d20be154a007c7bf19ad0036670800d0a46475a006cce101da008c669820d01ce00446678199190600340c38cd9046208b411a8ccb21fa33943268185001e338c2c58f1702b20dfc3e788331dc61712007c1991906003c0d2418780223e82060c18719c5003667080ed001e33740118cd301060304666822b045a08bc6658cd919ca00342c59500833300446678ce101da008c6698199010600040058ccd045608b46658cd903064884824419999c203b4073802319a6083467382f31f2e0df466c8231045a3dec6658ccd02bb01bc3d487c71ff1004667080ed0046334c1068011044a089c6418ccb1c123362076c0ef01e6042a073c697001e3374670802319a6037406d80ed1906056c66784b90976339c66d8ce30d3a193c674815d001e3374670802319a6016410681992836161c07380cb108220bc411854f09ee3a3c2ee86390c563392073c00f19ba119c0118cd306fa0ddc66c8cd5045a08d4073419999c2008c6698059041a036c66f84fd08ba153c413882510462044410884123f613541bb837119a21b5466a8cd704d60d5419d40ed81da008c669837d05760adc66c8f7b088229ca076c6970046334c4258ce30332339c17980ed000206a2425c00f19ba008c669820d01ba036c25b8ce719b60bcc425803519d23dbc0aec085010e33547958cde801f33840118cd30a42003c6658231044a3364667837d01e6057464185290f3a321e1798ce683630bbc3ce415d99c214840078ccb04563334041820d0046334c02c8225199e03cc1188cd906fa205c796823319ca037406d8f750e76321c6718589093e322434b873719d1003e67085210046334c02c820d001e338c0ae8ccf01e606c42c98ce5046a08bc66c8ccd21fa0df41f58083102e145479681831906321e25e8ce71fce336a0d8cce102ba333c0798521036233641168ccd202606146435013a02633840ae8ccf0362336411a8ce50c9a148407980691906003c671802319a603741bf837719d2335425e849f19b63cb4413854f0aa613f439d8d2aa027008c2948cd2836333840ae8ccf0a4203cc0118cd306fa14a4006415d99c214840118cd30022088c1148227190633346728cd901de164c427400f99c214840118cd30b1a003c66780110446089c6418ccd19b203bc427400f8b1a3384290802319a6016410680f30c9e) (ReplayFast.packedGroup 6 0x44192922b1cf60b7c0098cd500ce33a47c587b3092e332c41588c71a3e3392192cce70202333c192881f19950c96071913319a20bfc03787a90f8e040466783e31f163c1c66a8ccd08a244dc1378cd9076243ba191ccd700ca0344653844f28510b9e13883f105b90b96008800d0b0e163466583f302f90b16175837129be004400687ad0fd201bc220817f03160ade1f1817484c30baca6f884919cd0726665821d1f11071e0ce806e834b004400685870b1205dc0d38ce282bf0044006878d02ed05661838ce6821705fc0e4818a8197062403740bd8a7a23d205dc5351d3d0046008832280af1bac7bf4021a0de50542504011802233742f780bb19b2015c66b815900420034014801b017a0f8c0af40bd80ae335ca6f810a8177015c66b80bd19a6045466583eb0349015e0658ce9017a334c08a8ccb042e02ec0068389089a015c3df8d1b1905015e0658ce9022a332c10b80830022337402b80bb0a3a14dc29e87c519be339440e84610b2612620d2c15929be032c67480bd19a6045466582170106004466e80570176009c00682610f7a213c0d281c70fa220842c385930b1a335420d8ce519c60b941a086d50dd6337c23084d70bba18f432e91c482b3537c0658ce9017a334c08a8ccb002233741ca838f19b233541f585ef0349032e2268115199602f466983e90022337429781151996085c05d808300ae1f1440e87c31dee02f466986a3058902f62268261022a332c05e838b07220e1466a8cd919ae0f9c0d240bd817a33a404181151996085c05d81590022337401382d7081e338205ec083022a332c10b80bb00ae056413080cb1d5e004466e8105004e0e4c16e83e3017909860088e0882b3009c0ac839104c20f4416a410b822a332c10b80830176041428a8f1f030a042a130cce1059e05642268697022a332c10b80830022337402b80bb0a42103c3e28ce9103a1b3c3ac8ce48393197412e41c78022337408a8ccb0106085c08280bb0ffa1634671859319ca14540bf80570f7a1f4422981c7199e078c7e141a58022337408a8ccb0106085c08280bb0ffa1634671859319ca14540bf80570f7a1f4480a81e308a63f0c667415999b2004466e85ef022a0044355844d1996085c0418cdd00ae02ec08280cb1d5e0b9c05ecff119ca14f41304011817a00441738cd8802300440d28cd302b20b3405e83e30052006c010800d02bf3eec2214159817a0454665815f017a0f8c0138f4d283e0b5466b8cd50722537c0ac8cd8834b045466583e90179056621981c88023338408a8ccb09a20042060c03501da3da42a88cdf09ee2112008c029056e12d438f8ce50b3a04540088c83031603b42c38ccb020a05641928eaf0f5e10740378c8719a5004601482b7096a1c7c672859d19c6161c08a8ccb017604140ad80c1199e339c108801102b233a43e781991056069466b471f81da00a415b84b5022a332c30a821f0a460c9464184bb0b4d0c9601482b7096a161c08a8ccb0176041438f8159064a3c5a38fc1151f910b6e2158cd4856f02f41f181151996009c06f82dd02bf0fa466940bd822a332c02b80bb020a02f428e85390a6614ec6728cdf19c233a410f808701da1f143fe882b0b16338c25b8cdb19ce1cf4a0040bd822a0b6c75787af056e320c05e8cd302be335c312818b096e3cac66d4625a9be50ac673441d804e14944268ce882bf10740af40bd856e320c16d8eaf0f5e1f3477b80bb0882189466b80bd02bd0ade16d87cf1056056c25c84bb199e338467182b719ae057c0cc883e8c4b02ec643852b8a5601aa220c2eb088214ae00282bc85b7045466582db09a3085c19140b9817233a216dc115199604140ab80c105b50cf617985551e0103060ad84bb0182333a0afc1151996015c05d810500520cf41c283870706334c66c8cd5043a02140af844d102d0cf608a8ccb01760414010800d01c21efc07181011906333c0c1821102ae1454192ceaf00024f2a0e4c085022a332c05d8105001a08740e48cd7067a334c1c283251f1e1efc0808c83199e060c1738515083b3b0c43d8ce885cf0454173433d864a045466583eb04ce072466b821d010a015c05d810500520084006815f0fea205c193871b19d20e240cc80e1190604046678ce703063bbc3f643258a7214ec3d041c983920c8e08b8ccc82bf3c643f4815f1fd61fe20e4c11519960874218831d020a06fc19181c90bba1c7c2958cd3064a337c5f986d5067a3e0a192c105022a332c10e8323039202ec04285dd0e3e14ac66983eb0c4a3394133805700520c9425a85870ffa467c268902a864b1a5c1928ce9083a471238fc5390a6633942f08cde8a57021405d81151996087402b831d0a56032c757912d106a00a401387d319d21f5434b910119ce337c39f86d90e3d1f5608a8ccb043a02ec0828029096a161c1f387fc8fa70e4c35487d68a57009c4268ce90a56440466f4323822a332c10e808500ae02ec3e987d51e32032c1918cd31e120e4c6574f2ba0c6339a784c51d022a332c01480270fae1aa4657cec319d11f5e16e84b507c6161c8cf43238fae1fdc3e987e904ce0fac1918399057914261c88508817302e467342e58a3a0414013853b0a7a14dc66e8ce519be1784657846105c93bbe00682ed05e6335c3df8c829c1317bc66e4a738a4633823c6c5a30f19)))) (q (q (ReplayFast.packedGroup 6 0x33820acc00f1906163c67040ed80b233a40078c83001a0dfc0738f9901c2335422683871e5e336478287a901da3374297879c81db003c641806f00d605fc01a815f19b612dc0c540e786fe003c641851d089a1e7466e85390a6633846728cdf0e7a3be4412821b0442099c6668cd919aa10ac88a826319a10166006838900b2038202dc00f19060bcc17f8cd32266334202ccce1001e320c29b8cdf0a763374793881d0f66206c77b8f2d010e14f4672851d01da0e2402c8cd300b60564035405b801e320c001803319a23b9c1f183f10e6501660078c83001a34446818cfd19b1003e006805d001e33a402d8815050e335c1c480590e4e038202dc0e719ba339c0ad8ccf00b6334c350819901a2034c07180ff1dde335c67082e906e2148415b91d1282d06660738cdd19ce016c66986a1001e33a40ad8ccf00ba00340cc81a519ae0e240c38ce101c2337c290853d08c2339424d8e95118d069666980e719ce017400682ed035203840d28ce08353003c674815b083a333a0cccce70e76016468e8cd680b3003c674805907120f0202dc00f19d20164673815b199e01740068393281a44dc99b86cb1f623354668819901c233844ea805b0e761d0c1de405b82b6333c0078ce919c214f467280ed010a039c66e805b00b23dd41b7936519ad066604280e719ba016c67380e301fe335c670836f068a0be4290901081cf003c674819919ae039c670815b122e333a089d1931995039e0078ce90a76017400680e102b6333c0078ce9072a33640cc9032801f0164673805d0022003c34b869d0d36334c66e913719aa338407685250e7a039c668804304d200b422c846308ce336ca738cde81cf339c007869b19ba1a74669869700b2039c068882d05ad039e6738059001e1a5c34d8cdd19c21cf429280ed0d3a334c89b8cd506f6056c667800d097212ec66d8ce30c9e154c0d488290a6620047c78cd705f20d141d4400f99c2003c67180e719ba339c11d8cd70e7a03b40ad8ccf097a336c10c82bb1e5a339441381b10225003e15988a301ce3374673873d01da14bc02d815b199e481c413882b1e5a126c24f84610b0e16242c68cdf19ca332c1708535001e1f12159c0e719ba339c11d8cd701fe1cf4076852f0e1a056c667800d0d663e3c1598cdb097a338c90388271e5a126c24f84610b12328466f42b381ce337438686b319ce003411d8cd701fe3e3c39e80ed02b6333c10c82bb1e5a339441385350227500466f40e781ce12ac0738ce719c21cf40ad8ccf0a723394326811318d612ec33341138e1a039c6738ce10e7a0acc0ad8ccf0a7233943268113082631b2159c15b199e14e46728ce10c9a01642558a6314aa044e89380f18f2e5292073cce701ce487c073800d01fe3e3ca898cd281cf00340738cd3050e335c07f8f8e81cf056c667811319ca03c466c9033022633940ad8ccf042a14c4007805d001a03fc7cc80e719a903c62988ce702b6333c00680f119ae0e1c3df411399ce003c0ad8ccf0226031c109820f19b23334a8882b28227203c007805d001a03fc7cc87bf19aa0e1c66c8f2f0fce3ccc1338437064e1c6c073c44d08790166226828719ae0c3c668830d19a6098c07f82df19ce056c667805d002200341b687bf0a3a0164062837f06fa0ddc6708ce919b233540cc81870a7a3f7c66e8cdf19ca1184326849b1032206c4178ef705820f8c507862b0bc20d4202ccce7001a0a1c66b836d0f7e14741868cd305be056c667805919d2066429e8cdd19ca1a8410a941680b3339c006828719ae0db43df851d061a334c02c830f19a20b7c0ad8ccf0d3a46cc3f48443102e085467281130a7233840738ce28887339c669869d0e1a021c45187ff19bd0db61438cd7061a334c16f8ce702b6333c1b68389070e0e0c6748cd919aa1a741098ec3087910761ca87fa85d30dc429086a1286e209c79687e92005061e29b818685c3333c0068215041e33946668535206217cc31e42b782b6333c008864d0c9e3d8c67242198a423f920d2ccdd19a60694668821919d2063c64441a586e203b428e82e919d214dc29e8cdf19ca06942949416834b00440068215043e333c665815b034a320c9ec881b103a3bdc3d9806f0a5605fc15b421986e20e5c29b8cdf0a7a339404380ed0a3a037c00682e1190600cc10c8f6f042a333a011c39719d214dc66f853d19ca1184043805b01da147415a826904de334466a836f083a008c3e188170e861fdc79690f50932126c36d85910d4d107606f800d081e415a1c5ccd70e86537c29d853319d2337c1c5826904de334466a82f9220d0e2e2998cdf0a72339429d8ce929be004416e82d705be103c1c58c88881f087c11088028717015404383750a3a47e47b7910f005e118c75643258646339429180ed2266334401980650a7614cc6748cdf19ce0bfc39e806b1ed21ecc66d882b0aa61924a1c43238a720194192853900c201540068cd7081e12d42d18ccb031618943d6838b064603821c5c0ed07220e2c1c98cd919aa33a410e80850a9d103e076802b08b2118c2338cdb19be147c20782df226e4cdc66a8ce90e82539a207c46319b600d42338cdf1ed20fce3a18ce6864b14e425b859d19b6506c01a8cdf19ce019466b83050e863da2032c00d1f1e004e0808ccf032e44cc66880330202333c670806501c6) (q (ReplayFast.packedGroup 6 0x19200accd9001e320c0038ccb0312003c641800b000e332c10e800501c60f9c02c401399b2005466980210046336c008808519aa09bc0438cdf000a03349f38cd101063334005800107c6001c665821d01c6003c641801319ae040c02c818b00de1ea43e383a70b0e12dc66e8ff119ca197405d406f801e320c17b806b800a038c035405982ae3beca104013800e332c002800f190604040098ccf059e060c0d982fb10a5008e010800b00020f8c0038ccb043a0014071800f1906008c66b8101199e060c89a8f1c80470084005800719960874002802322124712011c3e3000e332c0078c8300461f1c0c481568047003c64187a9060206a2010cce1000e332c10e800f19060f8c0108f1f19ad0086002800f1906001c66583e30202004c66782cf1045005600382b507e9001e010801505be0f34003401580b2334c0078c8305de0084003802302d60f1c488400780b2334c00a8f0500420f8c7798cd5000a001c88a8cd1240a3b9466c405980420014003810110790086010805919a50086006801102ea001400381010046003c01080151026338401185870a4214a424f4059801a00440ba8005000e03440078c831dce334401991a5000a003c641800700261a5c67081010046161c16f8d0b004306f42d08cdc802b00140038101199e038c0078c83002200343d4801519a609c40108f4d27ae042a010c005000e04046678015103e334a00ac7a9001e320c1778005000e040466780e3001e320c0cb806e800f008c0038cdd0b4633942d08ce3001e320c66b805919a60b144138ce10a461924106400799ae01646698371001e320c17580230b0e001c3d488131e0a14a415f80150939001e0078c8319ae016466982eb000a038c008800d000e3de40ba4007801e320c66b805919a60bac0118587000a038c1f1800719ca167c089400786e2003c64182eb000a14b40108215199e44242ad8441000e40d43f74021800a038c010405999ae00340088059096605d202cccd70046001407180d1019a003c641801102d602e466e85a10b46338c13891a519ca0b743db82df096233a40168ce70a6200bc39f805b00b102e6011816b02fe335c00280e301a2003c64180b90f525084668826905aa042e16f806e8173204c011816b0b0e02e4672800f000a03440738697194d039e2968813093d02e60118587000a034400780111a3e09c488482dd0a4247b2011c011001a008c0cc8ccf20ba004400683ef02f9008e008800d02ee0014007802300b344240de4023802200340bb8005001e008c02c8cd68047003c6418ce3002200340be81771e2a05fc00280e301a60e5c0818253060201bc3d9882b0046083202cc1010379008e324864319c900160078c830022003402c815919ba33840d880050a7214ec6728ce9042a087c6678ccb004602e40cc8ce30c92543a05cc1b102b23374002853919ca087c0e48cca804706c40ac8cdd000a14e4672821f1996003c6418011001a05fc0ce81770b42338a002c1b1001e320c00680051996087c1088ce5199e042c0ac8cdd001e320c0118cd303620014665821d19b20034031910319aa071c3d48f05205d001605c8ce1034a056466e806300b2008c6698371001e320c1758011001a05f40bb83e302fe071c3d48f051de60af41618cd5000a1a5ca0d8fed01c2337c66d838f01ce33a20e3c00f190601640118cd305d6537c0374113838e338a05cc11319b206c40d2815919ba018c0078c8300b2008c66982eb001a0724665821f19ca3a8c05c41c999c206940ac8cdd0046334c02c800f190616842d18ce319ca192416288270419044e0d8815919ba087411081128363072466a81a502b2337403180590046334c1b8800f19060baca6f8055001a06c440b808719be14cc070838f19d2086c34b85548437008c6698833114507260d280590046334c1b8800f1906537c02a8085102e06c60078c8300b2008c66982eb19c21eb40d48cdb02b2337425b82c4835300d42ad41a78422333a0d2cce114e6339402c802319a60dc4a6f800f19060bac0d381a5039233640ac8cdd00c614947518ce8834b06940ac8cdd0b3a33840078c83018e056466e80590046334c28f8cdf04c2506a0d3c15919ba004400681a9034e05da0d4c15919ba00440068f1502fa069e2d181a594e633920ccc1a702ed0086294802082b3338402c802319a60dc40078c8305d6537c29085290f39008e011850900b1008e670806100b20e5c0078c83001a339c18280e103320e2c66e823b19d2008c29e853705ba339466f83e3081e1b442c9837927b2000c0ac419999ce06642558cdc83331a5c28e800f190601643a194df001a08ec674853d0a6e339466f8f271e5a207441387b3286e231ca158647199e05fc12e405999ae0164673415f8706225a076d41f1dce0da2073c4fd1ed211742ad870f0f52202c26a4065a7ae333a02dc649204a156a02cc00f1906016434b805b00ca0164006869d0d4233a466e83890f91016602c805f00c2332c66980e7117a470c02c40e7a37a01660078c83060e0164674800f19060034076819919a61acc1bf80e71f32038466a844d070e3cbc66c8f050f5201bc0bf815f199608741f58ec3067906660768059001a3e3c0adc4ab0d55056640e87b30ab503b60078c8301da01966698065226633440ac8cdd064a) (ReplayFast.packedGroup 6 0x4349984325847a3b5a191c61521190c1637d8e8a860304d40de42ff8812284217dc6f90d250be60b58ee103164ce217bc2f5228d0bce2b4876285db1d748aa86ee80d3148403442eb8e9e1d343c342e987a20f3c8b991cc85cb018c9a642e183b6077c11785f485b7330c27d8cc0858b33b46d542c381a24b5a160c0f901650afe28d860309ea144a15ec30d05ad0aee74784c0856f081c0238204856b0134024820885670c84851428788da15ca137c607027a15fa133c4a5090e4ce2131d45d0bf502ee15180ba84c303e412ec047015d02f61518785017a1a4a11dc79721a10886167928302d60f342d385a91dca14e411a84b101c24ce41c3807103160c4210fc5d11f5d08769c99266843718c49a742178df642f210ac02b06720cfc1c791f6841b1bf419883688393151c3a241c78ba24c020d8c70124fd06a63cb90d6834f1c9480341a588da1a0a0ccc6fb0e4227843c1851a831f1d7c2b8418b809a010c0dc418384a619b20aecac51572151c54e410ba3d2042c2e085c317f50566030839318b9044ea409482801f003c6998d19068a34a2085d1e9187647a42df8c02819b30b430d8c4a819730bc62740c7818e26144b585b112ed032611781e0818f031c9798962818f16f44b040c5993a3262060c28122720c8444e81e907b902fe2e5857e817b11f4248931881771c1c34940b98df20cdc92b40878d8e2932037c5b3252901ae37e946506ca019e386916c80cb0814878807d0365016611a8642808b1bf419886f2806b138c810402f8df61c2404740238f064b92010c70925e10056628878e8027148c1108840802310e49c7400f801e388c1a48e00801f0d2c1a38df6801b1e0c105400b8e5e1cdc29b86f2800f1374002c6fb0dd9000e2858f108003001c665802122d600841f1801319a6002c0038ccb001e320c0018ccf0306000400280e3002200340118ee719a200cc7a4806719aa1ea413787c7002a43f44234023801e000c08180048043004c66980071996003c6418003199e060c000800501c60044006802119ae0dbc1b98cd519b2339c137942b002a1ea47ec8ccc8043004c6698001000e332c002802119b2008c66a8f4919a20fb47734023804233640098cd30016001c665800f1906000c6678183000a038c008800d04de00546668fd1005e00cc668830906aa4f72010c00519c2004c669800b000e332c0078c830006333c0c180010192031407183810b8a33a403387a9008a473a00ac42b223a43bc0f08605013d004e000800501a200341be837719b2335400994ed1999004e0038ccb000a002c0078c830006333c0c180e302b9002e00791b880070004002810119ae0dc41b98cd319b2000c00080050202335c1b98cd906de33541ba8ce906e2334c06480c5000e332c0078c830016337400987a925ea161c172859319c602f46724013800a003c64180071996038c065400b80020dcc66c836f19aa0dd4674837119a60fb474040018002031c0038ccb000a038c0078c8319c243cc2f78cdd001e320c291852519ca33a435483228003004c00a8cd30002000e1f682df001e320c77487ca8003001c665800f190606240038ccb0006069c009801519a60fb400291090472000c03787b310561ec441887a90fe2001c6658217199a087c009801519a600040108cd701a200347a08cd500163344398869719ce1d0ca1b90410ca5002e1328fd68007004c00a8cd30002008466b800719960014071800f19060154786802f000600d4019851519b633441f180648003001c665800501c603440078c83001a021404180bf0002002c66a8ccd00ce10ac3d487c71f0a055a00ac0071996544c00a8cd104c6008c3d48f0507d20af2011c01519a2003c64180332a2601aa00ac00f1906001c66581890046335ca898013000e332c00280d1001e320c0068059002a085c10f8211199a3394667910900de1ea43d98f051056021c66e818f19d21d641f184491de60b6a043c005000e332c1088ccf2212087c6728217199a544c066800f190600440438cdb07e60302043c05108c63b42037c00501c6003c5d84015aa2600540024059800e332c00280e3001e320c0428083017e335466691e10fd9008e0038ccb000a038c0078c830202333c1088d1a8043001c66580050202333c108801581c6003c64180551dd9004e0038ccb000a038c0078c8319b2087400a8cd70202333c0c1801319a6321c8e94013800e332c0078c83000a005466b8101199e060c0098cd901c63b9c668803300423c3c033800b0f7500860078c831dce33440198005000e332c0808ccf0306338410e80e300aa0b7ca0f8cd520521eb440840158026003c641801505ee0bac0118cd104d2334a00ac00501c6003c6418055000e332c66c821d002a205c3f488410f52008466983eb0881008600980071996336410e800f1906015400280e3002a21043d4802119b60164017803319a20196134800501a203340078c8300220b7434b802d26c2118c66f8cdd1e52339a02cc0071996336410e800f1906015400280e3002a3c82010c00f190600d40104015802633640038ccb000a03340078c830022021404380010016335466f801519a209ac9f38cdb004600843d487c703122382011c00501a2003c64182df05d60b546694021800a038c0078c83002200340d480672212))) (q (ReplayFast.packedGroup 6 0xe3488c49d58c1e161236ec70f0dba1d124b1c11109a920362e794d488e318247e2445b9ea20d9210cc091000100ee27f803b08b608644068470918f129c25f458d87320e94562410b8e06233a063c10b018d162e2c685930b1639122c6ce470b1a395a45ec8bd08060ffc52748bd9462104c5c2430b882628ba154c30b0552258c91342a9918e09a418588bd0552010c02e86ab094e4c62463c8c7117a1aa425f48c784d20c2c45e82a909760f1446349d187260b5222ac45108aa36624dacf5106cd266e127860b040926564ca8ba3082628da4cac40307fe29824b0c96107fe104c4e54961932a100c4cc42c599da0b144b08cee92c722f413483c50551258627f8dae927b1c2474d49178b6616f4526490b844e096a463c8c705a923d653483a11421231e1c986aa917b22f41c988f527b522f6185804304d20174463830b117a489a47bc4650902504c27748f58616010c134805d118f4ef434587d0917b12e435548a58cde08a433248a38fd20d1244ec5b32489143e2878f92912f011429b907c8207094c081487b881a1e32429c99108162d12427cc0118e6311c2d88c28909b0b1c188473f8e7e32d43a08cc88e7f1cf439f8cb290931bf419786ee908f06240c08c96908b354c0c98c9a908301ec18d483f86623f523dac29507c114862288431089e35646ae40978a421ed404b408381063f4a41ec22d0852354236ec4f90db920d61f4916690670fa46d3463983aa18e2417ca57158116d641785b512ae16cc4a445b58b6a17045c2482f928e2da42dd8b76905320a4101482d9aa2045c06a86030d3a4c62415c4730a5920a68da8590904f28d451f85bd145d20963c2878114f9134e2698f9b27b1208e3cb86090eb6145c07d881a86b31c1c1ac481f84fa1a1240ec5890b16367a40dc5171efa144240cc537234d205e1638316902b175c7fb48138bae3b7a408c76d10a1203e2a3874a901717440b587ed836e04443f648038902167a400c0bf0b96189435184630af91ffe0b591508ffb120417d47fb8a6e13b23fcc1c51e751fde26586f082e718d40b947f5895a18923f7c32b0de1053e014801f029d1fb60b581b7280a01040a747d5a42e1f523f4c72d0dd90d661ac92568a9315244d247e7886e3e7a3ebc289052e00b2049c1e70125048620a8930823b1f5c090811f023a2c323ebc96b121a04944a047d595d6102c4ac47d3a64e2cc23e8c3d124ad1f3e20691a08f9b31cc2df8c288f973c8c5a247c5a35a1f1420a89b88f8b102c8d647bda8d629823ddc40d25451ece2068af48f6334b412d86398c7217da3d7c62d07511eb6a0492b28f43260c120890a8f3b39ec16e839328251e3620a893e8e6738c459b471fa92e26242058b388e3709cc7a88f7f0d591b6e90093df0ccd1b4617085fa822f045c0ef46cf887e3d12365c43f1d991a9e2018b7c8d4704ac09d802c89330c1424c469d89be52c2327c5ff2815153e013854e82ab19ec0aa45df8cf6177a293c5d31dbd134e29384d2887b175c21e45218a42402215ec38505791926306923a8c7b06845f7462b806250ca312c5cb289517be1c38f1a8b8b14dc69545a18b9242da130c1fd04c1167e37c868c8b3b1bdca1e459184563bc22c7c05d2775156e89293348aab3b546ed45538dee4cfa2a8c7031955153e00d93508a5b180c9aa452b92262472294c6091f491476302930e8a13184496040098daa002227ec6ed0de614ec65844f5a4c64bea26ac04d1da113461c29116896b051c0a5804f1e250dfe2f98eaa86e70dfc1b944b38e4e056a223c609088d0ea63cb899a874f04f405f437d96860df459683a9074e186c58b840315ae105484d893c8943468c8ff449f8c1e04dc2eb90b4893b05ac10f449b8ece47fa24cd4c7011d125e384842d250a3eea230c4c91fda131a21ec13b090e16021cdc39b28610fae35886ab072611021becb4313a217641f58b41087a1854452837d162e2adc2018ad7044211821bec40315ae10f430a837d1d9d11869238b3a88bb11d42be4453826e06f2226c5d90379110e0e285e6888314f439a443d968610f4201844f15ae0fac5a0843d074a28945a18441059e0e5c20a92c888832d0452b8b3a887b2d0c2018ad706fa2d0c20a893d0bb2267c22b442b889e1d1a20ec437081f071421043f3849e46221f8c7090f0d0fbe303907e87db173c2d543eb96860fb43b283a90f2e22941f788cf0ea23d7c2d785cd0e1a0fac58b83f117ea2c8a1f8c5ff0cd6040407085370be90fbe3cb83a90cce233c3a88f5f02022d0c4528415127a5354070853b098e01f455b43ed8e0629ec3808af90dfe2cd43c28765114a0fb459683ef21b24adc5128b3b23be1054201861b127a2b5c58b85d104410fbe2d785bd0b8616dc584893d162e48d42bf8ec908d604644da809122fa193c0f943ed8f0a1e041d488f687d70fb4584860707521e5c1f5866a87db0ea41f683ef15f20fac1de43ef88d611b48e68b3487db0ea41f586670b9a472c58b43eb849627421dec7970c1219aa1d4c615074f436c56b837d1daa2d0a1c5c11f231d0df621b83cd15cd0de609281ec86ef36fc1fb840d175d0dd61ba8c7f0e3232021bac7110e2631f21b9c52f0d463dca1b8d38b09d203841b6c639269d0d460488352869712048e643458de61bb41c78736867b51bc3ad43278b52) (q (ReplayFast.packedGroup 6 0x24fe68e8919882e1ae4361893f1316105c361893f0d7224646208c21275e2ba2229c24f08a5310620b86b90d8624fc62085570b6624642ec8a5b153e15ba49fc93f1b21054e0a984950b3124fe20a8daf081a105c36183c5127d36fe08781de8b3712540a9859a9b5f24646d78dbf1231262e20a898a9233105c48c8d289ab3506c2614d29878a2ba6206932e923324646c8491b882a246a4c1c5570c3616dc4c14a5f8c1e320c243908e93071d9435884950b29246648c83c5082e1b0c43d497592ea30e42dd898292eb170c2db89749233105c36183cd00fa0b3c18b83d114662ad42068b2f15d2416c58c44179a52356448c841714b6297c74fc5cd02d601f4a02825304963a7c16583f5079a1fac18c4e9f8b9a038474cc4a9153535762e6807d049e501220bc9191ab212744c38d1d082d24666ae8d59093a1b2468e89189acb18b42d24d599aca3562098c131005935966b28d5c9d2b155c9d34e318bfe19ba6dfcdbf1c6135966b28d909d1b11d43514d659a5235947188d2a9d03079c1a74e3194660b3c03e83d11b6e0c5c3eb8df7077e388e5fe81829acb35946948dbf1a5538262e984b5a192044425a4dbf94660b3c2ec807d1b6e0c5c6df83d1156a1f5c90c81bd1d2e37de1c486ac9b7f45c409584d49acb35946df8d91878a36426dfc3c5292e34a46d7c24f1466176403e81bd1b5704cc6414d299a160f146944a5f882a261a20bc41714bd34a66948d509233105448c4d29878a34a26ccc9ad1fd134a66c883cd1a5136562068b129b2710344d84d91881a43926b4c43708ad35966ac8d5d8d7a0f145994d59878a35462068b369a5b071481d4d2b878a525a694c6bd0ef22ccc68e840d15c62c4c68fc4371e853476167923e9a3714e40704d198c364f92688c16701c1342e1e2930c966710345994d038e22072267ec54722f910fe21f939e99d30f2c67445c78b8e435267cc62d0b4d33be3cb86090cdd33b627586ec99d3182c127906123e206c401f934b224d339e0a1921299cb1c0c1d9836499c702ac308820699c310fc7668615084206fc9e84cdf863a0bb266ed37d0c5a414c2d34cdb8e2223ea66cc31d0de91646305824f040a16440db472d8e561cb40704cd780920aba66ac1190b01334e2358688991f0eac1d880e0991b500c1508649190d26d60688e9889f30c6c18c92cf13690b6e06980dd04a90b16162818905b6323c27c84ff191922de45b820899a31f5c1e04ccf837a06e4123817c999b02ac97f4ccb81f60f02664c0cf1e21330e0288ff2998341b47aa496381f602ca02ec05d12c532d602e8cf891bf017446f480180ba200226ac05d09a9134602e84d08faf01743eb46a380ba1a8a1acc05d06b113f602e84fc8fa301743e842f980ba0be21b8c05d06e10cf602e833c892f017424b4cb380ba3d4a133c05d04cd02e602e80b8817b017405e42e980ba0ba2658c05d232d088602e8220995f01746b241a780ba069a655c05d27cd32a602e9434994301749d24c9f80ba4ec264ec05d1e61326602e938a991701749b04c8980ba4e0a097c05d025d321e02e93189907017499c4ab580ba2ad262ec05d1f75313e02e91729897017488b48f980ba23e2616c05d1f292fee02e908697df01747514bb180ba3a925a1c05d1d19038602e80e0805b0174016430587e20c140aa4b4184ea451a59dc6731a0d2cd609a8204965b04d48734b2388da47fc3ae8682849b1844050824c962f206c056801f1d552c2637d8e71063a1bba57cc0890996144a531c70901560da247dd3c50e8d23c621892828a031cf428048ef879a1d6437748e780ba4fbc01648db881a0df246bc5cb219123063018fda91771bf43c348b7a666082a45ac7011d3511e623c8edc915f164c04b489b80ba04fc99e488f82020e0c1e04177822a05da16dc2db1915222e64f81971b2120d641a8d931b2921d60c48185195121b635d91d490c317fc11d48578c02160a42ac70f17cd162e3508d6881ab177427640638162080a030c58b1b49017e055870906d5017602f805d10aa01842018413081a470c447886d01aa22d40318861026a49c40d981b9053a093c2d785d11176226c45b8a6323fe19f62ab80d78cfa15ba031d1c300c2100c42a840d111e018c06ac5d7027a448a031c0610806470c45a91c92386018420188550bb2174444d9297116d0186030805f00c622bc1fb88c107ea035c06a91c080c72154031805d10ea215c9da88da90eb21d41ff83c51181215e42b88fb10aa017c02e88ef0b5e175c46b855715f2222c42e88e69117018402e839707420c4414a888a91df215c47d885500c2017c02e81bb04722be49d4845711160e5c14a831090af23bc42b88da91df21542e891c890af018c03088570ede2be447891550d65239e3c481b290bb04642b8485780c6017442b88ef1a8e473446b846b0aae51ec2b748578ce2215c43a83ff0812239c460485780c6018402e831704ea217242ac85710aa105420588e791ce22ba42ed3c30d0d215642b885d081a239c42a4af980c2017c21883f50872230257ac1432079215e57a8403082a215a57ac8c108022172573c6070cc920ce4198e1c95af162c6d14a7d8c0e533253dc04f217129ce198842f079a08d47e7907c94c71da43b588b694ab1e145124a4d8d6249f43554a258dda1bcc1c79426941f) (ReplayFast.packedGroup 6 0x262e2d486c1894a320a345c0731d3e01f418b82cb131519ae14f828d0059111e3478405053e00b2039c3c500e50fbe24084470b3e2fcc25f4073882634ac7818911122e021c335868b00e6370c1f7466b922e021c346847700a2320a1f5c68f0f0a1e0434892250cde0fac33543ef878a34ac1f786c107de34ac781c40d14461af45134e8d85ae0e141b249179d1a245c0434e8d8d22021a360c6c90d82103459e43ef9a56021c1f784850b3e1a447818e8d07de021c24286910986129c64182a712223c0e2428073181f175c26443ef810e0fbc48bc48908ee320a2f7c9170bdd0fbe0438d2b181e167c34883ef0bb61324746c0431e060aa487b86ac87df021c03984c90b5e3a32039c69100e60aa41f786b09d1b05fc0438c0f07c60f147464c0f895a1ac41688c0f07a2313a607cc0f0d210fae25b83ea824310340904f0d8c663d92784c5cd155d2f862de85b317c13c1e89b93370ddd0e0e069846086770cec1c188cc9e0b1bfc34782a7239a3c0623b8c869df7313c3464ef98e46469a77bcf670ea13bce2e8948e9d1b1d945e28c0502ae219a0dac1270369379e25c8d3185521ac2695c2e9010d25fe37f8513057e146c29b878328a124260568f371a6108f6484823d048225fa4bed04503e125ce967836692bb172ca29482381a6037412d441794be1c047468822810f021c4b98d2a810f25f44ae8417010e1ae46f383c51d62181c3cb824f0baa19ba6f3c95d12fa379c043841712e63bc6303879714fa174c45282db19663bbe53e88cf0eaa0b0ca614973882e021c6f3897d1d3e3ba24aec95d082e25f46f3808712e63ba46954eafa5aa3284332497392fa379c4ae8e9f1a55259e8b7803f0991257635c841712fa379c0438eaf1dd2259c35c81b112ba17042d9897292bb10544ae929512e53bb621b925e9dd31e5c2ec8a9b117e3fb429c853b294d3abe4be8de7010e3a7c7748de712fa3a7c04386b907b23aba774c6b91d61232e3cb8a5f0e02232c4114ed1878a24ea746c70d232935361208d4c9a3f175c8648e8d1e25342e1d98cfa92fb347c68583cd1da2103468f83c520c925964be85bd12c93b4668f8d2b1bce105c03e947113153b0e23a812e9d6310345db4d1f9a3e3ac24b3c41512cd3ac635c8087081a3abe1e28bb69a3f0f3468f4ead881a2c5268fc40d1bce105c03e94711316347a752c76502ad347e35c80871a3e0f145954d1f8eca1ae404383c515ca347c58a4ea388ea1602718c7b90f21262e03e816b131617449d09405078a0f442d484a9117e3274a714e098e0630b43ad4de7810e0f146f38b330d8253ba6f3c6b90d8e53826d7d36b07e931262eb8a9a83ef07dc6244d91a7a214d466bc60104c53086067927a8b2b1bdc390875085a743342c085830b92180431d4087878a021c61085d70b2a0b4a523c48719051ca60e28e828b2b129c21e8c8287df129c64142d3897e379c0adc4751905021e1e28a470c2a021c3869124810f056c1f7841719ae12743b2872905a6291c6c880cf0eaa47d491c80870b291ca6523841719ae127448c8daf046a38243948d909c13291c6d78235082e246466b849d0eaa0e1c6c84daf882e24645238cd7093a1ab43948d391b23190c32280e10f2e17641298e309a531d948aa4a47878a291a607c2a9098516566028bc50b2a219a523c41719ae0fbc5e2849d10ce291c3b2841703060fbc602859582fe0f8c0abc61b0f26194c10981571bad060e3cb85d90305055e853855723964f242ca859702ae3ac4a7e4a478b5e021c3cb818383061c9ca534087810e17bc363878b8f16303a2f7ca470b6e2922043cc1b0b6616f404341838f2e17640c194a729aa17ba688c32d06c9335e1e28c20826305140984c4186ca335c1b34c2187de244252fc79713c1260e12581ba9273510c2bf471d8e3a1992485c7970e020ea419e8cee8cfb1e143c1875287df34741f745ef8e5203821f7c4170bde0b3c1e2939912162464206867d0b5e260c1f78933926624c42dd8afe926716cc2e089328cfb103420b85ef078a0b3c48c890b14be0fbc09084150eca24e433e893294bf105c1e2840d0bde26ac167891912164e643cb94d71962185420a893314be24e42ef892c94bf10dc76749ab8766042a4c1c60b17f642c21f7c79707de29f47048fc092331c9c25586b292174e642ec891900fa2a6c6db84ab076e23e481381ba8bdf10342f7890b078a422a485c40d0bde242c1e28ff4921717bc206890b0c3616dc20a8983078a461447f498394660f1452f89308bdf28cc206890b082e0b3c1e8891900fa10c4a388db7062e0e5c1d98275156a17bc79b89ab135e2c0c53a835113062bca4d5ced50c3626aa574c4cb1171260e380847f27e5242e1e2890a92330b3c70983f50d5a14ec0b3872901c232cc03b8db69217105c48582cf081a10544998983126d242e2b38a33059e01f41e894711b6e0c5c1db8275156a246421885ef24322ba42d7890b03792ba620683b3072e05fc167877915d229d44d78b1106a2155c3c985710c52115c01bc03706a52ba64c189ab915226aa2f7c3cd0bde11240b38dab036524661678e1307ea12ac6884417923234a420b498b8b9201f43128ec9213252cc21e94050952129401689b518960b1c18c493f894a16a248dc4750059246620b86c70d8624fc48d849d1231)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e44326870d25bd2286039876511421ae46c787910e3227e46fd8c6491433ccc2018b9d151a2dc445489c48c9703a4266864b0e02327ca5b8481005224244bf464b80e61d9432587b18d72363c3c887192515192e03984cd088a03a43b28b51199e214432584031715192e03980e9199e3d14658870111421e0c3d8864a999f100c5ca4cb188062dfa3d8c3a30c061a7438087930c2a1e442fb870d0eaa32cc31c8ab507c220b477589cc8c974ca410e87931e8a18543c8870d218a3ab42e887b10c95312e2098f311eda44c451d4909809224224b2d50b12c92b3e2fb85f520a6478c2d541578c1e3b244dd40e981d2055c5678bbf95ea2d2e2438475190d2b3e0ab80e900e626fe4319328937712b42e48327180d269609a83cb199d267609f829b190d226e1b69373091912ce35991e30be905a60b4821e82af01cc0748157113626949cc879729a20f1c2598cb10c2a267476a49a581d2055ca6888b580e6244a44dc0e902ae534478f430180fa0c023bcc13529450dbe1e59330827f0f8409f8c8682af26ec074808f0ef2055c45a807311360a6c64384a706de1c343c88f6b1bae534a44dc77900e60f844d283c9094e226a4ddc0e9095a1aac386808f0ef201cc3c8878f0c2a10549488010934b023c93886ab0e1a1e444cec4150021055e0ab88b581d2023c266cd2b1e0a20e407a436f8eaa3b9c359418388e6129c261415780e61df43bc92cb265208740bf93b7080601cc0ab8f0e81eb100c7a48f4d225e0dba074c0e91e0a060c07a876501d201cc3be8403078e270c4e3899d138226ec3f38db922720c844288615037e41cc4df84cb0bf903d607a8183899a03a40398403078e10540c1938f1242254c8978942830701cc20183c7275e4edc2ec81831216363c7b58437168e01bc5a440f581d20f1c4d2877d099a01cc45a844f01e9269603980e9099a0f1c1cb877d1169231603e813d0bae06f40dc822504b522d620a8403116a115c1208b4d172e2a2489c83211d0122d62288011086e534c92493b7169522a6236917c907704f45df44cd80e6258407483c7099a1d9403989950d8e1ee478b44cd81d20f1c41d84cc907301cc41c8f6c907701cc4ca86c71eda244c0c1d0ab030513361cb84cc90731b1c6c744cd80e626543638f6d08061b1c03988a914690ff61f083c9149a129c098436f80e628ac3638b4e823f007c05640f58eca38c2074c073023e33fc8e6846b0dce09d434b873b1a560b7c33d86cd107220ec41080e906fa100c56489a51122223453580910eca141c968835125ba03d426784cd118a0dbc89280130f2103a603983fd023e1b9c6a3827500e603a4965411f881a01cc6f98d2b116a047c2068403159d246e03e84ad296610f40e3932312352b3e0398ac914d601cc99485d70efa2b3c7538a7d27fa3a949cc8a9b0956312a567c24114ee36e486581bf0c2a4f4456743fd87fa1522752d3fd249e1d52569c18b056129462eb8f12823f047c4f0c07324dd047e206811f00e637ca08fc0731a5622d4206837d08062b245698a6b08da4b4496d84cb159e01bc56693b7208e24ac568811f21d922d645a87010c1a11fc80593251dbe146c2e987e5098612ac5f988571dd6011c5288643287d22d603992cb080601cc2a489e100e622d4235840d06fa444456948b59a5601cc45a87e50992130c2d784ad081a0df45698acd0ce63a54752841715a1278603989e1081a29aa4f0c07313c2269414089c293c334ac0398f53081a0df45698673082e50942de841512564edc78a48b58e02144c28d88b50f06180c46489e117e61c9c26184bf057e01f403a830d005232a42ed4f5380e61a049854f4d80e62a2c3638a0a9e9301cc5cf86c714753d063b4876b16fd3cce2018b629e63100c51c497392e60d92797c72701c12ba630a8ae89e5b335c8644f2b823207ca794c709202d3c9e201919a9e430a7493844798b96183423c80bf8d4602fa78fc07326513c7611786429e33100c6b24f179eda1e4278ac56f0aea155c0928acc9e1f10345664f038bfe1b42768c1d520d533a609a8ce89d730f1c746c71b2a0d359620a894e9a5701cc4f34d19949a12c46434c15807e082a607c0d3077d2ede9548314967b0e2418c447b88f61f8a4b4c3b100ee0c6a223d1371d190fbe024804d04150fb608986bd12d1021e0b583ec80e7021c03983ef081a121493084471d7e1d9448b8b3d0d7a2c5449d85bb299634645954b3d810e01cc1f7848524c234ac43d8917890a1a2e03e8c0e888f12142e48eb887df10542068073010e0fbc912829d167a1af43458447160d1a2e1f78917167a1af404383ef0b3e11ac0399225053a103434594f316292cf604383ef0b3e11ac0399225053a34ac206868b176e2c2a1f7c40d1a560fbc59e8c150d7a0f145834c15878a2c2a59ec3ef081a2cf435e8ed1078a01cc20683ef167a1af4345876507c62c542d9855702ae2cac8698ec4976f53cc58c4b3d878a1034695868b1632155c1f78b3d0eca45941be4b3d878a2cf248bc08700e6111e37c859f059e1ac423183d1088d0fbe0398ebf010d05c638283ef193e05c467c478da08e478c6b2468b810e01cc3458d2b1a3a245c14e840d0f1a1af45db4969a8fe30542e1896899571be4912859f07a251542028cab079a2892345c16b00e6021c345829f0ba2) (q (ReplayFast.packedGroup 6 0x18b460c4ac99f7a17342569330943f32c44ee840d00e61df45648df29433287c2de8a189593100c0398ad11592151c6fd4d01890222fa266c4cd0b7a170c4a3444b9a02112c5b64d018b7a16dc5b44c6b973216f45ba4c6798ce1ae463549fb94021ae44fd4cb199fe03b2654cb070b662c52653c3a106a1319608c8bb78bb242b25cac07317421ae45d34a3d8b7a27962d98b1093bb01cc07483768d8f01cc5d086c7147922d64ee90a713c9087e5cc85b71705071e25681c7264611cc241802d02ca087a3e0cb6f0b662df238dc7690ed62e0a1fec1bd021a06ea18ac07316ea1b0c5b740ed81d203b216acc010d861de2076c07306ee1b0c98540e981da0b545df807301d203b41fe82d5062a0ecca838bb70f824c9216ac2d51a55116e2e4858085ab03a416a83fd81d203b422d871b07fa0a8445a8b05990e11d49fa43fd80e60ff256ac44504b208da4ebd1a50d591616243804d0b091c6e695845b81d2116ca83871b078e116e22d80ed00e63b7c2eb932888b703a456a8e8d01d20ecc56a87030eb61e0c076807313ae116a56ac3c700e603b44df83c701d20ecc381875b0f0603b403992ad13af0a2422e9328921311740a3802d08ea160a22ec5d70afe175c22e86a290970ecc48440ed81d203b44eb8d43109603d401083b322ea1f063aa8e2f0f81212e4eb80ed01d221f424184731096321c695484b81560ecc02f87550fae212c5ca49d795aa31944eb831501d12b5607489d701da2b545828c6581d22b544eb8c4b87660a54a838f510625306e2568ca897e700940fb4b05960a0a845c5c07316c7321c2538a4c960b03a403983c9149a154425380a5190d2b561e389d79a5603a4a2a80e907662b5403991692651246659485bd1609112e2d98b7a81db03a438180ed019e034c1da8e090eaa1e0c22589d701460dac1b3851b04d63dfc2398c5c889703b406980d101d20ed43aa873900e61c0c225891916c6346407680e9076a042c225891928ae2e2a5b1c2a101360daa48ccd2b089703b406980d101d20ed43aa87391d72112a41cc4c70992129c249444b81d2515407683b50e06112c56a845a889703b406980e9019e38241da810b01a21d5439c94551e3e4edc32180730e1a112c3c181f110720c7460d49098e064ab241cc42f07aa36ea076c0e9107224240768315a8ae03d2076c0e9062a20e4484945701da06c41e3939b16c5242641c8d2a85ab515448440ed80e603a441c80ed28ae279a076c07301d20c5441c80f501be1c0c39389190eaa0b54a7a80ec907303a418a83b328aa2fcc3aa807d0e4e4ecc484431581d220e4a2a8314976f0ecc3818bb72a0d0c56074883907661d5418a950707920f1c7bf445b88b60c4a18ac3151e3d2fce5f989c4976f39ec14a8bb697e703a45f98e8d1e3d2fce1e38f1e862b03a4381883907660c544b9831d00fa4ecc0398bf30e1a306e98592b51b812fce07492b910712b5613a8ad48a17075c2fd431581d20c5441c83b30e061d54285935b0e721f0442580db085e077441584968a1720e4074831500fa060c28584f9852e317218ac0e910720c5403e83b30e0613e256ac07326164b2ca0492151b81142e07483b322d10c56074883900fa4ecc484883915aa4e64070877d00fa03a41d9807327660c543aa92cb24c60c6404a86a927850c5607487a707661d545ca870300fa0c543c1869d0fae3b4428584c31f5a0c6218ac45b06292e561d9870306d60d9c144938895ab03a441c807d27664edc484483980e620e478289e690731d946958ad5078e20e4074870322aa48e256acad51a562e2e1e38b6396c601cc4ca86c7080628d25b1c8390eca01cc7a188bc95ab34ac782807301ea2a362568a4c92cb329c18c48c5876e433a0f2cd5503ca34046da48a1880628aa326c75f0ed61d9c8ce864d16c51e2e3808513057e130c26f8bf28ef3306c3c5464da5262e722a7c7671e8103d6039864c81d303d478280e88a7f0a4c77d8029191113364a685c116d903360668619228903a607a84cd0dfe14fc03980e91a56327c014854f115237049318aa5281114fe1a580f581ea03a44e2411382261ae44b240f5899a01cc45080f524e20a6c074897f00fa267429680b10ef2091ca68808f07960f2446287650a7d27e62e892b08a7f1e4c30a87910e1a1d5465984a30a7e322c261477980fa04d43bc8fdc8a5b1c0423995030a5a2fcc26140f581d21334a68808f01ea23160398d8f0f631ae45a844cd918a1bfc26687b1053a1a3a266c0e9099a1e5c46290cf0dfe48e47b2853b1e3e232e2ec8a9b26cd231626680e91142231446593af1de1232e53e93af05b60b0c7638eee918b133407488cb11421ec44e285d9117e2a6c7de8463156a37ac24947b181d201cc20187b1189522860748908899b13346a380e9114225fc2668909118a27160398403082a46424bfd1a9218924260398908914313346a3807301d21932266c8a1099a03a403983c711521ae498586ff07aa327a484d30b0d7222a6201840d15a9228626687b180e60f1c4f3464d932a01cc35c86c71e61095e12b8b068c972e542de8b70899b1df4266807301d2192c32684030dfe327c0398029003610343d8911b0e32321c1be47b1886e0f2c563464d999e19342018dfb1389192e325807301d21d9445087b10c9b1d945a88ccf0f26) (ReplayFast.packedGroup 6 0x41e46618af4960b1c0c06883b522320d92568c60729912b2e994811b0806035c3bf84150ece2542564cb6d16e220445b542558f2e25fc2e692d5114a0952563c36f156b12946434aa988064eb242acb8316fe21545434a91853a52da31fc38505b905ee37f863e80c705ec878940f019e08940314a1f822a05e24c3cbdb130d12462488c86941f0f146744453870a37da182c5d508a503ae308830480d303ac03449fb8c0a42ea406c635101927c61c38e968d3b180c34e452f884e283a250c5bd094103be2978f9c80b703bc02d49c98dfa52ba4ddc8a927c526be37c8f60920f322409f46e394c61b8c6ea4243a4d6241c12189f0930f37a44d74971809e403a3a1c14312e1067e38181a88237067c9db811b033e0a54a0183c501ae272408d819f0f6a04e43a1883b990e01f42ec84a708e613123b5c2cd07560c423a1c11b0eca51540cf87b502720a54a0180d70efe16bc30ec07d1071153666b84ef01ba05446c8419f833e046c1e280d70f6a04642a684ad064e16bc3bf875f0ed615c4977454d878a067c30e4545809e124a294cbfb0409067e1e283cb033e035c2a285af0cf1067e25685c92661046e16a83c5033e046c2a693af0f2e01f42ec8dc31536129c36684930e0214a438dc33d07511b3614d8dea8a9b035c2a689c9276e067a2a6c83b033d087e33b9232833f087c08d819f0a9a187606b89e10cf115363cb84ad0b9a12fc2638ac900f61c0430483a9114a2ec210fc3c7033e046c4c386cd0c0e1e5c2e98a7d0c3a199416d8fc0833f26ec10f80d7086a16bc0cf8403275a451c8c5827508d60f841e4848c843f087c21ac0d72305087e2d780d708064eb46b2918b08d610d208dc3c5078e046c4fd8a1f043e4ebc38d80d70efe1d0c2d9854c843f1c6c06b877f0806087a50fd3b713f70f144fd47438e862dd24fdc11b1e4d27460988ab507c1046e1e289d10236035c4fd8ec5276e11ac3b2877f08061f046b093a293f7274408d80d708064eb44fd87650b6a1dfa4fdc0d722ae11ac8c58d6493c3100c2da49d18236035c4dd93b713931d94463877e9377035c20184cd2305254e3bf87690ed63a145b48b5b16462df2463c4030895221e20184cc8a8b2d2c1e485448237046c41dc43d0d160b94624411b82361b265a592328cef11d409890cc82370f1406b811b0cee19e63bf87690ed610544a4411b878a0f242d7811b08d615162c0848d918e04c221ac4ad064e160208dc11b0cee067a08dc4031ac22e5c2e1895281db4e74220848c81af01cc06b86bd0d92100c41d80ed14720b5445440ed80e620ec2a2889f01da221c41d86790236054e2ec815281db035c35e807301da10d445440ed886a01cc4f380730cf2100c41d843501da221c9db844b28aa023c06b89e11b8201cc206945514d62b3456391cb064211ac6158e70886b035c35e86c91076100c03982d5086a28e233cc8871076127c9e0867901d9221e78f807312260b5441dc40301ae1b2435e86c300e62e7451b89c910761764443811b049e0c049854887907627249d7886301d920ee20180d70d9201cc3618a3713921af45ce8b931076046c9858b9f296a49c41e38a8b04ea51845a7483b910e272406b807308061b0c5cf86bd173a26ec5be9309027a20ec40a8b891e9e2d82443c9c90806035c36180730b7a16dc5b7888716f9272603980d70d863c624ddd00b0b9230645b0861522c5261e30389ba910f3b24076843d1609067e0cf88869237173456846c78bb2093c18046a7a47e274492e46798bae04f43c290b482a7113409380e9904a327a06bc0e900e60ddc07480730806054c5d08b950d8e2eac4c3867901ae52d44ce86a7094e52ec35540d781d2100c0a986c70cf201cc5ca89871732272406b883b078e246c5c78b551eb62e0a0a9c0e900e6054c1bb49dd8ba222fc1728a9a934b174474c498793ba100c33c85d901d201cc0a986c7172a4ebc03e811b276e2692476c78106c923ae09e914c906301f445f89f909251e8e2ec8d00889b01f4127844c8e8730945548dad1775054e03980e902a51b362e98ce68d4f2eac0478a9106422d521e1c47313390d761ae83c28cf303a40398f268cef1724327c4ad06dd18762e98f131dbe193c796847509dd16662af862308851456a4a8986862b172460c411b81da145408d415385aa39ca08dc0730236054c361899482a703a408d83148247129c262411b82364edc2cc85d901d24edc09186c300fa01cc3be81530d4d166608d85d900fa1df407480730a9a048c0a9d0a72396046423581b902a613122a6c4031705046e07680730236151616a8435886a2d8a28ac43505aa2e2a21ac2a716490c560398e7285ab32c47809260823701cc06b86c3132a035c36180731cc64edc06b80e905aa01f4361817f00e64a2c09186c301da01cc18a873d0e8642242018b9316fa15342a2855721ba09048c2811b212e115c30e83c7092a2d3c2cc84350a290c562018dfb1725035e07480d708061b1a06bc0e900e6521c07493b71802048c9db82df01d201cc944840301d201cc38d869701ae2e0a091c4030629035e0748557214e046c091876301ae19e433b88ed11d61b3441887a281db03b403989dd0d7a22a2076cd2b143e03b420694cb00e64ca476293b708d6100c56594f3159927de4fd86bd13ed32c614f8b2495a3))) (q (ReplayFast.packedGroup 6 0x16f42098a3b02364adc5d241f98806005c0fc81090603104c16a8a3a83f3005c2018b6500b6271c5cb84cd01ae2e7c5918b73021204f40fc8a8f0602235c5c68a77078e2d4a180c4cd0806005c5cf810903f2035c5cb8b81146209da0fcc0d716ca2e5c5918b73027a1ed40fc405b8806005c02d84cd049e035c0849183082616bc1808a3a83f3104c51d41ab8ed21dfa02dc01708062e5c266805b1d922dcc2de84348213005c6e0405b802e100c5c087690806005c06b8277172d005e00b81ab0212035c16a805b1ce506ae00b80d706ee016e3b28711085623ca00bc4cd002e04240d5805b0dfe173c0fc91cd0dce379c55741f9919e48e43cb8f650a76232a02dc05b02120a8c373405b899a005c08481ab29a21cec2e7830b01ae10740fc8acf1126227c96587ad24c60b7c2ac84cf1cd63a2403e8967198e39a46a580310a46016a20ecbab021106ae20e830b0212100c06b81ab094215443bf84130f820b54517455182123c1420e44a1883a515c0844491960a02bc2a8441d8616100c06b8f0f0a9e4b2a185c0172996042608484030616265408d8b9d22620f1c6c7430b802e133418581090922100c06b84a108390bce179877e8943451c13a83c724e2462c33983e1027220b49be8417094215a43bd8762883b035c201849108260424266914704ea49c400b830b0b9e2e2c1e3918b0ce60f8408c89530ef61d8c2b48417937a2d2420e8b6a86170424248840301ae06ac36e864b021206ac24880170806133406b86730efe462c8a3827524e20c2c20b87af0f8316cc45e811b10a91ebe2018b7521522a12185c46b0b5e1824384893d0a2202a464384670ec613042b4807d0615192e08481ab0922100c06b864b0dbb1f043bf464b880604240d58491099a035c3bf918b0b5e11ac209864b117e28ba325c5b308da2d6a2a7c769162d124600b84cd275e042698584cd002e227c06b918b017711ac7624017802e33fc05d8403099a035c24886dd231611ac20981090b5e22fc41341098176124436e80d7094202ec06b849108061b748c5846b099a104c0848a2f0efe16bc45f44a1a28e1dfc13a875f10ba0f82248c0bb17b2005a05dc01701ae02ec248821d2596128423587e2892302ec20184cd01ae4c2c10e889f2596462c8ff846b0ece1da445491531e1d11f623591528177005c20184cd01ae02ec4ae821d1e1e112e3b482778b6e1dfa05dc0170806087413b85b7017509de98580170806133406b918b0efe11ac3b487af1e1d02ee8058f0e802f005c20180bb086a2b2c20982d5104d04262018a2f0236467205dc0170806133406b8109027a02ec5bf83c704ee16bc864844b13822d7c5448b87169a133c0e283210fb9112e09e85b70b420b5445e4277899a005c06b8109027a1dfc0d585cb0b0211f424841ab8ed222f408d854e8213227c8c185af090a22fa00bc40301ae1fc40d584130896161c36e8673228e462c83d864b007a0f1c4df89811386046c326877b18021d8c4598b59150a042422f82772286005a326c64d0efd270e51a8a2d164628ba4c0c7f10806035c51b81ab0dba192c209895313022d642de8b5e930352844de8b6d13022a1236ec40301ae26544d0811b231a2e72325c7f101ae100c0d58413099a19cc8a3918b04ea0f8408c89530ef6209c3b1811b128e15a43258c6b0dba2d624a9c40301ae1dfc326818f023628ba225c44b12a506ae20180d7099a1fc451b813d078e2a1c5a089c317262d844ca8a8b169e046c53b8b9d038a46340d58b889683451c13a9402950f04f43da940316822652518c7690eba100c06b8a870a9e2df440f811b146128de3f88403099a035c09a841324e20f1c13a9147169e28dc3da8a8b225e113c9bf49bf96922d345a78b23168d26864d08b6e8fe3035c5ed8403137e133406b87f10a92103410e940926160904535918b012211ac0f985d719a91fc620189bf099a035c1a18549081a104c10e9409261609048a3918b007a11ac52885d724c6133c8398ef506f6099414285810fbe04643f88ed71eb126fe06b89bf17b530062de856d2316302a5edc21d28124c2c59192ca97b3133440ac13d10292f5e09e8c8c933f18544cf4bbb8d061d842b94b178b661dfa0fcc70103f10e9e30683a68f5f172c76e41f98b9e182467787af0752094c58b81f89757515444f4b958b9e18b48944acf8bfe411c31681f1159d2e2e2ff862d078e2b3a596c61527d12b2e10e85bd25952aa6616946301c128f61278b2c817704f405d494d97b216dc5eb494b947a2bfc2db8b02929332cc3ab40bd8ce64c0c34140bb817a02ec7108490928f01f49d9494380560ecc3eb87031a2124ae9a993d0899b2aa42018415099a252c4a744cd882a100c5658949128e13342da80d7129a462c2368945081a1824495852b078e046c12a894312a22f1c4aa494d88062b2c4a485b50b5e4ca4295899d003e2b1a4a4c94912974ca416a852a9293100c20a8acb0b5e035c4a7894917164ca44a585c708d6462a4a5c901129a09048c5846b1e2616041e3894b02323b5c4a14949880610544a78403082a2b2c4a485b7129a16bc06b918b08d643525c5c743265124de30a83a8926324c42de8936964b2dfc5924acb9596244a447c05f111e298a5bfcaf508fa241a5b8ceab03e12da623d890696c721f46458020964b) (q (ReplayFast.packedGroup 6 0xa2c10f803b02620562169cd8f0f6241a2098c3c7026200ec14a82d3064a12ec25e85830f0a1e0c94743258b920f2c0bc825919222d2c8f28857022e048a169c3df007504c601d813102b30f7c5a58580828b314451a4131969600ec14a83c7088a17241e5817907be16bc12c829d23ca0b4c42b81170246324425d82a90d622dcc6c790690cf21b0c4914123888a0044192403b8792087c5a5803b02460f1c1f08145158e503c0ac8edf07923c4c2be8dbf0c761e1456a92ad02620eac3df88d7094624ac234415984b211140628b4b00223c4c31d896d1bc23b5467982411309048e1e4821f078e00ec84a83e1028a2b1c0ac812300f62d2ca078f130afa36fc31d87850f062b5424684b1834e1d42246c63b04b2111400b8b7d20d231445678e3d1c1a1a0443a412387920c5c18d83af169604c409182dc82b32d2c0ac8edf00f60f1c0a28ac7281e096405a84451e2615f431d87850aee0d8443c84b111663c4c31d83c9091a2dca258ca811b1e41a42588d170d8625d22bbc63b04b2111418983bf26e20e24356801716fa41a45b944b1802241a433c85bb080e170c5bd415984b23b7c0a280b5078e11141e48b4b02622b1c78984b11b7e18ec4b680111b96378469e81e719e500ee1e483c707c2174c2e485790aee503c930803b02b20ecc381950706264ab40988f5109c24c920acd26104b216bc1e384450f321e1c1f886fd002e41a435e8b6f159e416425d81591ea202641b14159802e1ac40ac46bd932226144bb949d270d00ee1e383e10b92174c2bb85790b5e0f245c487e5097600ec98986bd06c202643aa870d07260b746ff8727002e04c423484cb09e226f477a8bd319c22eb24dec24318d2492461f46bd87c2503c1e483c70d620c4c9b682eb0d7a1bdc37746bd84b2111400b8b7d20d22b3c0acc6bd08aa056235ec9f308022e8a22acc6d0c36310a0acd0db175100ee5c484bb00f61f941f085c9281e174c2bb85790b5e0f1c1e483cb0f321e1c01d836110f21af482589bd08aa056423489d088ab18ec12c84450d5611546c7906916a21ae433c46bd8792036c06e813105ba11a454486e518a500ee1f085770ba62e2425d807b0fca0f1c2e4940f0af216bc22283c90d620c4c5ac83bf2096037c1c489bd0262190c23484cb0d7a00444b68e531c7a34f47068e5d1c8e39f4340803a8d7b09642228b73160a41a45a886bd0cf12e261f0857907922e24068813109860c5c25382dc97130f842bc83c907962e24261831706360ebc16e84a713a12e2618b831b070a0efa5c3c11502e92556190904c8cf319e4834495192aa295c4a84b8395260e845d74b81984e44bc5de482d844a20b2192cf8d19ee33ca162c2c5064a276a0cec19d1b46062465c419d831a067464d47e98de61fa419c4b7f9fc20f7c5ac831a96fb005c008892912b244bc4c7432597660c945f24b73959e00945b944b1818a503c7f0832701b6033c2588b4088ab1154459c8b312da3454715445588aa032c5b9cda5030a37825b7cb6f032e061464d4b6f9b1a06246524b6b878e2d96643821515952d8689e8cf296bf0f1c2a9846706dd253e4c48403129d154e37b85530dd92d6e014860109d61b425acc0db019e0efa5a9c4150802272a11ec44504b200446f187a114ae08f25a7c63b12da395a5a0c3bf291111563a0818508a91d066ec8de50e823772582c0cb1c362e645c78e7917052b3e6d381851bc50e2e562838b13212b2e4e18c8695933c947608318952323cc51a8c710c363112547c46d17ed2a2e25384c69513129c3554025804a032a543c0cb0d862fca542c6f308ce11942604a3b81963b52005c339001528de2758f0287172fe4614838b140d28d66a28792946351cc0704a2f921a25ec207895893ef173456349c7957e44e45e649c389c24082185cc73182e2fa4634830b18d9270625e8318937f2ddc5c89149173526f689f85f68b7f263461185bf18d91f363e68990930330746ab8c5492e313a482a481198fe31844088c7292df11b4614495d959230449cf8c088f1b0db43c68c9892a7316c6ab8c2283ef1adc3618a031752316c3fc8bd0804b07dc06686b7004907de06686b703ed164e6d98def1cce39b47378593030a25ba495d41b124f119425f4925a83612fa491c9f70196145476c8c6691af129c18648cb958a32045ea8dad175d22ce4908923124e10fc492489386c60dac37e9118827f04fc1508c869117007c23485ad110a190430284df23d521d64fe8c57179a1fe45d1485590aa16b242ecc8505de079242ac1a30b490b9602782e4905b0f2c0ba43fb87f600a427948158dee1d6a3f8c2291e711f8e2be87850d251f7613e83508f8337bc0c28db28f5f013c2328c868f1b139407046dd92ee188c4bd430d861a1ac2325c4e1190d15461c783388017002c37743e58aa20fa41f28da28aa3365c70c44cd90ea222a250ca0517a6103c62f41498052007c0a44435a01e0f82027c04f00a20f82065cc2f1872188c065441d92e20f82185c6b7060319c40d241f98b9e05ac67c418f8b9a1e3208dc92b08ca17ea084c18f0efd005e084811b0806005c180411b802e100c0848b9f03f21d9426680d7082628ec9d7811b16e62e9488682f385e647520fcc403002e07e4185810908262a4451d430b83f2100c00b8b97099a2e7c084881516e6) (ReplayFast.packedGroup 6 0x31414a87b528ae26ac20e8435008e01d40a48011022a25644ab890d0ff21dc43c9897b0c2a10840cec5ff254d045649e80170dfa04544f0918303130c944a74149815a00ec0628295083a1ed421a8047127a01d40a48119088a0624834821f281e06745b782db0cba198482185f709da0b1210fc5cd06de06742568fe101b60b9c18b41898076031414a841d086a01d426480ad018a1ed44d5803b052a107421a8075008e24f400b86fd022a503c222821f03122dba10fc6630cc21e1a0c4c0ad018a005c37e85af0f6a26ac01d8295083a10d403a8047127a0454a07836928ae0f243f38d8f2486130c3db86ed1d1e4a7c331821f099904562e6836f095a12a41a28cdd057503c614e86e6818b03c406280ad022a25644ab890d16fa1fe411d85ff12f504560788011015a031400b86f71a5248e2078c0c5015a00ec0c4829d015a031408a823d002e41a46a287930b76185438680f10eaa449c1cb8788847b00ec05680c50312045450f829b0f2e111411d86f70b2a205491c830f0e461184330857705a6133208ac03b015a03140c4829b088a173408a864f047a005c12a90690f0a067418788ce847b173414d828b0f2e2d7c40a81b109260c3c26441898f2e0f841e4841d086a04641e5804700ea06c4261831709921edc2e680f1143e434400b91e31e060b12062c0ad0076031413a829d031208f4008848d132224a44868a2f074235143c98b7d06a21854850895e891b27841c5cf2727f2253a11ec0110b9a193c11e82c39322295c4c6423d880625420c4c03b018a09d414e823d091a062400b85ab058635144798c45140a3a546134189818a0a7411e8a1f007609d424684450312067418782a9071616ae20085b4871711141f28e37082a2e0a0c4c03b018a08f413a829d091a16bc0c48415055212ec2dd870d0d660b0c52b8c4314063a5461142c3988e30a474a8a068313031413a829d047a00ec056828b0536123422284150aee08e416d82c3105a198c32e866106723a5c7ed838b0b5606242ddcd450f21062639f81930312239ca1f8d528b5735143c8870d0e7e442c0c981890292354a246c7e71b1e41a42468521887216d2246d3f9091908f6062829d05360a2c13a8445015a173408a864f0a4208f400b872f06ea396c0c68da8847b11142e6819d0fca193c11e937d0bfe18b4825863911cd08f622285cd033a08f42d585bb0972048c74745bb8b9a16ac25483450f021e1433245219b1e14565a882d321bd0e164c78959132243a449440c58a2a0314008803b083a10d403a83e102920f245be831b062e4db45ac838520960b741df84c301a61aa4377910b0f0a17dc30a8a348a2b0314008803b086a01d41f080ad0b9a2dfc327823d0b4d031601d843500ea14841f0841d24c2111405680c5281e14545b7452185863a5c18d45158fce363c834831b062e0e1474b84c9099a16bc10fc6c30919048e37d8e9a818b10d403a83c907c217345bf864f018a0b0c74b948882271f040128ded030a36c2056c3c7043e00ec14d82950a2a044c09180ad061e111412c8521158e19e2056c03b043e0a5414e84450a2a044c00885bb0c2a0a6c09182590b7e1af482585a7018e0e0c0568b608b7716ec4438ecd12ad1af62df821f0536145406e8ac708c116fe01d821f052a0a6c08981230a2a14822ddc57921b6255a2bcc9c5230514862ed8521190e12942d64521802208f630a8554824741b409141138a2a087c14a8445047a0a7401d829b04b205642bb830f0a422b3c2bc8979022616fc3aa870d223515e622282590076087c14a8159053615dc29087e50bb612ec25e87b08aef2dbc290d06d170e0f7c06780ad0aed145611e821f052a0a2c28a8b7d1bfe4e5c19c4515843e111414d82590076145408a864f018a031c18789788a2b087c01d85db095a34c4256821f052a111411e829b04b20f7c64886ab190e41b43908183002e3e348348576847b0f1c11e43ed98e63d14623423d843e0a741f6894f0a4208f428a898d0d6e264228ac6c30a29048e5be825907be2dac09145218076087c14a829d07da2df44a78011088a1e6412c85210c9e031c5a78ddf1cb223043d086c30d791486290803b043e0fb42bc85da8a43087c14d8521022915e6256829b052a09641e583df1e961ac435582cd01da2dac9e6812280d339246f18cbd1b4e01a472a45218076176c25683ed043e0a6c14a825920da2e1c1ef86b10d560d849ce8acb02450fb610f8295088a00ec14d82590af20c3c2dd8521022a0564567897907da16fc52b87cc8a431f9422282590bb612ec25e852102b21ec61e583df190e16b423488810aed14863f2844504b241b490185208b77087c187844504b200ec2dd864f0cf3031c4bc45bb843e0aa425d86b08af3111410f829b053a0a5412c85bb0af219e45c384cd05a62dba33cc0db16b225922ddc0c5022b045456381788af3087c14a84450536096401d85db095a0f7c64883cb0d6241b40ba8309019e02b4290c5210aef33dc5a9452184b214843f3421f80760f841e4841d043e10d2246cbc11d2a10045ba43258d863c9a121ca5712a5087e03a9261078e111412c831b062e0e1416e821f281e176c0628011018e382c71d8ddf1cb21a04121421f895a130a098c1310c823acc06f8b4082b31054834413181b6033c5a0403b8076)))) (q (q (ReplayFast.packedGroup 6 0x39547248e3f012e34fa01dc07704a606ea019c7910f1e2f7430c9275173500c61e3803128ae00ec366806d0066321c2398ec4806700c414a884b00da00c414a8343088a00ec0bf83d905be01f42ec80ef002e41a4019807d0d9a045a077c03b00fa00c414a83c901de02d2098c46709460d12077c03b00620a54a0187b5023201b42ec86cd190e03bc54489690e1a1cb40b485ba812737346f18cbd012634fa077cd8f01de0b4c09c40ef826241a403e8a89094e25a439684c502d211ac04185b31ed50396a56836480db00c401d894700761b3401880e50e12321c1e48295068611140bf83d905be1e641f8807d08e606b400b80ef20d22a241ba8e111c8232fc01e806c835b11cc32584690946068e253834481df1c243978f7f06ca0da41d5850d201a12bc23440e5807600c414a83c906861114366817f07b20b7c0778017092241a403e80e500670dd43978e11197e00cc036c06d0f561f841428c9304ca387c73d8e2c81cb00ec07780170d9a41a49db80e481e31c342dd40ef80620a5437e92af00761b3401886fd190e1ed408c829528061e643c3861309d61bb4077834501ba14f482585fc81df01f437e86ed0e1a129c234883908d627e42d785bb010715d40984031810603c40418031036200ec3668031275e020c07785d910623ba2073c017019741a40654081a222039a01cc017010241a422283d91c0a19fc01c834904ca07a44448a93050a1dc43ef87630aba1e6a0c1c6f70e4248e2041c03b030601540d1812880ab1b3432580550516020a0d1c03b030600c4366883a83070b5407781831b1e068c5e68c7b178e31da0d1c403173a295c5d0418381de060c094c01706ea41a488d8128830703bc01d86cd00624ebc0d182750306321c0148a368307060c0fb8beb035a11b4343867114022f3c62c87f9174d06b6a3b8c2883071a2434290df0eba48243bf81830479068e01d807d01de0f2405a41838ad211b40a48cf11e6648220a4c76524121dd45b34139a0d22d4409887650ce20bca077c03b006203bc13786cd0c3904c621b8439169103be01d85d9006103164118460816b0c6c31f831680ab0f8409c8b64806300ec02a8275053a0a6c03e8031018a005c83480cb016a12840a291110ba211ac55a84c4818b00c402a829b0516192c0414031818a015414e829b007600c40778c87002e41a4065807d04ea27e42dd8d450f2620e422a86710e321a1c5478c268253005c1ba9275175103be02a829d018a00c400b906901960a6c13a803b0b5e17442dd80e722221c6490480e581ca321a073cc2717ee4a5462240e58b761c3454440cb843e31e2018c0551f1a031401d807d053a0a6c1458275088a0b7c06590690062321c03e8029030641a403e81290c3a21d440881f70d12216c90440318ba2321c0bf80290262077c628863b0292372c65d8d3d034603940188da521b63f42065c0550536321c0d7803b00fa015414d828b0052060c062805505160a7414d803b00fa06bc2228f8d019604a407380ef0ef206b2077c07d02fe0b7c2c384a50c3a03bc20189a081df34ec65c864d1c8a00c407792fc825300a427581290da21e1454286ed071e002a073c0c500aa0a2c14e829b007601f40d784451f1a032c13a80e70c3a1df486f8ccf0b7a2572073c2df1a7632e40d692b70c56161c2528ed50f52039c72241af80aa032c01d807d05360a7414585af0ba2321c0d6c76500521dfc09881ad0aa6322c65141ad950e28d2098c02909d60952065c0c5007601f402a829d05360a2c13a80cb0261060e2a98c8b08ce1312098cd8f10721452065cd8f0fce16bc2e893f90eca1dfc1698c87094e04a40658dff0e420d843594129805213ac36887850fd1032e5e08fab0196157c221859707ce2d5205ac69d190d020e37d90210aa21bb202ac0c500760f8409c83c9035a01f402a831b062e0ebc16e80830306321a041c3c900fa0c5c18d83af05ba1b9c1f081391071015601d83e1035a04a42228055010641a405a88ca825323a48b440b587920cfc03e83e1027202d408bca8b190d02d61ba872f1c2238b46a08349105d020e02a9069018a00ec1f0813902522d9415d808302890156062803b05aa01f40d683e1027204a408c817f05be005c5b282bb016a045c0d78055118e020e16a807d07920f8409c80830926118c42a93b70261020e03e83c907c204e48a98131190e129442a4055888a382c6e48d3b197200e402a806d01ca1ea416289810eca3b543c885310e2e020a162c23d0aea355c236840316b908f62018416835f453c16a8d8f002e4adc11e8b5102d2306425691ab0c8106b61e4803b07c204e40948119018a16bc0d781ad0ba20b1418d8317075e4db416e8dff002e41a40f4929917864e1455842c5858a41a41f68145057607a42b8875f15210b1616a8445002e1d945b280b50576045c31d823d0efe28ec54386c31b9634f46f081e711690aee12a84eb190d095652a86d0847b0b546c787650efe0b4c3618c8715123eac5e0870d1ba1087e5e6912f157d07a65c08aaa818b111401d813d28060a2c1e580c520d2274432481151f1a045c0a485cb1d450526628863b1b9635ec69e81e913d2497c4f741158c9218045ad86d109ca234a062c03b027a005c2eb857f0b021e143d78a2480770f1c01d40ad8bfe349a01dc0ad0076) (q (ReplayFast.packedGroup 6 0x1a1c34d8e431c4e34dc36c8349158505162228e611c96066c34f8790807300c4019800b00d2016c5df80cb088a068c015833f1512431422c801f05be00e4380852d0eaa540c18782bd08ce04e40a289f302264c5a01cc445019602c40ef9317004a044c33881fb08da1a0c71286871a6a09d401c41fb96ce2a746d68bf683bf390488d9208834700c4019800b034601a6862801f005200ac8fb86f70dda1bbc2758069052a0ecc1958a8905ba0c4a034c0b106724db406d867d00d1066e5e88113958231f46d68ba8804b309c38c8c228017002c2398033001647dc01881df0336009402d8374804b11ec2228e610226009426f906b03f637140e684a30c850096012863b1cbd07ee26f8468822747dc02d8445094a044a0efc0310066002c8fb81a380b641a2094c5570ec5044e8fb83751c9613dc2c381131c9e134c2ee92fc8227137c97e400b8016077c25280310066044c25181a3025107de13a868483bf129c00541a3803e00a401586ed0dea1e1437e833901a2036c05880690c86239a0cdc033151105a606889648103051404086811c723dc470a41459c821a0470841399cc239247078f711c39020e35b88fa810337c4703883506e501b633885570ee61d8a005c00b00662a24094400b803e00cc014800b0dda1bf437a836100560ce406f80db0f0a00c406880b100d2239c32186b508d211ac9b686af088a2efc4e083130632277413a941d0106542444387cd0586066c3a0406983c222dc9ba82068017119425f803108ca04e40198a8915ea13ac26585af00161ed4a5a811900d1002e2d7803108ca04e40198a8915ea139c27584cb005200ac261807d007e176c0348119116e1e1400580db02ea222a034c57920d20c2c4df8771048621446304033806200cc08980690c2226742318081262a05a2034c031133a00c4019811300561edc03481a300b641a4252806d0289068e2a9829524d901a6019806902d3129c3974139853a0bea034c0330062044c29d80690dfa068a034c03300561edc00f80290062044c29d84a5094e04c403680691d221e14058831307be22da089c4671339034e6138bbd16762aaa063c575230215ba040cdd5133a018e10a89c2806700cc04080310786018a040c201006100ce0188063133a138402d846515ea137c265870d006626fa036c6051b8a17ec29e8f1c80d30344069873680c7018c54d803100c652d403683c900d2154c02d8f2124e209d42d785d70ba2039c100846b010101a60318a9b0062018ca5a806d00fa17440b486b1059a01a402d844120d237140a24069806204d4a5a86cd144a01a43c290f123d501a60b481b30d620b343958c9c80c7018c14a83c900d20ecca83938927d501a601880690e86018c1e59331018e1ed4a0783c9052a11140369455098e044c1898393112607f44bc4113861a0af474890e307ca41446e2859302265412031c03100d21d0c03681fb03fe00fc11e806305160a741878fbd0aa6016c19f906903ee024e22280931c6e34ec1a38e2880c707fc018806903f61114036823d08d600fc03a874307c204e408c812d07921d3418682bd144a4cc402d8063018e0f940ef423d806201b4100421f8d4253e2100c469133907fe03484c683f700c4034874300da131c01f807b097e11ac076813904ea0a741548fbd010607de99880c6810711143588083035b39347288e591f4e34ea041c2d3010504e6018874307c204b499880c701260c4c1b08d1681db0e241df4093888a2a047268e511a7613ec54140838d12363a034c44500da1c3401882df0b5e2674015802900d20d0c14a87b520f2046423485db08d6313c25e80b50ed60c6c9d983b10f3203b464c86fd02721e1c1ab81fb03fe020c04981ad0066077e2ba8b76835b0c940c484071ac9024e0498cbd032e378a034c06d00d212f4234406980622efc2ed844500da01a40d68029005602d4261855300b646a483481df16fa16b48e38b6e83bf0f7c0ef41ad80d200a42d7844500da00c42ce805b20d22efc234846b097a2df40f481ad07be211c42281df905a05d46648828835b0f8408c857480d301b40348469097a05a60b48393167905a639b8c0f12c901a601485af088a01b40188697177e176c16a93fb0b0e11a4166846b097a03b436a8a250f0a01a413a83df21f233040df85ad045e3ce42ee8169035a211c0d7c38b26ee25620d6cda12256367a0b4d069022e460a034c031177e176c2c380290b5e11141f0831b02322d6474b817502d22dbc03481890aea25aa0b4c011022e1332036c03100da267403e8f7680db01b4018899d0056015ca8387b5052a14dc2e2879902721bf4629872e82730da4100878681df0564008406d80da00c4493899c812f1bac19f406d806226742328af50bb6025c4428031133a00a481184650b0e0b5403684c300f600fc07781390c0a0db47c8413995ea1c3479c82290272004497e413982720b4c97e4139888a2b3c09c8d8e81df1c849cc878d07f501b629b870d0b8a03bc30a84650d62130c01f88d7055201b43ca81179b1e0c9483440ef8e6e1cbc06d84eb1e71025e018899d08ca2bd404b85da801f11140078a811b4e39547248e3f1cba22bc69f4097806226742328af509961c3444d809700225164771896b229225ea04bc415080226fa019c771006501b6222800f1502) (ReplayFast.packedGroup 6 0x225c27643458ce2358c0d2854716050cfe5978b2316150c9657b846d160d040e312843d0d8101e603c8102861b13a40f8430b8bfe5262076c6e7285a0b3c6c1831701fe03b217dc40d21150a5614a8690858711ac161429588ee1224641829485e70b343bf42e7881a2c1a16ec70d278d076630081d902350b6e37c86f31df2504a16cd1a30efd0b56206893285a70df449d8aa512690b363b487671d590b165e285b310cd0b0e5e291cb10cd0af679690c91e2611942a642bb8b9605ac943429d891211dc62e404b9392012c10641138e5a044a02dd457078a0aec17d805b05390aee14e8477120d0a761e283c705361ff400b429b852a104c0058961132a244ca018f6d0eca1e4438681af002e22842018a2d141611b496884cb19b2413214ad225002d0a162368284851717fc2fb428589964b42137cbdf01222aaa132c58d11e909860058ff284ab1bfc46740dd81ba13ba128cfcd1d6e0d9a122d41b1ece1bc2121c2b523d508f653386c51901087e024835c84371c0c5544215837e362a108c00b164908061ff8ba883ff290c5ea86c5179907f600583c905b107ee2b1846e8337066c5f441ad96ee06b45c241f59cea1dfa0f4c6f91df5077e6228c710b62309a0d7c41310e106b62d88b9a834717bc52c8a4f0b62292a0cdc5b117c5065e60b846d17d106567858f1b040d06364e78460831325bc5fc41858d0e1d843388573184506066218c230b6231b20bdc687222219c463e4179865e03920b4c46b24650566130866e8293121c42b40479392011c1064145859e535a09cc1a70ddd04b62d7877e80c7018c01641179e164e342fb411399da00b2005c3c5001503c629e834481df1cb435640e78e262f9a06fc0732305034e22f856481971c8492e40c98c22138c9ca8370816b02ac239893c813302441a740939c6a15b46b7408189065432034c2530c66069c4a4405780ae325c0cb8d5e80af064c0c88ca480734cec8024031887210dc5a3400f80e20c42005c3c70016003c0d88069053a0a540058031001e283c01c8a1f0c1608ec9b1829b04ea111402d8797177e41a404c8117010247ac83083cb037e4ccc05a805705520c3c3aa870d019219942f985ab01250326222906900ae12f425d80c9019653e406989c718f1034e069856b08da19c40a48762819706046ce40c99ae235ac6b9821f1af902d64c7895f131248544b540998062002c305800f0476016c8348069052a283c01c8a1f088a02044ce84a70d620aa402b8959131e2554494408187be01a6018800b0c16003c11d8a0f0f2e0b7c1f09079025a0f248f890b30362457403480c912fe02d40658081013207d4a5e85f708ce119477f40998f2e182c858912722fe3f2c25d85f308d1020602d844520d21e5c305809901ce07a412488590101032e4ce80308103503c08c80cb24a6020423440cb894612ec32286648103116423384f101be14dc16e8081027103268f8812d0c164e640649127013218bc31880e119662102064d399049209444ce8f2f15110266305912717fa03248bf406981e200c2007c3c7001d01566c683e91ba5003e018899d001600c4363802b00aa01a43da833f0062016c8348445001e1cbc1ba8d7f0052032c1c28179030236a2034c03100aa003c09a80cb00b641a41ba85ba80af211c4224055801e002c018899d003e015ca5a813524e2093c02a811720c1015e018800f133a002c305801f00ae026427583c90796239c2ee83df00d205e422c86d5088a078c5df80ef022605144f08195058505160078031133a007c14a8b6b07be0a74005811720c219740d6411786ba02c401f81688227354c6ba81131af227840c682c28227191c32e8d771abe03cc28f8211030a091426b88210fb5015e16a83e10062003c4ce801f07960f24005860b016a015c47384eb297a18bc0fa83450f023f2c10084bb0cdd015e018800f20f20f840348117022616ac83481190486015a08bc9e10af1044e83486dd1bb501a6018899d003e002c3058069013203c6938814481330f7c14a83cb116e2dac8f580b1019e0782007c3c7001d019623986fb09c2540a02bcc292532311a007c00b02f600c4305800f026a093c032400f80622674253800f07c20a743da801f0796002c0bd80310c161aac358839300ae4e742208c6f1b8a11a40f0847323d5015e1f086b105521aac1c98275003e0f2c0bc860b0e562dac5fd852920c232440df80b1019e07842758a250f0219bc2d781ae801f129c355800f006205ec02d906901e1003e35586b107261c34018814302f6002c3958bfb022e026400780570a4216ea02bc44512f1003e018800b0d561cac358839302f60f241e583df022e01ec070821b0132489438681790c16044c25e846900ae1b943c394ab0cb600fc00781590022062436e8a3482b305642dd411787be05ec1e586b10062002c35583930e562fec912870d02f2045c00885ba822f1114266811716dd05ee1e38039801600c40348039028b00c44ce80cb8196002a089c01f16d6138401040cb803e27da034d0470c5a2674233925b113500e609a85cf0b21002e1e3800a8067074c30284eb0bf5002e018899d006600c400580691896002c01c847702f500e601884450066002c034802b067e068c544805b218a032c01c846b08ca118c2398f11028a4c5c08986710d06))) (q (ReplayFast.packedGroup 6 0x14c1e784cc80a7029414b8075090e050402944cd9d8646ba25dc40d21010336033827500e61a2423580730b0204641e686850ce203341ee8c9515c912d603e8304895f182c2f144a78202237a251cdff0e42167412b93e109ba327212bc61104ad12866ac9502892f184405389cc81431bec75086ed2042028465a44958df6138c31786311d42028445180e081e303c437642d389c200b2164c0ab0df618444478a6300be439c103832b065e043c1e0915b2296146a12bc257039e0b4a061c2c9018511ce302937311cd0e9e270847324e5073e0e78127040904c6253813085a747dc87f83370059095e09992e683eb138c94d40d7926217042e18b0280d319ec12b80690d86035c0fa800b01ea125473941f580d2035c35c86c304ae279c99483771376167439084cb09c6297c931821d229212349654069880601a41e3800b12261d9412b82d3092e0e9c0fa4497892e460a169c0690016095c48982d3035e460c2d988bd0eca128473984131e2e1c34389925d147112860d8825685a7175409e8ff680d3095c034821d05a6460c2db900b07f50b4e034821d245a4b2a034c2572652279c034847f1d8901a68c185af2652279c00b8257259616cc1fd806906ee4edc16989ba80d3182437d879719de0ea44528068892f104c41344958df61c843aa93710016275a244c331091211ba248c2810699123623f868a8913270c27c446f866208344e18469815231721d1c331138641f421782eb092d028e27186030df60e8c2fd90a1045e145c05180e1034e1fba22fc7971181116658585b3163110ae05484830a31101e271804487e31c341cdc31d21fd095e33d82570016098c12b839b0d86035c00580f51ce637fc390941f0d590e6e12b806704ea002c489868908d611b49fa81ae86bb186c8b14263880649e212bd409081a005c36a8403111a224413186c30d721df41bb88a90306032c12b426393ce4ca4033827527ee16bc131821d0b6e0fec1ae837703921c3492e840686bb005c06590df1151098e033827513ce4ca405d868884af08741fd861b2492375c76a8651070215041cd410980fa00e2033c109078a019a084c26300cf0424033829506ba095c1f4c40d00e62c4c2258b2886bb0a540338257021210342098a21292e01cc1f38ee916662cdc1a2c7130856295a19fc4cb063a1bca084c109078a098e005829500ce2652084c067052a042412b8103292d095e14a80672615042603382952616103403981091232460a084c40d052a019c2098a2113624c2c08481f9163e4e84405811904723b5c1e68ae282f31bf402585cb0c0243247898263127204ac0bc8c8a82130a54033949680df040c488406780de0f14033406f80de36143dd806704ae04241f3840d15e62bbc57b85b7256d0426033806f0f7636149d0833f00de019c6c287bb2742046412b8073081a2bb457985bd0211095e0378d850f76019c039825707ce3ba42068af715f60b4e389842b1dc5095e0378d8500ce099c03787bb1b0a019c9d08119101608e40fc840d134e2bc476b83cd15b901be03383c505a601bc0338073081a095c22c834506ba16dc43383e7162a16bc54f91d486bb1dec2068073180a0f9c5958b110ace19c48ea846b16f20fc21a2c345164616dc57f434593ca2c0a12bc413081a0b4c037806708b2095c0818a1884af019c16993a104ae0cfe1f4862484af0b4c033806f0ffe174411093a1023208e422c840d00e6095c180834513520cfc0f9916901220ecc1ae445981be019a21ac84d00590b4e03383c5122201bc12c806700e61d948c185af086a105420682fb2102261c25a8935288e214474e870d086e151c827892d10f63ac41698d0b23aa259c27f8d0e886b110c488406f80ce0f1403383cd086a01ba133c2670b8d11561e78d1e886b019c03991830b5e181c1e883cf12722422037c06700e6460c2d7840d082610d4037844380e6460c16a81210602110668e8eb0886b244450a82c5178a32540b583010c2a4fb4511406f87ce01cc8c185af00de05ac0b9944b211a00ec29c861501c23b5416588f080df1034774806f160e2c2c5e38ade80df0c040378b14883b10dc66f40678826019a20bc6ed05371774747406780ce279c1e38f6d002e3b8c386840314560a6c37e86ef07db0c7482640678016019c10e83ed0d861ae43be83771152005c00584030a92461430d80cb07f50fb6206800b00ce08743d68b2325964b3420185490482175c20b837721d616dc1fd83ed080f101c4dd441780fa002c8b483b7075e0ecc4b18a6b0122343c4118fb71e5606e21f8cb0314a22c72033c3f100164b3403385d506ee101c454860725c60b2422e44078d8619c48ea86a508d61254980406780160ddc36187ad2596460c2d9806707f710341fd40678d86002c9668301115245a4033925c87f7100c56643f18016005c1f886b9030622a21f8c0170306002c96689bb1d8a0e3623591d485c719c417190de85af4a0c1e782d682731bdc06d838d02710fb603e8aae87d304ec36043e7859e4b8a1f2c28106a10f0e1ce87dc8757491c2c486a487270e44188411b8c02046a185c7970615099e1338624871f1844666426184c23fa21c5c42711dd0e163dd92aa86e7043c36d436f879e1f421aeca7514da2c8c5374357863a1fda025c9c90096011c00f8857008a) (q (ReplayFast.packedGroup 6 0x6e40de8163136a208c34c858108ea121c3eb843482472f8c5f489db17663d6c5f24121928600b200ac48d0082218c00a800b0cf6048408c8123028e04ec03e85d7049609d4158826b099209842358ffb02f5092e2eb93210d4608a623a88be802b0104431800b0cf6048408c8123028e04ec03e85d7049609d4158826b04c208a4264931b08d600548ac817a84c33a3c54d424b801612ec16386a308ea1a2a097d0df025d051e03e800b1a3e2944163846b062e09d43438671025f0f7459f412387ce28cc02e412180fa175c9d081bd037226d441186991b6e0312066c0cd23aa2b02077cb3101af2c6c82d8aea819b21fca45408797c22532040c2cf01dd014e1b684f880830f14020867b00a60204043812f019a04843e28073081a105448f91830b5e051c06b89350ab2092c235856d0246236c854890b10f5048e30486fb0a22048c26580890bca267c0f9424b922201cc8ea8440828f04840338d8504ea11b434440cda88a45340a3802705620332097c04101be0b54040808701be16bc303812f1dbe019a097c0530cf616141e782b0810f0204020891100a601cc2068415010e0c948c185af08863614097892d02aa105420680410102021c1928073230616bc48884431b0a04bc49686fb03ef0e9c24b8c5c825f244421b8c951dc6185438683a9209e145206bd0c70616236c854887a810f020406f85af246611d424383cf025d0206020808700a60204039840d130e035c2068415123e1f1433d900b00ce361404881f304c20464243845a810f0104039840d01ae021c04040d781ae460a043cceb08ea291a040c2c300830f1433d805303ee0bcc04381f90082173c269860901022f1420684130496287438083a919de156430a82530bca132c40d4041810e07dc2e7816b0081092e04081f7081a104c51384e7093a1372043c081180a19ec02981f705e602045e285bd01bd020633d805303ee0bcc26b8081007705ac2e7803b0ffe092c18882cb01c218cc25480868103135c33d805303ee0bcc1e784d30ffe174441184e509a245a404082b089e305ac9d085d1024e04cc49f802c89a719ec02981f705e605ac03984d30556148403385cf0083093ca0281b70082262a269c0530cf607dc17984d709a6019a26bc1f700e6460c0b585af0b524e842528daa85e7402c76483c504ce019c6cc822883ef0f140fb84d700e60b120fbc40d03ee135c1798ee909e2037a1d5c71307562f9c53842e7881a0b9c53780e70e150bce03984d7025a0bcc0fbc05309ae07dc039867b0a3e14b603e8db708a60b3c1f385d91d8a242c54d93ff077e12ac356826b1c4600d439a451f825a460a26bc81303ed12ee18983170c7a01dc81b83f489371cb487f41f7878a014c0fb849b00e619ec16284bb00ce3ed476244bb80e607dc162849b0cf612eca689183081a13c225dca3307ce53ac762449b878a135a168c607049e04dc60a830483ef0f140fb40c5818a06f20fbc2d104ea07da168c1f700e6014c33d82ab00fa175c66984c883ef218c0334053878a014a066d00b00cd029615782d1195d014e066891100a634740668eb1014a24444d584e710f5029602980cd1222347406682fb00e63ac4052849b024102960668eb1122202940fb438d858e3cd20fbc053201619c403981f680a70334029832585aa037a029c0cd00a60c9430389111466174c28f4053819a01cc02982d52305014e0668eb1071a0c9406689112466014c0ad438d864a19c4039852703ed0c9606682c38976037a066c2c3093a0332161c325058601cc2ec838d1dbe0b161629182871b0c942ec82c310ce01cc33d854f178a181c1c6806709f704dc9d5438d9602161464143258a620b0e06681a587a228cc3eb83e6819b19ec06682c30b9e0c9429481a529a206c403341a5864a1374338867b019a0b0c2e7852900e60e34764852f178a06941c2438d8b9e05ac033852d13150c9606682c31aba033416183250a5a13ea0fbc1f700cd0b0e2a8886705861374039854f178a0e346c34551819a0b0c2a0c5d900fa063489444dd881a104c51142c389ba03342ec85410c12149c16282c3124a3f122a0c86700e6153c5e2923308d6019c13a868889bb0c940668ec508d6149c03984dd23050c960338289019a0c94154c60708b9033603980cd05523b242a08c05245a2f12297c7090592298c29784468a83033428682a9819a0aa42a88540888f4a0c1e784468aa330148058bc50b7a174440582390646194a2a0c0730cf6148403385cb0a510aa606682a90a9a03341548541274115362e889a5101613948b484d189a242322a0c14f05770a5c64142a9a016019c14488010c0208a684c86250a72172c15d921b04524a0c1549404819b0334298cc0510ce16dc06f44d7825a037a066c0cd059a01cc26b40cd90c6204c03382891a3e175c066452d8152120c49e452982d62c040c5c18b190514861c28c0516462f12110c5cf0441147e49c8c828a2b21ec2738eb08a1b4e8409984fb8ba205ac4c544f99de60382278c4591952139e38994a9089e3b8a188c07d09a60f3494187eb06211396005880b00fa134c94188f906211166206845889bb01cc20691d51951135e096877e864b002c033827500e61a143448671081a0c92269c00b27420f4490c412d881a252a052c863001601cc7588767025a) (ReplayFast.packedGroup 6 0x45c4d986230abe3a240fd42538ede214c3888ef50f1e132c30a8623117226ca040c0410016005413c876f059e00f404089b30c46157c92f878f08621c341fa859b0d6908a659d89ab025d07ee2938d8482ef181c11d4117859e181c0ad8117070e1a520adc3d107ea4dac749828a81030b3c303808101b618c408b8daf05150206167817707ea3b94040403d879a00f203dc1df045100f6020800b002a1f5401e82210eda01ec0918719298901ee0208015007a056c0fd800b04421f5401282530dee01ec14189b3052f15643b68cf085070e9c75d8483190501ee020800b002a00f40ad80250faa094c11081fb0eda19c43e98d8508da1a1c13a828300f626cc2ac876280f70db4302897119660c6c189807b05960dc2141c275001600946c2846d023a212c2ba812f05023482129c2210eda214c38994c483f7002c0fd415b879a0a0c020800b002a00f4110900b1b0a056c0918aa513be0a5c61b415b802a002c1418253008200f4110876d0fa61bdc15f89b30c321e3c38692410b92056c91a42bf8b921804789815b9272056a14bcae913650a0e00a800b008207ee0fd87d284f32c6c205897684a701040058015007a077c4298229868a08864c6840b167d07ee07787d50816416c4bb41df90a6062435b840b131900f668e803c82474a041be403d879a00541e78a33007a176c09182cf00ea0c5c02884c8807b28cc1e7803d02470f44016403d8082002c00a82cf00ea00f418c83170c021834307839704ea0a5c09187c506a204be494840b14fd00f61678075090e256c18b4025a18225aa00ac025002a002c020867b028a00ec774803d025e06242a08ec508d651d409281df0d6e4a7462341dfa53a310a097c03d00160054012867b028a0104762846b023d00f60058015004a19ec0a2803b1dd201046118c29161a235446c8c0328fa4c6c38990df23aa0a0c13c8cf1025e00f43c787910ac2158c2a585430c5210ec3cf419782aa1254894418b849e02ac01091290be6081a01dcd5d007506265a286b7167d05160058221034a0f9c762852d1f69047e8ea8b3f00db1a241ed8bba804b0054005802502d60f3c9d087ff0ba213c40a7882309ca13440c59168804b01b400a8041023e0ecc0d2916904ea00940a281df08d606240cb41dfa03631b20a2c14508d611b40fd81898f4e1e0c7e2941b14f105161d9916904ea031c80d8180804b300c60b876f0c361e3c3c9870d004a41f49a1411f80da00540208189023e30ec3b781df028a31b4338812883bf30ec63886730251047e020801500da002c0c481df023e08a414490c31635047e03e846b08da094c38084a114f2506c28885130f0623243a883b7023e3d9a129c04103f508a600582c70ce208a434341df80820054036818907ce28cc0a2827503be11b40fd846b0e0229e425582bf0092320a0fdc19b04a5077e88881df018d06260208c03182e186c3b78793079a4d0a0c2c30115f9051e1e683d11baa02ac28c84e11b560e3a097c7130e8901b6097846b213a01b2066cad30a9901b600a80cd0082051c0fd818518da01b461d4185828e0624020818483f7010460b8c0310d6308a01ec6b70ce21dcc342803d04f233c42b081fa84530a041ed822883131adc1a24185988606048614147808231cc62380e3909e430a066c12f08d6454c1e8812f08d6033400a800b008201f40d28db707ce28cc1cb84531d2e48341df80e3117e16bc0a38185243206244fa8b311876049494c4189859e1a5c020800b05be430c46e8b1b13d2090409286530cae115c6ad85230c4247f20c2c4d523cd051e0208c172186300a097c00b002a051c0208189025e0f3c9d084f102320612163ce650302031a0c4c07d034a36dc1f38b5908a63a5c1df8275093a062400580c70b5e0a240de82c382320f720c4c49d07ce09d403e8db708a6002c58683cd0312501c1ee4189977a300c60b84491842186c21b8e131c7a12dc72b4147802a002c020814703124e8408c83cf09e2002c0c2c54d04ea06120c4c0411852213c02092771689051e00a80411852002c5a2849d109e49da066c015019a069402082c3241206240a3867b058d051e0208197062211b40cd8146862301044358c028587005406681a5001619ec161812f058f4e842e882a8825f49340208181025d0b0e020800b0cf604bc2d7884f27420aa603e88bf13f21512144cb311a5e2c32097c12f249a0aa2097cb4524ee30a2066c0410016005414480cd031248240cb86b705860f3c9d087ff09e2174408c8823025e1394268827522d10b0e0a386b70ce21a141d5828107b62aac114d0dd1561033600a82890082002c03e8229019a0f3c9d087ff09e2046441184e509a2526c0c240cd819a0604926884e845316bc2e880cd819a08a493486b70553308c93b8b3e851319ec02083e7146609d4a75849d117e16bc1148189032e051e129846d028d094e8618be28453031c60b8bdf1852051e1ae8c028277175403e93fd14fa04c412994711a362a6a098c1671305005600a83cf0551005600a81470256175c09883b322d208a43eb4131802a01040a3813b02560b1c0d2813105120f341ba82c2858f0f3c31284a500590b0e628855a851301f468f817b8512205a098c5d700fa1bf40bd847502621312125c27301c905ee09d8c82828f005443185d700fa))))) (q (q (q (ReplayFast.packedGroup 6 0x188c1e6812880db0c0402985d900de010400a886500f241dc0ef83850c121c240368f230f2e1c6c587406d824a0054020806d07ba11ac13f8e9b01120d140f98a650472114424e866d268a1854767407980de014c30383010bb200541339345017a2adc03c83dd22c21a2203cc041002a2194180827504fe0f345219377086e16640df8179154501be020801510ca014c180867b0556318c17f806f0f2e17644858967070a02441a88397089e233c3aa80791a261e145f7866480df010400a82ff18c619ec155886500a60c0479183bb04ca0d441c286090bb237f41898a5b0d8a1cf476f907700de1274527406f824a1dbc6c087910f1e2a8c228861503da19940df850280bf09fc1ed8a4b050e2912029c0410602017c029801514521aec59f849d079a03ba029c3cd002a01bc02f8301008219ec1ae816b1d92028c2048a4b148610dc0818703083e0c742e8849d0a52111c53283651dca0a5c1d680531545040e00a8041148610dc63182ff225e2adc37b82cb082a0f74532876d1575029637b84b080df0f34204867b002a0c0402f835d0146010409c8865180a01bc3818a43048210dc8268457063a0e5c620836502060074052406f881201ba09cc67b002a0c0402f835d0146032c081c103101626d478d82d6825319ec98e81fe81831bdc391875080df01bc4cc40a3893a296a037ca1114860304533405f879a01bc00a8129057e0c0402080a31d92017c55b80d78ce6451c8c5827508d61b8ca48405f802a0104094806f0602028c7648b0d057e017c09c818505c5028e020812901dd01be1e68015180a010409489b9048228a4575843700de2adc8a382f508ad01be0208015180a04a406b8aeb13720afc02f806f161a34b459380a32922032c08f406f80820054602812900de035a094c2bf060204a40a383cd002a2adc3398041032a4d14764907700da077c8a3846b070a09d43714195808200541648c04828f0f340948015057e017c180804106ba3b2409c838503be41da09cc0ab0c22028c0a38ee5027206520a3c70325060f3c1e881471e0e0e3c2ce813319150d7600a8c0500824d14164c40906e104a61e68015180a0104432805f057e1c0c0948ab7228e09d413f83db1486494452e904c8253010400a805f057e04a438182c882533014432827f07b6290c1208437258e04a20bcd3d1282218540bc8ecf26890afe00a805f00820d745148a7f04fa0e6415f83a7011e1a141a68671063a37fc59f43a784fa0e645758437228e0df437b868519be0d321aec3cd002a010417f835d13b22ada1b8d05b14850d7602f86f70082005463182c9883a1a1215fca7f166226e48a3868506fa1d843388b3f0b3a37fc39084cb063a45e496e82be858f308c0928a0280bf0c04020835d06e22d1459883ab00be2c34020801514520c040bb81fb167e127458d405f874e00540208a13168a2cc421a874b058e151c13a8afd00be298c164911e886b284c5a28b310e96151c9528afc875701041b883ab077f0f3457543a7808200541d38b44875701041b88b311372090400a8a131ad10e9e33d83aa86e300541b8835d00820e9c20483be883b102420aca430823107482643bf949601b4235846d10fa29121b8c301074e005460280411e460dc413f9077068a07ec532849d26890e9e00a8c0500823c8c1ae867b074e0eae60287991e520e140e4880f1a061c341cb8ab710921bf41988c40874f102418080150082290c1a2905b14ca1fd49a2437187ba41dc204812513310d76020867b002a0aac1898b45145229fc1ce832584fa0eec7004313808219ec00a83118556318c1dd82651c010c0600a891085c7032c59f42cb9bfe0d84a6b42c78d1211ac43e9490857f2bf410b8b268517243c2058a08850710444974229922a102c50b416982d223f4205899283f716c486141df88da01b20c8d24903224a620bbc6c50eda1c4c17140c98df603220b9c4110812247a0b4c41102b7102447f4149838a2c9a094c6fd07ba09d4743836a822f183c0a08a7b207902060a0814880f719cc01ec76f0251005604080410016005401e807b022e048c0ad8221061626cc2e687190eda2a943c789371b09056e68e8080822f00f4040807b0dee173491c88cf0e4605cc659407b8082002c00a88531a3a01ea040c0410016005408b815b04f20204012803d02ee048c4d5897f02d204bc13c822102461c643b985ff256a3bd43c78321099618543ea8899224e26dc2fc41778082005401e815b022e0f3400587d50dee09e4110877324721c34a6241699366002c31185571d12361452f870d1b01056e020800b002a0204012803d10a6045c11081df02b6048c38792f723163bd4180812f08d6132c2388d8482b701040058015022e077c110885304f2020401287131b0226cc926830108d63af46c241178082002c00a82790ede0b3c01e86ad0e1a07ec16786ad0e1a1e44218815a810300f400a800b008202040b48123022e05dc1148253879a1f52114c015001601041108719045105dea2282cf07a2306a0b4c03d02ee045e01e80810b8e11ac00a800b0082214c08b924d0441045e68e8081879a00f400a80410102002c13c8221022e05a20fdcbf5136505a6005812304a61c6411487d4822f002c303823b0442214c0b4924c81030054020800b04f200f4040812304a6) (q (ReplayFast.packedGroup 6 0x3d9c05680cd1b0a040c8c48bb117de08cc9c84103849232840d39373024642fc4d940cd8dfe52dc240928e815b33fc066401381e23afc08f817f05be0f8c0568419100a01e40788b45167e2c6c3b98a7f115a22c438987a315fa1e443c788830876152c00940ad823e041403c80f10bb201f40568c470ede040c305824f07fa327c3c086f90cd20dd485741039852311c2ab8d89025d02b603c80f1023e041403e85d902a602b41638c430272308a056c7a30bb202b45588c0317c627a498d87130f1e024408186152106067442c40ad8ede1e8c09d85570bb21c4c0818d810f1e1e444f78615086e17fc33289d30f0202b464f414589fe07ca09dcaab13c62f7c13783a10e260d443c883db08a207ca09cc557025f15cc23584c8825b10dc1e68bd08253114491840cd9b0a04bc3e2814b023a033208fc27904421dcc42987130f2210dc129410581e2532c03c40f180f200540788b391d3e4412078c01500f204140788b39220a051400a8c3f18ee1dcc88294d118f61c4c596878e820b01e400a8b39187e27f488285d901e2307c2ab8103824a2a7c2b940f1802a01e459c91050bb204ec63d80f107ce28cc02e93aa81e330fc63b87730e261e3c30a86231536315ca0d88b8819b024400087e512c63e3418d40b3816624a203cc079019a244400a87cf0a6203be2e882f90529033603c80150f7a0ba403c80cd122200543de80ed070a174417c8c0504ca1f2c2a38749093a48941ba40b392be052c08e80b304322432076c4810e0a174417c8692819b01e400a87bd05d201e43e58c05019a41dc077838501da151c9a285b1270d03be00a8cff0f7903b60fd8b1a819b01e40468265002a1ef44888485093e03346e3838518560d42020c7e505820102071c27525d903362eb945280f3005407180cd00f20ba49864079819a038c076807905f60f3c0b587ff0ba213c44da8e9722d216a425280ee80f3038c07680cd05f6245c75f8073025a01e43bf40ed819a038c00a930c819b033417480e30eca03340398ebf0efe47fc2d7909505cd03360718015292e03b41e7816b05e6174427880cc81db00543b28073081a09dc58940e3802a038c63482e901c62ae400a8c6901da34746558c6d06ea31c407886751a0d03b6071801518d203b46398c3b18e21c443b78791086e03c61e68bc881db1be41b740e381c603b437f8c9f003600a464140ed81da005459c910500fa1ffc1e7816b0ba213c4569882322d2134418b40ed802a03b459c80e30dfe327c0828b1b0e760b7c1f180f102fe058c20c880510123d143e388370862113c47086d32722366a078cb1b002a2ce48e689410b7212140c8802481db038c1748015187e441430d876f218607ec3c985af183e421445f8a9b08c6121c62e40e381e2038c68e8b3f168a29fc00a8b39074203b2078c0e31a3a038c07887ff079e05ac2e893a109e226d474b91690b5212941e884d481e3038c0788cab10a604bc11081230566094a078c01518f603c400a849d220903c600a8c7718261c4c07885d106461e3a078c015220903b638987490a8e2bf424094b70b3e09d41be835315f245da071c0ed020603c407680e3188e2ac4621876d0e261e443c78883086e1854628854717862f8c38286031a4e327a071c0ed0206245c861818110d6038a081c0ed04f2214c4358ebf044103c61f38a3301df0f4433540ed802a30fc00a861b0ede1e4c1e6908481af1bfc202848f08f600b205ed4cf0b960be204bc0972691023617f8a7e80f31da43b38c3480db03b4167829f195d017e35f805e80d705cc145405f873a238a00ac3c50029014e37e84eb01e211ca020d45b037900560298301002a010433d805f00da53448728b4500f2028c27d94910d12035c13a837d00d60c74198904d15d501e651494d1142619ec87282ab064a29fa036c30100a61764020801500be28a44dc806d00f229fc38181a9161a023417e86bb121648e459f83850e42485455b408d8082017c4dc801500a601b451483010bb201e453f870303522c3404694912316047c0c1837c811b1764485407984fa0e641a8890b15f901b6020805f1372005451483010cf643945a28a1302ee2cfc24e8b1b00da01e45938455161a155c3a3870d0e220df437e907d0dda085c57584cb070a524421b84570a0a07ac14340798b320efa036c04100be00545148b45142619ec87289b914fe09f41a88afd17ce4c443868b0906f9017e0298301002a010433d806d049e182c2ec94d11e4601e452d86c5093a4d143b7808d10c6028c83b83850aae0a1c02f81191576485404f81b7047a059c37e872d20fa1052046c76f29a23c8c362887710e6093c0f1864702fe19ec1558c6305fe0eec1328dcf08a202f41c2879309221e44314862706f60d4c04687d8817b53441dd8c6304ca3c8c1278dcf08a237e42ec91291bfa08d439e8d811c062a8c0cb8f3c80f30054020805300da0c0403c886320ee028c0ef838481471764305824f0156439c0c58207024e44a411783cd03c101e600a804100a60c04a68867b062101be95282d080db014c18080150082219403785d900da1e5c381890b253e0e1455181a920ee0494236924a80db01b41808041002a219433d8a5b093a4d1403c9077024a155c2b9868107b901e600a830100da19ec52d849d268a1dbc02084551546) (ReplayFast.packedGroup 6 0x5f42e881bc82eb320c0ba415ba9c606cc6418c91002233dc0ad88fc82e71bfc932875102e61e0c29a85f682e713bc2cf86ef00a205c662e911482d717b48ae4167920a375c48141458dfe1e5c3a88537239a4a848d341438bfe17cc25391268273066c5ef4131a03e478a05ec0130a5502966f3868c8103052c00980a500161c842ce8183017a0204251814e81031aac2338e8f0102317205ec7211bfe02f409886b309721d5488a831682634ae41b040bd8016361c0a740a590c6244a051c797078e04e204bc01300d1003604b81310086014400f826b001a1e5c19d84c90b2a1bdc2e680a2801b025c098804d00a240f400640a39dee130a006c0970262059c0068783085a0ad2006c14502ce025c098804d0092029400680a2814b059c04b816b0146002c0a280970262059c0a1859d017a4f84021873106320edc9948247014905ae1e68166817b025c098804d0092059c0a293e10179003637b800d0406072c3ad83b7014902f64fd86f7002602f41e392cb09ea08742ac86190bca48dc26581bf04064fc464e416784d60ce488a88cc82c703d43bf40978dfe42cc0a2859f04d60a7488a80970ea9054e70a82ef196d053e00992cc8297004c00b4147802626ea0a2c08f26c5050e37b94f0827309ac19c911526c61c9437b8752826309ac158800b055904be271941120420c742169411037e10945ab412da4b20fc41a641238d0e047e1f682ec82071c4455087950bc24dda05ec0bd123903be0778b770c1e050c2c1846b20f209d488840efa42a11b40058a3f05fa462a041c70f010503a60df9376819b0a0413e8adb001628fa062c281203502f600592cc815b12b419340a3878e0aaa046c3ff080223f203cc42921f501ce83685d121e101b606d806c80c32074030406d819e0f02009c3c5002500ee434868c802b1caca094013802601b403980150f9e01cc01d401d9026347c00e826d049501ce009945500e6005403c871f079e17449d082a90c4a1294351407980e6005438f83cf09e20054039871f079e11e400993a1029e0aec2a64073802601cc4d580790026023414c8294811b01e400a83e880f301cc00989ab0026515400a80130e3e06940398015002631a461f871f00f207ec046407987660e3403e801518ee31a4381848d10c6175c68f8bf113fa03141c18c570482046455289731dae31e41988bcc80e7004ca2a801500f2004c05680a3011a02f43998073034a033444e80150e66033438980bd0ede02345f88b390f22113c22885410e9227f407481250289028e056860700f2004c03e817b08b902369838c1e80e701e40098015015a02f4762846b08fe028c0748073011903a659c89fd183e037e092929c815b01e400a8013034a033400a80bd015a21ac39940cd966631da05ecd95187d02b69868c6880f3004ca2a80150e3d01b6383836e80270054009806d015a01e407787ce80f301e40568e9f00d902b600980ad00da01e403982c5002a1f3c2ec848521a902b60368079015a176403e8ee91b6e04c4a3883b7146102b603680790bb201f405e80ad049e06d407440ad802601b403c80bd1d7e02b42ec807d026201cc06685ff1536063423085330be90336a6585d9059a1dfc22c8041052a0a3403e8e2305ce16cc066872f1592236c38887471c66353c1a38a951f722a9455640cd8bb21be413084fd153502f6056806d00f2004c03980151b2a1da405e84b5162e4c1a05ec013002a1ecc0338275002a004c6c98ed3194e3542056c06d00f2004c03980150f463654762846b08fe023698385b305b101b60098079002a525c056860b017a01b43cb86ff119e1734757923880db004c4888015292e02f40368eb1011a01cc073887a817b004c3b28015292e01cc03c80bd0efd02b6009808d002a525c03c87c5015a3614033827506a20e5c066825510f50336009808d015a36143e2806704ea329a05ed4cb05a902b605680df002502b60098015292e244403c85af28a602b416a408d881a4c7a009c0bd019a004c03c808d1222173c0fc816b05f2093c7649381036e41dc2ac8119115615ca046c0bd019a004c03c810329a2093c046934704ca047c1f582751dc230c41a98089049e12bc26a800c823f53443b787cb165a1e4c923812c820b182c09b848b01ed040e009891081db08a42048282817b004c48880bd093a01e400980cd122203b43cb86ff04aa047c0a340ed817a004c03c80cd1b8e0234132810301da0e141f5827506a1040e009808d04ca0eec6e3823901da0e14160809106a207cc1ed8a2905fa34ca076ccff019902f603c8013019a244408285cf05f21b9c00980cd00f22444082816b017a173c13287cb01da040c3f64105802601e4066891102461e5c0468105025d048e0098079019a24440918139028f1bfc3368255253e04ee7ae93650c8904e6046812f84ca0eec98d8dc719fe0e1404885d90cda010430a90931a09048e06680790026041437f8255023f3d7c763410584ca1f2c67f8103811a08e46e3838501220d440f983db14522cfc17e834481e32fbc69c8bb0819b004c01dc0150f79004e078801300da004c03c80f1299632ac01d8123044202b46c2818f154a26ca056c5cd02e1009663f8c6117f22a94640401381e23afc07880130dfe01e43cb81051dd2327c46788c5247209e401280290aae))) (q (ReplayFast.packedGroup 6 0x3a011c0351d79003e07b80ef0f2e05b401a86030e02008c04e881b0c0600d4011809d01de0f1c26d8043021a07c400f837f0186005c30a80d701fa1db41d78793086210bc760800f0179027604e931281af4e64061cd2301c1010e02480430f15008e01a80f7025a008a01ac0c3006a10b4a0840c38c0603dc0978115001603bc3cb816d07aa035c38091d9103603ec3aa80c3235104be241812d89be3172066c0cd1745048e0d980bc81ef1c046de40ef81ee1c0407780a91056317207bc7010c061e1c07b811f876604561e3810c81ef0f5426f870101ee09b43eb802d0542043207bc36b11da02a4196802c81df1c048ec40e980262b6c0748ba3078e004c5ab90690026515c54983c9225e2eb437c904d063a1bbc38687912236351435380fc81d3004c56d8a3f030e255c07b8a930316004c07489cb083641a408a8baf0d8a047c5b3870917ae2ddc077814f173611ac66d86091f8a146c5d680a90c95047e00983a50d8a1d2c2a3874717361c443648bad16ee1bf408f4115802603a44e5841b0e06048c5b3811f16ee04f4a0182a10796321c9bb8115038a2e4208fc013083641a4236814f05fa1a1c90a811f1759048e20d801320d203a44e58bd716ee03bc0d88b9a81df004c1208d2d172204bc5d6845706060bda074c013026a0f1c5ab812d01de184405580e9041103be00983c716ae49c413a8b6701de2eb4834817502462ddc2358af4825b1c2437e8b6701de2eb207bc013147e0d0c07b8baf26221b145d6812d13962c940c48b76825b4c445d686c5073a03341e1812d16cd0636938824f0c160fbc7f940f7802628fc07b86bb060603f400980cd069a0c746ff8bad0642062e1e38b5681ef004c0668a3f12ae062c4e5818d16ee04f41e390690732115c344824108d603dc5cd418d802603340c68b9b031e437c07e418f8f2e004c2ca945f1759063600980cd118603cc8a38685170a2eb433880cb01f9062e00980cd068649c48a38685175a19c405980fc83130e7406692590d120d34386846d063a43fc5b3418782fe02f20c2c00b0303004c546416f825e2e42083c72d20f903ce3b7861b0aae16c49249299270e1e3c3c9821301e614941c081070b2d053e344868304ea457a061c7e50632030c18d40bd817a053a064c01306ed018e0b784e30df6476401080c9014e018c199803480e7524c039417b80262db41fb83ff1606002c524417992960a220bbc3df243105d6236812282cf074c0b3417380264b2c00581ae82e34cac016416f83a250420b6c1f5011d040e21b810282d736245a24169803e2d8a07bc60701ed059e539909e82c30d2c16d859e82bf133c550414b8ebe214207ec013137603f40058a64828b004c55e41318c32452416e878e81fb004c10040b3801a37fa03fc0131329013e3cb86650f0a1d6c03f80b300161e5c57383a92422131c264901d08c6013ca2b849280ff04c4059800b0f2e19943c2866701fa0514021911300fe0f141e394d50b4e11148348f5f01c214ec03088bc828b199c059800b1f0e0f82098c7970cca04c405980130c16051205ec00b01790516034800b04aa2652098d21107521e5c332860b00ce02cc00585ff203a057c09888191ff6052a098c4bf1d1e0d7c1e2801681db004c96540b9939604945bb406180c22b5a059c14f29aa02cc9088389021a1f2454d40b38f2e1c72046c0132615021600983fb245e2c6a039c189167101ae042901880b700343734057a85e015c63a8c6314fd015e5308c75157d015658084ec80770a8c02d403180261112008c6ff24ca004427984ed0b3e489429b805105b605c43aa40118dfe499400887550a6e13bc3478721006209a4009879c8063004437f9265002600c49668edb113d00c637f868f239a014464340118dfe49940a28031110a17c43738011239a01446418ee700764dbc6ff8d27017100ee27785370965004637380310be2051444286ff24ca00449b981d30cd6445401d936509de0bac377403b854a0a4401640118dce00441d982a3021900466a386e7006217c437f926500d601cc02a803b002204c201dc6ff24ca004401d405583aa19ac7ae4011a0a6076c0a880108077167c26184ef061e4d92008d115028a1bfc0088c3105d64314187941304b600ec64880170165004688a8145226609d41cb86ff24ca002c9b284ef11ee4dc40c38ec700763244046801101da015c4cb805481db25141a8892080e7414c89983f480d7351c3738275006217c40a28885072e1bfc9328d2703ae2d0c335921903e20c342cf93710f7e014476380730dfe00ec076816906a201aa039c175037a004c039415b8026279a086c013113d00c637f80310d1d015e41982f1060e32b2018c1730e9e1bfc932853709de165489991bf028a05ac38691cd00a2317410f8275072e056ca2a866b061e32cc02b9391021a2a043f38351006104363c4823680af05b4112810d02de0584a0d817719ee015c0b341778fce0044a698b5103ca3424642823f0326162a0adc1730e9e1bfc932853709de165489991bf239a014462e9115043e056c1ac82a3185a30cc0b68225021a058412881770fce21747b6417799ee05a20adc1730e9e1bfc9329449237e0e2410f91cd00a231741dc8ec71eba03fc0ad8c87186102363f38b6f011a24020adc0511686538c0ad81750026) (q (ReplayFast.packedGroup 6 0x19462e417d87b202f41278013032208643cb9069019217640fc80ed02fa046410d81d1031e295c925847d028d086e00980bd0bb200e40c841d18c5a199a0bec24f0c161644102851d036e07445ca817c83f34dec0fc4039849e01f401c93e8821318d40844219895e02f2109c0bd002601f4802408d91da0cac10d407f80fe002c046421183d60212105cd870179080e07b8ede8403180c0c7418d8016003403480bd147a06320d4c035001606a20ffc71106f907f603780bc83f304dc2c8418f83f2063a0fdc125187907e600581f90026002c0b189ec83f3058c52941f5849e07962e7866683c711b434341dd8d6e07920edcbd50e222f4a0adc5391535015e0ad8056839b0cac9b88fd4808710dc30c85e503aa132c386841f0dda010a0dcd457033106be14f829483570ad4158416f993a02f209cc16f1759021e0438138834b2f341408aea8343081c79f820a82c301f41fe405b80b605820cec22718190046222801126ad0666a2a810c832b0f541ac405d9a4a017434740f3801603b2011c02301e5062e01187c282eb151c44192250e1a09d40ba417b8e221bbc1be4165854237aa02ccabd00b1058e1ff840905be104c0744153890a04fe9fa80bc8227281c3888a0481eb11ac7e240ef84b23432019c6ff0032023c01980ef18b9032e1a792550dc1024e57e88e51371008e0098093004610342098891001621ba049c4030047024c1fb88b10016008c43b40b380263032029c6fd03a20734015811300a5029e00e817a8127004c461408180160322006c081012603b40a185bd02b602f4053846b001a06ac84e8084801b004c0348093010203b4053846d032a11ac00b815b017a050c00686b90d86051c06491530332128c04280ab15023d12053c0930026020407681430b7a005c05386b90d86051c06480cb23960212053c093010203b4916814281270204009876500d202f4006800b078e49c40d284450796024c2d781af0b7a542405387930c2a30642d281fd094a0b9409f858f02a62832049c00b0166066c3b280f501261dfa07ac0130016005c33d80cb02c502ce040800b034a155c2b780a7802601a41e483cb0016005c235846d014e06a2040c01300d22efc0098069017a3b2404040938d86062a006c00d0686004c05e80691d920844040c1430126004c03486b90d86051c04080c88127112c042400d82ca0d0c07a800b002602f40498197002e49c4059800c81eb03d40a180ed02ef07ec04240f5802603d4049c1770d8601a41a1867b017a1d943bf819d00160f1c938813507760694222950919860e84049419d828647fc07640f5802e032c006c0bd002e1bdc03483430cf6067400583c724e203d40068275002e4fdc342950905d906760a180ed033a16f495b41778192002c0c540a78c221beca81851b014e0b4a0b2c1e3012d05263808756811b02340bb8b38817f3b2405e406782922baa00ec0bd003a1a2c00e93f5021900961d9810c803b402c23a8025003a1804033857b087a17240168165036e11d421e900b004a00743008067005a059430386fd1d92208c8d386ed0fe251a2033c6fd00cd007623a80bf004a1bf423a8ec920160cbc00e81dc80cf0cbc0ee402588ea10f46438c5d0b9206847d78ec903b6402c0fa81b900ce10f42d382730c2a039438180fd248e00920d0cec9201607d40dc843d04e609c40728785180e068418b810c83eb11d405f81b908ea10f4764900b0f0a03940fc87851eae0d04068850e837311d421e85c904da00b4351816503ea06e20fcc43d18b9077637787fb0de5006e00d8051135a40f40ee41f5897212f42d441ed8ce21aec40f41eb8016066a0f2c6c301f907864e18c5c83bf03dc26641db9dbe0af20eac6190f2906d60c58a688367004c2a441af802639d2011c409004503fe07f897c814b029434741a98026098a0d2c013035d067600988a88337004c45e4197802625820cac0132811064e0098d4882ef004c75a4111822205da0c8c0131e8d01e61168078800f1cac003418f802613d20c5c0131ce50626235845a82eb504c18e8e7082db132c421414fa5ba0cfc96841438026087209dc0c907b2002c0118a68825f004c5a6813b15c2050c097413b8016004c09d414380162b841fb8b4c82772d341ff8a40825f0fe4520412d849e02f2066c0cd152503fe0078b7081ef175c05e40f1a6e2332a021c6d906f9006602180190bfe2c3c05e40efa6d21a3a06bc6070baa19a200cc0190086030e33680bc8033010c00c86ff0f2e030c005923904aa231429e83890e721b9c8e68cb106120c3c23b923f01ae08d411980f118ba005c8348b6f01de3e044a040ef8bb200e2061c0c328ae0432061c0c30276095206bcbfd1761030e37f879700323c3431a86ff0f2e2ec43ad80ff1e11028e38c837c813b02e456d40438086176405e40438dfe1e5c19e86ff0f2e013c3a8403580261eb200cc34b00320952011c3ff01d1006637f801924724734430881880331bfc37986af0e4648941aa80191966028c4d74019a44a1bfc379835526e2033c1dc859d00323ba405e4019804600d412a80190d5e011439189af1966203405e40198dfe09549b880190bfe4df44b8814280331e5c060801909d900d69128255239a0c2c88a82da80471bfc1e3922505464d5c91c91cd06162062007c023079a) (ReplayFast.packedGroup 6 0x246c116821f154d09c6386907d005109be3b680fc84db066403f42678c2a1864850818e84b3027c0fc8dad04b9028e2a38220801f1bf4198935d008a132c2f581bf085e0f34218917b03e9002604f819500fe19cc13380db00120c7495a80a301fa003c0c79141044206c4101814303d2090486586191a4205e486d849d03e9003e133819500fe027c381800f2542096400181e9242a09d4135d2af0219002603f80db0ce61c0c012842f037e0f340fa87710872436c3b18615001209ac0c788b9001e4a84028814304ea4aec83a426b90a215640a1819f03d1099e133929b031e1c0c8598143079a09a65e581f484cf027c0ca807f0ce6132c07f8467186e2c8407e426583f2519c12ec01303e9087e21b927503f205161e681f481f70b4405e40e1843e083437e816720b233ec07d825d0662225c9b880e103ae35b40a2842e843f059c37e873b06620114275821f12e63f5404d8c5c843f087c37e8331008a073427587990f0e17c421783d5079a3bf4668426387b203b2130c0130449096612c825b84a2088212cc3d9006909460058120844f036c005819684170fdc0d941ff848207fa0ecc163029d042e1fb822481eb01c409340b3a2d202f203cc1630169016600c8064806308841408a82804b00c401280b300ab0f1c0014031804a007400980b3004a080c55e8efd00b200c40258167008a0154276404ba59e012a02acefd003e119410580ae8063009455e810b040620fc10683c7076610a47fd93d103720152012c10b0e060f1c018802506c900c60858431006237fc07e876d0f221c3483e403180620f1c13a809f032a014603f8035242a03b2018c3c7001e00c4028807919c5014600780b303b2027c0ca807f0ce6089c13a8051076623243aa8783243a1a1c0f880f480a306549148b0104da03fc01680a900a2144a113c10b004a3f1a0ecc46f0216270c01883cd07aa044487f88971dfa163c1ca8145a04e048a085c3c7004a042a090c163028d047e0b181ba82170cc404f819500fe19cc18e8145013d03e61fb80a08167047c085404f8e4e1d42018c227016600c402782270e06048412d80f9084e0d9a0a2c7b90dbd048694680bd028a3272027c7970e06331432c8661009e1d5a08dc16300dd000e0a1809f033201fc09b8203003a19cc07b82510c02027c8648f1312720464235847503b2046c8888121037e2ed4001425184a208440c7809f0abe3e8c3bb83cd044907461fb817c826f218c05e409f802607440b183f7013e002c1be4003800604da084c00302110196001806480e3000c03841db8006076a09cc0030271069600181a4835b000c0d640938006024a04ec0030139044e001811280cf000c03340cd8006033209dc003027503a600180e88173000c05c416b800605aa07ec00301f90956001934084a7000ca48425180063142127c00304c90476001811c82bb000c0ae424d800641a2125c003114d092600188ac848f000c20c423f8006300a11ec003188d08de0018b84846b000c5e1422f800630ea116c003163508a60018bde844b000c5b3422180062bf210ec00317c5086e0018bf88433000c5f442138006276a0ffc003134507e60018aea83eb000c56d41e980062c320e8c0031759072e0018b768377000c52c41b780062b120d7c003157106a60018c728343000c5cd418d80062eca0bec00316ad05ce0018a9282e3000c5d7416d8006274a0a7c0031485051e0018a448267000c5584127800629fa078c0031421036e00189b8816b000c51440a1800628fa04fc00314cd023600189e880fb000c4e5406f8006292a034c0031851014e0aa8cf500fd00ee67e846b03f500e60018bad0e222eba014c1ff0191005e37e91bf0c0a25c41b68c2d0119003606880db066a126a001c013002e000c03f80290b3e11ac37c880303520a5413a800d029e00ec20181b2801b00a400680388053004c001807f002e0a5415380530052321a029c29303d100ee0098017000601fc14a86f90a7e02f4009800300fe127c0b9800d002e1be408688030b3e327c0d78405035211ac23b81270022032422681430b7a02540c7860502da05c2006c013002e000c03f803b1f7e0432001c003002602f4006801700d2176403783c7026a014c1f0406f8026000c034800d017a534412785d90cf60434064807d176e1b0c1fe8305026605cc037854f05520212037c0b50fae093c0378a62812f1bf41b280f106d101be0558611040e1c2433680b51d422d8c1bf86eb1091018e2fa818e80b74f440c7403980264c12001c097001a058c05e824f00de53440b980810d86000c0d4846d0d121a0c13a876124e20a1c632810c800702f4009824f0bb2005c305805b0cf60634086866d00fa00e40dd83fd00c620342d1824d0342028400184c080b702f404b800d078e04342ec803e80a7182c127809f13360a8411d8c8700a61642008d225002200ce019805a810302040da4137a91a26e2084cbaf175a286c5b34065817a17641ec80bd00ca064430591ef0192093c8948615248e051c08493b704250426894824f0026042203bc75d0d0d01c60098a9680cb05f405e807f0bb20f640c8803f80260194305824f20c208140db81bd039643c403b8071007e05540f08257196a07d2032c01300ca063c961803880cb04dc076813302321564143803502aa)))) (q (q (ReplayFast.packedGroup 6 0x10bc1e3832906b60f541038209048e063c8228535003e32747d9801d0299029e0348021084e027c0708149079a091c0c784cb23c605ac3ac8c3707221ad407e4069804203840a48331117610bc0128798804300840538069066210bc218802520fa06a438681d480d305ec010819500fe027c0348025078e0f340048109099e042a084c673031501a604f80a700d20f340b84069832a01fc339877100d1029e39d81a50042065403f80a7013e1c440848219099e3bd2084c09f0e22065403f92f90c321cec2178431079a1e4c3b88108814f008437e8331085e4d741e383cd086200240ea8d48804300841e3800880432fb4010819500fe004c053809f0ce605a40d2c799093105a604f861902121dc487080698ec64bac2ac823d003a01a2053c1bf20fa1c3496c4021837e0084053821904c210e481d925f02d1029e053809f078e41f41e680090e1a4b646a440a7899e17a442f91bb014e08ba0c5c31f085d05ee24c80210f3105ae56c842e82d3087400e822881ff0524070826480430f1c01286110746513401080ff07aa05a20a2c88f14c64de4671411d8d5e027a06bc21b0062216a061c7130369025e13a94b70199024e0b980910449022e76681f4811301f4207817c80d7238c06440638e22086a028c00b0cee0a3c19780968087020c031403d80fe19cc343912f034900a6041857e802f04c48a4876d0996167407e40058012049c06d8017000a024c01e80c907420d3c18e811d275208e400980bd03ea032411092750e1a00a40bd94130dea1e0403f84cb01ae094c968403d8086047401e4043802e08e4061403d88ae004c1cb81f50f7249d2002c017000a03241de8239002607d421c927508ae1c341cb8050800b002409383a10e7601ac0df80db049200140e0803d00521c5438b86fb26ba0c741a781e701164ea40c58439030e201c02140058e76049c0698005028a0962035c06b01120974002d2750e1a00a410b80048113005c03580c9011208e405e816b03d21754333416b802e01ac0648089047202f491b862303ca08b2044c00902d501ae0d8801781b6050c120806b03f2005c0e18bb50232058c83a808903e6020413390cb207616bc7fb81e884cf1c041008517042e07c20f9c14301b60024120816b82d6049a0e1c0db028600240938a770441034e100821704c9005e0df801701a60626100818e81a7034c0a1416ba752047600980ef887207d2069c6190133436c12e40178012049c06d81430482058c05a81bf0442024c0f980d3002e0c7496e809904ea0e5c30c90cb0b5e259c8b480ee81a7016c08e80d3043e132c282846b2139034e0a1822d02f2492200bc22101b6050c0b180b501a608b430b8d4d0abe3a2400b85af02f202f41be8081117e1bdc6ff8475048a2a6a069c0db02860904004809303e60464110816301a607a48a480db02860904004809303e6047408c822102c602d426785e106fa005c0b58dff274207d421c855481a7036c06984cb099e17841be80171ff60202069c1890a0901ae06d81430482002409382490836058c21b905b2752115c00980c9073e07d43b88e7f1d9a49d479d8dad063a09541a387f30c3e1884386806b037e070c37b8267082207cca0982210ec601fc8c08619043e132c06992d084e70f5c06a426b8bba19020c7c5f7031d09962fc818e848f17ec0c7421f8bfa063a10bc4e3031d075e274818e83a7075c0c741cd89d6063a0e3c4df031d060e2f8818e82cf18bc0c7414b8c5a063a0a4c1d3031d0386302818e810718040c740678bfe063a026c6fd0399006e026801a80a31e5c0a4404382c6091a00bc24127a5003e07b857c8013003c064803d0e1a005c83e8008802f01440cc800f01921c0c0fc80670286010c0c78217086e01fc3c982670c361044116801d04a61a1c13a801704d5010e21b804280cf014400780c903f210dc01e870d0e0647c406d8083045a007495081e9031e019c2ac842306ae17aa041c1f9001e03240cc8051086e01fc3b7925f0f26063c30a845f010603f44d593fd016a094c4364083801e060c064405183f2027c041818f033201fc3398051042e1d8a028c00f019210dc01e8703033201fc3af87930842413430a81bf063a1b6489093d10442094c95f80508107003c06484370e06497c11680830286010e0a580428107003c0648703003a07a42ac90b30362036c3948220801f1cec0078029007b004c93a81f4801f038437e800f010600f40fc81c70106003c070803d04c9038607e8713043e446a041c083001e0384203869d085607e4a338c8303e9020e007816703f21bf404181c7a6ba0c740e34083801e059c132400f8106027c37e800f26ba0c7419881f9038f39fc12e400f8106003c04f40838332063c39d807f0e223bd426c84cf045a0884384808319b603f487281c70179003e0c7800f003a09c66c0822c801f063c0f48559001e099210bc77104b9038639d870d042e00a201ec73b04e200f4300801d045a375c0a185d3246624e423a8c5c807b1cec1388221033201fc0f4825301c2027c1398785033201fc339873b256a3bd48c59215007a0c7426590e504ea08b4823850b20aa050c647854728da0d8a139c22103d2038404f819900fe094c39d827104e6246c0a18547256a485454c850684e719cc0f4803d0459038639d827101c2) (q (ReplayFast.packedGroup 6 0xf7413a87e2810f05cc13d80a0802f005c06480b5024e1afc1ce874a80bb020404394c90f0a0172043c00b003a080c0a180c901fa01fc0ee80d70e260722040c5c90b42160403f846b0102002c04380fd012749340644087810217242bf8083229a3ebc18a8233017a056c13540818b92160423585a1030201fc07e807794b6475203ac3d90191001e0028009024e0324003807f00ea027c12c815f1542132c07f407580be1be40fc801303ea01ce73f8df528cd001e06480050012049c33d800704b219ec00381f90c1613dc00981f51e7639fca3381bf063a1c3437a80690996064201ec1270f261db407e803d0596027a034c0691ace027a035c1bf02923cec0fc406987c6017c0fc8f3b037e10cc0c786150115017e00686f9004d00ce03e81a1013a024c928402f805e1e1401380e100be004c1268032802f005c0a1405f80ae184401a40578c22002c09080e1005e015c21b803280af00bc0708785004e18440c68033078a0932019c7930ebe00ca017c60b01c21864017800b023d00be305802f01c100ce3c28e890bca1e5438693c7013d00c600581d8804f004c013803f004e0ffc1fb83c70169009e01582df01020034013816f0742489413a829f051a0d3418e83d50de6322c2cf4027801a02c401380f30056004c04f803102de00cc6b383d500ae03f402f8c9f0141015e346846b012a16bc0528aae806705c41ff8080806300c40b892e9047900c626c806880570084019800c804f40e400680211a8e1e6407d9039001a351c3cc810501790036010807f000e009c01880b1078e0034015814302824b1430c81410c1e179c0df82b714f608e45dc89d48057015c243807501ee1322006c021078e00c40588007011e05bc03f80f3005600340b58687050202dc02b400d81e60f1c006807f01d6094a018c3c7004200c4003808f0dee1e14013800d00e6092c0ba80850abe179c0df82b704720f3408b80ef00d63522039c0210062001c04786f70f0a009c006814902f60adc11c814300d7021430d92490caa213c2a3808680630084003808f0dee1e1403f816f006205241e3824700d61b9492e4031878e05bc03f8007001a008404786f7017e0434035925d1a3a1c3401a802d0f1e00be30c8142804f009c3c28021000e023c62e802f0292062a017c3c70042001c0138785001a05bc03f802f00621d8405f824b017a179c6c381bf1d9500be01a814301da40ec2ac8215050d00b63ae807f0ee203b406681e2804f00841e38007011e009c006816f00fe02c462e8035005a04343cc903901e602dc015846d050201dc098402d8b3a1c8423386aa804f03f4003800d0042023c03f802f0dee02c401381df052e03ca015c0070285009e013802b005900c61e681ef04d2050a017c021078e03f4003800d02de01fc0a180c910b600bc018406b81fa03241d081dd00d500be1d081dd101d0036003802f016201cc125820301e6156424c87990042023c00686370b39003607e83c7000e080c079800d00fe05bc0f680c7016901ce003802f004207dc047403f82c6028200bc0a3019100360178016800f001c1e3807f0042043405e85cf007d001e00983c7000e014c0ac816702ea0194077400781ce0f1c03f802102aa42cc0b7812d01e6031c039800d000e2fec12e807f0042055493a80bd0e1a095a096c02103f9039e0ac817901ce10b437940e78c1605640b3807f078e039c0798559006a0a1c08c812d040905e6010860b02b2059c03f84cb02f20f1c0c880fb01e506462ac803508da0a1c4f5850482f3132c0ac8167037e039c83880f281cf008407d402d805a0cdc37786f30a6e0352039c0c901fa01cc0734175a4be02120b3c14907a6182c0c580b1047600841e383d5031e091c0d581670dd200b421782b70f4a2fec4f8839302190566305807f0042177c2d78179029202c40ba8781078e063c1239045003e47ac0ac913b1d5105e60bc806504b505e60328179013e01fc0b78191099e2a9483980fd036a0d240d28504836b44440d2c46b22ad06460f5822c82f3483c04f416f804205bc00580f482eb016c12390d502ce385a029c78100421bec029416f8042058c07840eb804201c4063c013018e159c33d80eb0f020644032801682d71d7409840c7850219ec2b3816307ee0284112846d018e031407e8065017a4edc0d6403380664ee2079c0f3023503468a482dd03a9005e0058143001603b4010808f1d161e6400b80b0816f02c405b8c4d01a102c60a480b081a3002c11080b70192050c0f48021024e023c30c855901a205d403f40b78016050c0f480b7037e40ec0a440b7816e02c2068c00b028607a494981791a42436c28681f4816f002c0a181e90042005c04740b181c21e1c0b780b101c2062c1e9818f0cbe0692058c0e1048e05bc07087870042063c32f8207056e02dc0b58c5d01a2071c05840b7816e071c62e416f81c2008404781b502de075c12341b5a7c2527c217416f81c20084047818b07a605bc0d2c2b7005a073c05e418b839a091a0bdc60f0292091c08b8169839a31720a6c67320e6133c085d2eb0439018e0319275044904267d48224814f35143b1855f047a01a66b38236804300840ca83c700ca0022010c17b032a01fc034809f0ce600840708149014e009412384cb0315029e034802101c205243cc8787014e) (ReplayFast.packedGroup 6 0x1b3c011402580fa010401289ff006a11b41364025808201f40128041011a00640a1408d80fa01940c9402581ea191c012846b011a09d414080d900fd02361fb83dd0ad6004c126817d209a44bc18e809f0dee10446ff826f0ec501f6020810d00fa02442358041011e025405e909d0816026c046923d0045026e09290dd0109025606d80050482185432981630b5e348445f80b481230244020810c812302ec05e408f8082050a03ec04101d901d6092820a80af18540c7402b805600343c0915c8083002c1ec873b02c602f4074806f0ee210e403a80f100fa051c3c8870d0082065c02b83c7029d015e6d68e7f013e0c7437b86f12826132c969807e8083002c02b804124e204d40a78243037e3cea03ec00b02c601d41ec80e9017a1c0403e8027029e2da4938800b1fe63cec0df850880fb002c0b1807501e20f6407484390ee2065c3c9861500fa053c00081b10336068c86181ba80fb3cec89787f9037e034c04f40758016058c03783d901d210e43b880bd00061c0c0dc814f00fe01b403a81970f2610843fc8615037e062203ac611015604d48cc820880db002c0b28771028e11b43c88e7f0e1a0c74377804f04ea49c4072401f8106175c014857d08ea007600e801e80ab0b84123400f890a003a025c46b08da012a026c3f30179012e2cf807e808f004c0be404583f2010e00981d0804b017c010808e803f091c822818e80070f1c00f801b0006009402181430042002402283f7079a01f2022c009008a011c8c282410c2a03b40f88379009306fc10f40478b5e027c012800907ee0904023861503e2087c0df8379039608fc84680bc808f277c07e8013017a06b425693b71499011630d91850b6203b2021c01b0006009400f8054804b019c8f7400380260f1c01281bf032a01fc00f809f0036002400180430362352430c923701d9010e33980430ab203b2021ce830211000e00f801b033e000a012c01f013e006c012819500fe10bc18e8043002e080c0a64043803600841e383cd001204341d9807507ba09d4059401f803600940ca8021078e0cc4022907d085e1c8c1ea8043003e011c06782230456074c02489c30b1e048a024c70312e603541d98b00808f41f439181a7185a012c41f401f8e460cc47f1846f041a0ed4175801f0305010e01083c70012010c237804680870464051401b802601b40268efd0042010c19886fd003633ec4b9804903c1006e036804d00420654021801b078e3cdc0ce8c0d07aa11bc11894e920b2048a036c04d00420654021801b041a20fc0ce8c0d070e08c490581110245013601081950086006c198804520fa10bc29b83d500da083441f804d0222482c7488091019e0404a118183024622ec878906d0f32173c0de4091841a20fc773804d012101b619883d307aa41f40228537085e012c03681d3003e02a4169401f815e007c06a406d86620f5483e80450a6e10bc37e810728463a4410b897280970cc41ea842f012a011200dc3310dfa0f54379806d085e006c0258095819e026ca11816880370cc4a32889707a60f1c106883f009a3b9c748801b01230f0424480908037033c1d8801b055d024619886fd0de6041c04881d280db0cc4a3288970dfa1bcc77e883d07163fbc083805b0096083441f8ee700da1224048c29b0d61012e02584e108d1010e009809f02761c440488017032a01fc3398d451dea1e3c2658615014e010a048c0130276065403f809f0ce600843889441063a0f1c00492bd112a097c09280f9017a021c218842f037e11441bc4087a2361e4407e875f1a8a11f42b9407587ee027201dc00d004e1bfc02f809f0e0a010401d80638026018a01dc5591d0606fc01d4041801a009c37f813a8077133c0af8bff214900ce0f4800b02350006000802700be023c05e85cf1049000600080330032004c04a83d9002e0fdc04e80908067004c04a83d9002e00ec0198017012a0f640098001007602741a5809080770fdc04a4001800201d404a4001802602540388017012a0f6401d8143257a0fdc04e81cb010e024402080bd0b9e0002048c0cd07b9021e04383dc80831e8c05e400187b20f74140807f006a0104048923103f6000411c816129c500ee95e83d901da04941ee8275050201fc01d94b70069029691280a384ea0f7204cc3c5014102561e38080812718541324081800a185404c404fa222027a00ec10f05c203740a84017802e351c00b85c9003a3ebc18a8233010245342bf87850f06020c027826a8103020400e85c91f5e004c0ab863d155d02060c2801d803a01de5a5813e803b043407e80bf0026005c101876d001601742e480770c2a1e3c4ef870d013e1bdc00e8783010619f40608cb30466105c2d44077802e004c005876d00ba4ff46a4801d0f0a1e0c04186191565007600e807f246a11ac062807080bb03bc9708004802f005c2e38ad108d601fc02e80fd00ee002c0494077802e2b4402e80fd00fe171c235807680bb005c04085c9002602b4475810d0b92004c04080ad0256055c00b88eb288a12b430393231211005e04085c90026005c05693b70026005c04085c9015a04f40864017803a172400980fd00ba005c52d876d00fe19c48ea868508d603342be8083012a030c38981ed036d025615c878f0c3206ea00bc05d01fa020408c85c9003a080c0a98485002e))) (q (q (ReplayFast.packedGroup 5 0x9340a79467004639fc3868251063a504ca3286f500fe0a140784005800e0202000c0f3002a001c00880010036089c0088007002a03cc000801b013e1c4493a8047000e10dc5508795099618549bb8005037e0714128820104c9006e04f801b0e22009409283d9002602f4043810c8037027c0b68113042610dc9bb810315421e540df82010996024a000c09f0022005403181150016004400d80f3013e33fc03f800100f60212010c013046d0056079809f0e2200540109275008d0086008809f0036000401088f300263512010c3c7000e0204008801b000e01c4094820a802b027c38884371542057c3ca84cb0c2a01249bb40078026004400383d901920054003802700a600840008d4500be027c0b7871107420fdc11282370196483c3c8831d0292234200ac00707b203b4008800707b20324003802b049a00c41fb8173074244bc04f818708ae4ddc107801509ee04e437d809701a200dc1ee40158056001c1ec824d00620fdc0b9912f26ee06fc826831d178e03f404f802f044a00e46a2803b005a40fc00a8272807708940c782470296132c0d0804b108500e63c8870d083e0c74a0986f500fe132c236850110fd00c61268011000e0fdc01882251a8601943cc94c6806300bc0b180a1017a515403f806508da1e6445d8039009e0f6c043402b83a2001e003802b006207e2015c02f00220f1c06481e903ea00ec03440238ee21e443868711004639fa003c007001600fc003802b083609340088251007a002c0b180bd24e201bc13a82a300fe11b403686fd009d00f6005802f007900ae20d8007049a0044005802f005600f6127842108ae06fc05e8239166900ae008800b005e02ac21081bf028a0f7c10440238736027a003c00903ea004473f831d086607a420d82550046022ca33861526ba001c37d87ac804700bc0088143019210fc0344011808200f40088143010200bc01581f9002607d421f90db00d6015a008c0130022010402c83f7013a0f72008c0410086106c02680230026093407a8067225e01fc04f880300210166026827507ee1b9c0664043809a00f40208043000203b40bb8192809b000c021804100461c0c826831d021a0664672807f04ea1a1c208804e807b010407680230082016403a81f9086e00243cb8019007a1854026800480eb002400c800d000208b43b783cd00b9019e140932d0d0e027c37b841080b301e40118041086e01649bb81bf00ea15cc925875f00ce4b840c7407980320194011804107ee004c0d9817d01be000c0008236804b004c1264023808203b403e846b004a010403c8041005e00ac0fc80bd02fe534484e8143045a) (ReplayFast.packedGroup 4 0x740008017035e057400381ff0ca90046002803d001301fc0008013017a009c07a802d050200ba002c0090076000400b8437002208bc0d4876f02c62f1c3c888f3037603f4386809f1b061bf40024011800204dc000923308ea020c2e98939219a10dc00183730066016c30a8c830045002601d80030002020c00e812f0ba64334919893908ea00f40088c8302fa01441fb8008807b04dc000403b8006000404180170c8e1e6401d82351bae22ec0ed403b8002020c00b905b017a11741e480848073009c0044037849a0222015c02b008900ce3b787930c2a188c02d4031977e0002017c2c3275500b600080171a8a0172015c001002e009c04280130836093492f8013083611141268001002e009c0428d45017a00ac2ea802d0c2a016c8298060805b0004009824d002e28d2015c001002e02147a18142804f01dc00040258002005c04240238002005c3658236803b080c000401581060152008c0830039001e0d7861b0265001603981a08003004409d8001000e001400983f701720f72000c0050002005400983f707b602940664015800a0f64003820b000a000c00086fd002a0f6409283f7002602f4086824d02fa107c18e935d010d005613180058066001c1138005078e005200dc1630872026200ac00500160004009816301d2)) (q (ReplayFast.packedGroup 3 0x27c7d186d70215001e0018001002e04cc54180058abe188c3b7878f0bca3a2438684cb0239000e0028009000e000c0068eed0089001e0188003800e000c005801a8007001c21c8003003a004c07a81b3006a113c06683508013001c21c8001002e0082003c0050002005c92f8210800700e4009803d07ee000c01b8005804e00f40038003000a1c0c0008083003a005c05e80f7087a007c014857d025611d400a8c8b10920cbc39082450055001e0008137001201fc00e8001002e004c01380f5005a050c04280350502082c7a2844f06a1001600e807f000a00f400880070026009c06487ad005a0e841f292bc800f) (ReplayFast.packedGroup 2 0x81b9000500060138001000a020c0078002800b007400280250002005c0018019049636040048e76800b00740038001002e00141d0800b04e2007400380050742002c000801707ee3604010400b80061c34388809f244a038ca0940058006000400b823d000a086a004c4cb0006000400b870d0d5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41037 : (runProg 6 (evenMask 217) (s41037,get4 s41037 0) p41037).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h58 h63 h64 h69 h89 h94 h96 h100 h104 h116 h124 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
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
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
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
  have good : Claims4 f s41037 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3550,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z696,Z5048,Z696,Z696⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5758,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u126 Z2380 126),(R Z7520 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4231,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z882,Z5208,Z882,Z882⟩,⟨(R u100 Z1750 100),(R Z5869 u124 124),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2576⟩,⟨⟨(R u71 Z368 71),Z4736,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z987 28),Z5374,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6933,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u28 Z549 28),Z4885,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u7 Z1149 7),Z5477,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2186 u105 105) u122 122),Z7149,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,(R u126 Z3201 126)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3663,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z725 7),Z5082,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R (R Z1470 u25 25) u30 30) u61 61) u157 157),Z5780,(R (R (R (R Z1470 u25 25) u30 30) u61 61) u157 157),(R (R (R (R Z1470 u25 25) u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2411 63),Z7639,(R u63 Z2411 63),(R u63 Z2411 63)⟩⟩,⟨⟨Z288,Z4291,Z288,Z288⟩,⟨Z907,Z5270,Z907,Z907⟩,⟨Z1791,Z6764,Z1791,Z1791⟩,Z2623⟩,⟨⟨Z456,Z4769,Z456,Z456⟩,⟨Z1032,Z5392,Z1032,Z1032⟩,⟨(R u7 Z1984 7),Z6976,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2852⟩,⟨⟨Z574,Z4933,Z574,Z574⟩,⟨(R u32 Z1197 32),Z5496,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2224,Z7259,Z2224,Z2224⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u32 Z774 32),Z5108,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1591,Z5808,Z1591,Z1591⟩,⟨(R Z2451 u127 127),Z7775,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4362 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z941,(R Z5305 u124 124),Z941,Z941⟩,⟨(R (R u100 Z1866 100) u104 104),Z6857,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,Z2675⟩,⟨⟨Z484,(R Z4797 u124 124),Z484,Z484⟩,⟨(R Z1075 u69 69),Z5412,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2032,Z7008,Z2032,Z2032⟩,Z2888⟩,⟨⟨Z603,Z4959,Z603,Z603⟩,⟨(R Z1233 u96 96),Z5556,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2258,Z7326,Z2258,Z2258⟩,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4062,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z811,(R Z5181 u124 124),Z811,Z811⟩,⟨(R u1 Z1672 1),(R Z5835 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2493,(R Z7796 u116 116),Z2493,Z2493⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4651,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z971,Z5333,Z971,Z971⟩,⟨Z1903,(R Z6896 u104 104),Z1903,Z1903⟩,(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨⟨Z520,Z4859,Z520,Z520⟩,⟨Z1118,Z5458,Z1118,Z1118⟩,⟨(R u57 Z2097 57),Z7075,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z651 u69 69),Z5017,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5718,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2310,Z7458,Z2310,Z2310⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3587,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z703 u94 94),Z5057,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5763,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u126 Z2388 126),Z7533,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z247,(R Z4245 u124 124),Z247,Z247⟩,⟨Z891,Z5215,Z891,Z891⟩,⟨(R u100 Z1754 100),Z6719,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨⟨(R u1 Z396 1),Z4746,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z997,Z5378,Z997,Z997⟩,⟨Z1955,Z6939,Z1955,Z1955⟩,(R u126 Z2818 126)⟩,⟨⟨(R u28 Z554 28),(R Z4892 u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u71 Z1165 71),Z5482,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2194,(R Z7164 u104 104),Z2194,Z2194⟩,(R u63 Z3228 63)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3694,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z740 71),(R Z5086 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u89 Z1485 89),(R Z5786 u124 124),(R u89 Z1485 89),(R u89 Z1485 89)⟩,⟨(R u63 Z2420 63),Z7656,(R u63 Z2420 63),(R u63 Z2420 63)⟩⟩,⟨⟨Z292,Z4302,Z292,Z292⟩,⟨Z911,Z5274,Z911,Z911⟩,⟨(R u100 Z1796 100),(R Z6791 u116 116),(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2658⟩,⟨⟨Z469,(R Z4782 u124 124),Z469,Z469⟩,⟨Z1051,Z5397,Z1051,Z1051⟩,⟨(R u7 Z1992 7),(R Z6980 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2858⟩,⟨⟨Z581,Z4942,Z581,Z581⟩,⟨Z1205,(R Z5501 u124 124),Z1205,Z1205⟩,⟨(R (R Z2239 u105 105) u123 123),Z7264,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z788,Z5150,Z788,Z788⟩,⟨(R (R Z1603 u96 96) u127 127),Z5817,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2459,(R Z7780 u116 116),Z2459,Z2459⟩⟩,⟨⟨(R u7 Z316 7),Z4543,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z947,Z5316,Z947,Z947⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R Z6876 u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,Z2684⟩,⟨⟨Z488,Z4804,Z488,Z488⟩,⟨Z1082,Z5421,Z1082,Z1082⟩,⟨Z2045,Z7024,Z2045,Z2045⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨Z625,Z4963,Z625,Z625⟩,⟨(R u121 (R u89 Z1270 89) 121),(R Z5570 u124 124),(R u121 (R u89 Z1270 89) 121),(R u121 (R u89 Z1270 89) 121)⟩,⟨(R u100 Z2270 100),Z7366,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3425⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4106,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u65 Z840 65),(R Z5190 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1706 u105 105) u113 113),(R Z5841 u124 124),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2503,(R (R Z7835 u104 104) u116 116),Z2503,Z2503⟩⟩,⟨⟨(R u7 Z338 7),Z4679,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z975 28),Z5337,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1911,Z6900,Z1911,Z1911⟩,Z2755⟩,⟨⟨Z526,Z4865,Z526,Z526⟩,⟨(R Z1127 u94 94),Z5464,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2138,(R Z7080 u116 116),Z2138,Z2138⟩,(R u57 Z3021 57)⟩,⟨⟨Z657,(R Z5027 u124 124),Z657,Z657⟩,⟨(R u28 Z1349 28),(R Z5736 u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7464,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z710 7),(R Z5071 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5769,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R u126 Z2394 126),Z7538,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z267,Z4255,Z267,Z267⟩,⟨Z897,Z5219,Z897,Z897⟩,⟨Z1758,Z6731,Z1758,Z1758⟩,(R (R (R Z2610 u113 113) u116 116) u122 122)⟩,⟨⟨(R u89 (R u65 Z421 65) 89),Z4752,(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,⟨(R Z1017 u92 92),Z5383,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z1971 u104 104),Z6947,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u63 Z2827 63)⟩,⟨⟨(R u28 Z558 28),(R Z4901 u124 124),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u71 Z1172 71),(R Z5486 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2206,(R Z7200 u116 116),Z2206,Z2206⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3729,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z748 71),Z5093,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1553,(R Z5794 u124 124),Z1553,Z1553⟩,⟨Z2431,Z7675,Z2431,Z2431⟩⟩,⟨⟨(R Z296 u69 69),(R Z4307 u124 124),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z915,(R Z5283 u124 124),Z915,Z915⟩,⟨Z1805,Z6833,Z1805,Z1805⟩,(R (R (R Z2663 u113 113) u116 116) u123 123)⟩,⟨⟨Z476,Z4789,Z476,Z476⟩,⟨Z1058,(R Z5401 u124 124),Z1058,Z1058⟩,⟨(R u7 Z1997 7),Z6988,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z2873 u127 127)⟩,⟨⟨Z590,Z4946,Z590,Z590⟩,⟨Z1220,Z5539,Z1220,Z1220⟩,⟨Z2243,Z7287,Z2243,Z2243⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3974,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z799,Z5168,Z799,Z799⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5821 u124 124),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7787 u104 104),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z321 71),Z4574,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z958,Z5320,Z958,Z958⟩,⟨Z1885,Z6887,Z1885,Z1885⟩,(R Z2691 u36 36)⟩,⟨⟨Z492,Z4808,Z492,Z492⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5426,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R Z2053 u36 36),Z7038,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R (R Z2925 u104 104) u116 116)⟩,⟨⟨Z632,Z4975,Z632,Z632⟩,⟨(R u121 (R u89 Z1277 89) 121),(R Z5579 u124 124),(R u121 (R u89 Z1277 89) 121),(R u121 (R u89 Z1277 89) 121)⟩,⟨(R u100 Z2277 100),Z7405,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3443⟩⟩,⟨⟨⟨Z181,Z4167,Z181,Z181⟩,⟨(R u89 (R u65 Z851 65) 89),Z5199,(R u89 (R u65 Z851 65) 89),(R u89 (R u65 Z851 65) 89)⟩,⟨(R Z1735 u36 36),(R Z5848 u124 124),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u57 Z2509 57)⟩,⟨⟨(R u7 Z342 7),(R Z4702 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z979 28),Z5365,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z1921 u69 69),(R Z6912 u104 104),(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R Z2769 u125 125)⟩,⟨⟨Z535,Z4870,Z535,Z535⟩,⟨(R u7 Z1135 7),Z5468,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7137,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5036,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u89 Z1381 89),(R Z5741 u124 124),(R u89 Z1381 89),(R u89 Z1381 89)⟩,⟨Z2330,Z7492,Z2330,Z2330⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z719 7),Z5078,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u28 Z1418 28),Z5774,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u63 Z2404 63),Z7601,(R u63 Z2404 63),(R u63 Z2404 63)⟩⟩,⟨⟨Z284,Z4275,Z284,Z284⟩,⟨Z903,Z5263,Z903,Z903⟩,⟨(R Z1787 u36 36),Z6749,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2616⟩,⟨⟨Z440,Z4762,Z440,Z440⟩,⟨(R (R Z1021 u92 92) u116 116),Z5387,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1975,(R Z6957 u116 116),Z1975,Z1975⟩,(R u63 Z2836 63)⟩,⟨⟨Z564,(R Z4919 u124 124),Z564,Z564⟩,⟨(R u32 Z1193 32),Z5491,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2213 u171 171),Z7239,(R Z2213 u171 171),(R Z2213 u171 171)⟩,(R (R (R Z3315 u96 96) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3793,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z758,Z5097,Z758,Z758⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5799,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨Z2440,Z7769,Z2440,Z2440⟩⟩,⟨⟨(R u7 Z304 7),Z4342,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z926,(R Z5296 u124 124),Z926,Z926⟩,⟨(R u100 Z1848 100),Z6852,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2668⟩,⟨⟨Z480,Z4793,Z480,Z480⟩,⟨(R Z1070 u69 69),(R Z5406 u124 124),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2021 71),Z7003,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z2877 u127 127)⟩,⟨⟨(R Z596 u92 92),(R Z4950 u124 124),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1229 u96 96),Z5547,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2249,Z7298,Z2249,Z2249⟩,Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4010,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z807 u96 96),(R Z5176 u124 124),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1659,Z5829,Z1659,Z1659⟩,⟨Z2484,(R Z7792 u116 116),Z2484,Z2484⟩⟩,⟨⟨(R u71 Z329 71),(R Z4583 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z967,Z5324,Z967,Z967⟩,⟨Z1898,Z6892,Z1898,Z1898⟩,Z2735⟩,⟨⟨Z515,(R Z4824 u124 124),Z515,Z515⟩,⟨Z1108,Z5454,Z1108,Z1108⟩,⟨(R u57 Z2089 57),Z7061,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z2929 u104 104) u116 116)⟩,⟨⟨Z644,Z5008,Z644,Z644⟩,⟨Z1288,Z5710,Z1288,Z1288⟩,⟨(R u100 Z2286 100),Z7435,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3469⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4191,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z873,Z5203,Z873,Z873⟩,⟨Z1743,(R Z5858 u124 124),Z1743,Z1743⟩,(R u57 Z2525 57)⟩,⟨⟨(R u71 Z362 71),(R Z4715 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z983,Z5369,Z983,Z983⟩,⟨Z1925,Z6925,Z1925,Z1925⟩,(R u126 Z2803 126)⟩,⟨⟨Z543,Z4876,Z543,Z543⟩,⟨(R u7 Z1143 7),Z5473,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2177,Z7141,Z2177,Z2177⟩,(R u28 Z3080 28)⟩,⟨⟨Z683,Z5043,Z683,Z683⟩,⟨(R u28 Z1396 28),(R Z5750 u124 124),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R Z2345 u125 125),Z7513,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3551,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z699 u94 94),(R Z5049 u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5759 u124 124),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u126 Z2382 126),Z7521,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4233,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z884,Z5211,Z884,Z884⟩,⟨(R u100 Z1751 100),Z6713,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨⟨(R Z386 u104 104),Z4742,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u28 Z988 28),Z5375,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6934,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u126 Z2813 126)⟩,⟨⟨Z551,Z4886,Z551,Z551⟩,⟨(R u71 Z1158 71),Z5478,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2187 u105 105) u122 122),Z7151,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,(R u126 Z3202 126)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3689,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z733 71),Z5083,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5781 u124 124),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2413 63),(R Z7641 u116 116),(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩,⟨⟨Z289,Z4295,Z289,Z289⟩,⟨Z908,Z5271,Z908,Z908⟩,⟨(R u100 Z1792 100),Z6767,(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2632⟩,⟨⟨Z458,Z4770,Z458,Z458⟩,⟨Z1044,Z5393,Z1044,Z1044⟩,⟨(R u7 Z1986 7),(R Z6977 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2854⟩,⟨⟨Z576,(R Z4935 u124 124),Z576,Z576⟩,⟨Z1198,(R Z5497 u124 124),Z1198,Z1198⟩,⟨Z2233,Z7261,Z2233,Z2233⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3818,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u32 Z777 32),(R Z5113 u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1600 u96 96),(R Z5809 u124 124),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2452 u127 127),Z7776,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4363 u124 124),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z942,(R Z5308 u124 124),Z942,Z942⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z6858 u104 104),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,Z2677⟩,⟨⟨Z485,Z4799,Z485,Z485⟩,⟨Z1076,(R Z5413 u124 124),Z1076,Z1076⟩,⟨Z2033,Z7010,Z2033,Z2033⟩,Z2897⟩,⟨⟨Z605,Z4960,Z605,Z605⟩,⟨(R Z1234 u96 96),(R Z5557 u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2261,Z7332,Z2261,Z2261⟩,Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4082,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z814 1),Z5184,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z5838,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2499,(R Z7809 u104 104),Z2499,Z2499⟩⟩,⟨⟨Z334,Z4658,Z334,Z334⟩,⟨(R u28 Z972 28),Z5334,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1905,Z6897,Z1905,Z1905⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨Z522,Z4861,Z522,Z522⟩,⟨(R Z1123 u94 94),Z5459,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2099 57),(R Z7077 u104 104),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z652,(R Z5019 u124 124),Z652,Z652⟩,⟨Z1341,(R Z5723 u124 124),Z1341,Z1341⟩,⟨Z2313,(R Z7459 u116 116),Z2313,Z2313⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z704 u94 94),Z5058,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5764,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u126 Z2390 126),Z7535,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z261,(R Z4246 u124 124),Z261,Z261⟩,⟨Z892,Z5216,Z892,Z892⟩,⟨Z1755,Z6723,Z1755,Z1755⟩,Z2605⟩,⟨⟨(R u1 Z398 1),Z4748,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z999,Z5379,Z999,Z999⟩,⟨Z1957,Z6940,Z1957,Z1957⟩,Z2821⟩,⟨⟨Z555,Z4895,Z555,Z555⟩,⟨(R u71 Z1167 71),Z5483,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2196,Z7167,Z2196,Z2196⟩,(R u63 Z3230 63)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3696,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z742 71),Z5088,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1487,Z5790,Z1487,Z1487⟩,⟨Z2423,Z7657,Z2423,Z2423⟩⟩,⟨⟨Z293,Z4303,Z293,Z293⟩,⟨Z912,(R Z5275 u124 124),Z912,Z912⟩,⟨(R u100 Z1797 100),Z6800,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R (R (R Z2660 u113 113) u116 116) u123 123)⟩,⟨⟨Z470,Z4784,Z470,Z470⟩,⟨Z1053,Z5398,Z1053,Z1053⟩,⟨(R u7 Z1993 7),Z6981,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2863⟩,⟨⟨Z583,Z4943,Z583,Z583⟩,⟨Z1209,Z5503,Z1209,Z1209⟩,⟨(R Z2240 u123 123),Z7266,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z791,(R Z5155 u124 124),Z791,Z791⟩,⟨(R (R Z1604 u96 96) u127 127),Z5818,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2461,Z7781,Z2461,Z2461⟩⟩,⟨⟨(R u7 Z317 7),Z4562,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z948,Z5317,Z948,Z948⟩,⟨Z1871,Z6884,Z1871,Z1871⟩,(R Z2687 u36 36)⟩,⟨⟨Z489,Z4805,Z489,Z489⟩,⟨Z1088,Z5422,Z1088,Z1088⟩,⟨Z2046,(R Z7025 u116 116),Z2046,Z2046⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨Z628,(R Z4964 u124 124),Z628,Z628⟩,⟨(R u121 (R u89 Z1271 89) 121),Z5574,(R u121 (R u89 Z1271 89) 121),(R u121 (R u89 Z1271 89) 121)⟩,⟨Z2272,Z7367,Z2272,Z2272⟩,Z3427⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4123,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u65 Z843 65),Z5193,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,Z5844,Z1712,Z1712⟩,⟨(R Z2504 u104 104),(R Z7838 u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R u7 Z339 7),Z4681,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z976,(R Z5338 u124 124),Z976,Z976⟩,⟨Z1914,Z6905,Z1914,Z1914⟩,Z2761⟩,⟨⟨Z529,(R Z4866 u124 124),Z529,Z529⟩,⟨(R Z1128 u94 94),Z5465,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2145,Z7098,Z2145,Z2145⟩,(R u57 Z3022 57)⟩,⟨⟨Z663,Z5030,Z663,Z663⟩,⟨Z1358,Z5738,Z1358,Z1358⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7465,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z713 7),Z5073,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5770,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2396,Z7582,Z2396,Z2396⟩⟩,⟨⟨Z268,Z4269,Z268,Z268⟩,⟨Z899,(R Z5220 u124 124),Z899,Z899⟩,⟨Z1763,Z6732,Z1763,Z1763⟩,(R (R Z2611 u113 113) u122 122)⟩,⟨⟨(R u65 Z424 65),Z4753,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5384,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R Z1972 u104 104),Z6950,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u63 Z2830 63)⟩,⟨⟨(R u28 Z560 28),Z4905,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u71 Z1174 71),Z5488,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2207,Z7202,Z2207,Z2207⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3732,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z749 71),Z5094,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u32 Z1554 32),Z5796,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2432,(R Z7687 u116 116),Z2432,Z2432⟩⟩,⟨⟨(R Z297 u69 69),Z4329,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z916,Z5288,Z916,Z916⟩,⟨Z1808,(R Z6834 u104 104),Z1808,Z1808⟩,(R (R Z2664 u116 116) u123 123)⟩,⟨⟨Z477,Z4790,Z477,Z477⟩,⟨Z1062,Z5403,Z1062,Z1062⟩,⟨(R u71 Z2016 71),(R Z6990 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2874⟩,⟨⟨(R Z593 u92 92),Z4947,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1221,(R Z5540 u124 124),Z1221,Z1221⟩,⟨Z2245,(R Z7288 u116 116),Z2245,Z2245⟩,Z3359⟩⟩,⟨⟨⟨Z87,Z3979,Z87,Z87⟩,⟨Z802,(R Z5170 u124 124),Z802,Z802⟩,⟨(R u32 Z1614 32),Z5824,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7788 u104 104),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z322 71),Z4575,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z961,Z5321,Z961,Z961⟩,⟨Z1893,Z6888,Z1893,Z1893⟩,(R Z2692 u36 36)⟩,⟨⟨Z493,Z4809,Z493,Z493⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5427,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R Z2055 u36 36),Z7044,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R Z2926 u116 116)⟩,⟨⟨Z635,(R Z4977 u124 124),Z635,Z635⟩,⟨(R u121 (R u89 Z1279 89) 121),(R Z5582 u124 124),(R u121 (R u89 Z1279 89) 121),(R u121 (R u89 Z1279 89) 121)⟩,⟨(R u100 Z2279 100),Z7414,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3445⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4181 u124 124),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u89 (R u65 Z854 65) 89),Z5200,(R u89 (R u65 Z854 65) 89),(R u89 (R u65 Z854 65) 89)⟩,⟨(R u100 Z1739 100),(R Z5850 u124 124),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u57 Z2512 57)⟩,⟨⟨(R u7 Z343 7),(R Z4703 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z980,Z5366,Z980,Z980⟩,⟨(R Z1922 u69 69),Z6919,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R (R Z2770 u113 113) u125 125)⟩,⟨⟨Z538,Z4871,Z538,Z538⟩,⟨(R u7 Z1137 7),Z5469,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7138,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R u57 Z3032 57)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5037,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1384,Z5744,Z1384,Z1384⟩,⟨Z2336,Z7506,Z2336,Z2336⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z720 7),Z5079,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1447,Z5775,Z1447,Z1447⟩,⟨(R u63 Z2407 63),Z7602,(R u63 Z2407 63),(R u63 Z2407 63)⟩⟩,⟨⟨Z285,Z4286,Z285,Z285⟩,⟨Z904,Z5264,Z904,Z904⟩,⟨(R Z1788 u36 36),Z6755,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2619⟩,⟨⟨Z447,Z4765,Z447,Z447⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5388 u124 124),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R Z1976 u104 104),Z6965,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u63 Z2839 63)⟩,⟨⟨(R u28 Z565 28),Z4921,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1194,(R Z5492 u124 124),Z1194,Z1194⟩,⟨(R Z2215 u171 171),(R Z7246 u116 116),(R Z2215 u171 171),(R Z2215 u171 171)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z768 32),Z5098,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u63 (R u32 Z1562 32) 63),(R Z5800 u124 124),(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,⟨(R Z2448 u127 127),Z7772,(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u7 Z305 7),Z4346,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z935,Z5298,Z935,Z935⟩,⟨(R u100 Z1853 100),Z6853,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2670⟩,⟨⟨Z481,Z4794,Z481,Z481⟩,⟨(R Z1072 u69 69),Z5408,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u71 Z2022 71),Z7005,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2878⟩,⟨⟨(R Z597 u92 92),Z4952,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1230 u96 96),Z5548,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2252,Z7300,Z2252,Z2252⟩,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4035,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z808 u96 96),Z5178,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u1 Z1663 1),(R Z5830 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2486,Z7793,Z2486,Z2486⟩⟩,⟨⟨(R u71 Z330 71),(R Z4614 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z968,(R Z5325 u124 124),Z968,Z968⟩,⟨Z1899,Z6893,Z1899,Z1899⟩,Z2738⟩,⟨⟨Z517,Z4851,Z517,Z517⟩,⟨Z1112,Z5455,Z1112,Z1112⟩,⟨(R u57 Z2091 57),Z7069,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R Z2930 u104 104) u116 116)⟩,⟨⟨(R Z646 u69 69),(R Z5010 u124 124),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u28 Z1302 28),Z5712,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2291 u124 124),Z7440,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3470⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4211,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z875,Z5204,Z875,Z875⟩,⟨Z1744,(R Z5860 u124 124),Z1744,Z1744⟩,Z2560⟩,⟨⟨(R u71 Z363 71),(R Z4722 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z984 28),Z5370,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1928,Z6926,Z1928,Z1928⟩,(R u126 Z2806 126)⟩,⟨⟨Z544,(R Z4881 u124 124),Z544,Z544⟩,⟨(R u7 Z1145 7),Z5474,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2180,Z7142,Z2180,Z2180⟩,(R u28 Z3081 28)⟩,⟨⟨Z685,Z5044,Z685,Z685⟩,⟨(R u28 Z1397 28),Z5754,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R Z2346 u105 105) u125 125),Z7516,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3581,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z701 u94 94),(R Z5052 u124 124),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u28 Z1403 28),Z5761,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u126 Z2384 126),Z7531,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4239,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z885,Z5212,Z885,Z885⟩,⟨(R u100 Z1752 100),Z6715,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨⟨Z387,Z4744,Z387,Z387⟩,⟨Z989,Z5376,Z989,Z989⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6935,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u28 Z552 28),(R Z4887 u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u71 Z1161 71),(R Z5479 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2188 u122 122),(R Z7158 u104 104),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u126 Z3207 126)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3690,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z736 71),Z5084,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R (R Z1472 u25 25) u30 30) u61 61) u157 157),Z5783,(R (R (R (R Z1472 u25 25) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u25 25) u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2415 63),Z7652,(R u63 Z2415 63),(R u63 Z2415 63)⟩⟩,⟨⟨Z290,Z4298,Z290,Z290⟩,⟨Z909,Z5272,Z909,Z909⟩,⟨(R u100 Z1793 100),Z6784,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R Z2634 u179 179)⟩,⟨⟨Z459,Z4776,Z459,Z459⟩,⟨Z1046,Z5394,Z1046,Z1046⟩,⟨(R u7 Z1987 7),Z6978,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2855⟩,⟨⟨Z577,Z4937,Z577,Z577⟩,⟨(R u32 Z1200 32),Z5499,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z2236 u105 105) u123 123),Z7262,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z780,(R Z5146 u124 124),Z780,Z780⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5812 u124 124),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R Z2453 u127 127),Z7778,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u7 Z314 7),Z4531,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z943,(R Z5310 u124 124),Z943,Z943⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z6869 u104 104),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,Z2679⟩,⟨⟨Z486,Z4802,Z486,Z486⟩,⟨Z1077,(R Z5415 u124 124),Z1077,Z1077⟩,⟨Z2038,Z7016,Z2038,Z2038⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨Z609,Z4961,Z609,Z609⟩,⟨(R u121 (R u89 Z1265 89) 121),Z5562,(R u121 (R u89 Z1265 89) 121),(R u121 (R u89 Z1265 89) 121)⟩,⟨(R Z2267 u36 36),Z7336,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3390⟩⟩,⟨⟨⟨Z141,Z4094,Z141,Z141⟩,⟨(R u1 Z817 1),(R Z5185 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),Z5839,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2501 u104 104),Z7812,(R Z2501 u104 104),(R Z2501 u104 104)⟩⟩,⟨⟨(R u7 Z335 7),Z4659,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z973,Z5335,Z973,Z973⟩,⟨Z1908,Z6898,Z1908,Z1908⟩,Z2748⟩,⟨⟨Z523,Z4862,Z523,Z523⟩,⟨(R Z1124 u94 94),Z5460,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2105,Z7078,Z2105,Z2105⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z653,Z5023,Z653,Z653⟩,⟨(R u28 Z1346 28),(R Z5730 u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7460,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3632,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z705,Z5066,Z705,Z705⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5766 u124 124),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u126 Z2391 126),Z7536,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z263,Z4253,Z263,Z263⟩,⟨Z894,Z5217,Z894,Z894⟩,⟨Z1756,Z6725,Z1756,Z1756⟩,(R (R (R Z2607 u113 113) u116 116) u122 122)⟩,⟨⟨(R u65 Z415 65),(R Z4749 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1002,(R Z5380 u124 124),Z1002,Z1002⟩,⟨Z1959,Z6943,Z1959,Z1959⟩,Z2825⟩,⟨⟨(R u28 Z556 28),(R Z4896 u124 124),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u71 Z1169 71),Z5484,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2198,Z7193,Z2198,Z2198⟩,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3701,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z745 71),Z5091,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u89 Z1490 89),Z5791,(R u89 Z1490 89),(R u89 Z1490 89)⟩,⟨Z2428,Z7659,Z2428,Z2428⟩⟩,⟨⟨(R Z294 u69 69),(R Z4305 u124 124),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z913,Z5280,Z913,Z913⟩,⟨(R u100 Z1799 100),Z6809,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R (R (R Z2661 u113 113) u116 116) u123 123)⟩,⟨⟨Z472,Z4785,Z472,Z472⟩,⟨Z1054,Z5399,Z1054,Z1054⟩,⟨(R u7 Z1995 7),Z6983,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2864⟩,⟨⟨Z585,Z4944,Z585,Z585⟩,⟨Z1212,(R Z5504 u124 124),Z1212,Z1212⟩,⟨(R (R Z2241 u105 105) u123 123),(R Z7267 u104 104),(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z795,Z5158,Z795,Z795⟩,⟨(R Z1605 u127 127),Z5819,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2463,Z7783,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z319 71),Z4566,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z950,Z5318,Z950,Z950⟩,⟨Z1877,Z6885,Z1877,Z1877⟩,(R Z2689 u36 36)⟩,⟨⟨Z490,Z4806,Z490,Z490⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5424,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2050,Z7026,Z2050,Z2050⟩,Z2908⟩,⟨⟨Z629,Z4972,Z629,Z629⟩,⟨(R u121 (R u89 Z1274 89) 121),(R Z5575 u124 124),(R u121 (R u89 Z1274 89) 121),(R u121 (R u89 Z1274 89) 121)⟩,⟨(R u100 Z2273 100),(R Z7368 u116 116),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3428⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4130,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u89 (R u65 Z845 65) 89),Z5197,(R u89 (R u65 Z845 65) 89),(R u89 (R u65 Z845 65) 89)⟩,⟨Z1729,(R Z5845 u124 124),Z1729,Z1729⟩,⟨(R Z2505 u104 104),(R (R Z7844 u104 104) u116 116),(R Z2505 u104 104),(R Z2505 u104 104)⟩⟩,⟨⟨(R u7 Z340 7),Z4683,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z977,Z5363,Z977,Z977⟩,⟨(R Z1919 u69 69),Z6909,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R (R Z2766 u113 113) u125 125)⟩,⟨⟨Z531,Z4868,Z531,Z531⟩,⟨Z1129,Z5466,Z1129,Z1129⟩,⟨Z2151,Z7112,Z2151,Z2151⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5032,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u89 Z1378 89),Z5739,(R u89 Z1378 89),(R u89 Z1378 89)⟩,⟨Z2323,Z7483,Z2323,Z2323⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3644,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z714 7),Z5074,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5771,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2401,Z7597,Z2401,Z2401⟩⟩,⟨⟨Z269,Z4271,Z269,Z269⟩,⟨Z901,Z5259,Z901,Z901⟩,⟨Z1765,Z6733,Z1765,Z1765⟩,(R (R Z2612 u116 116) u122 122)⟩,⟨⟨(R u89 (R u65 Z427 65) 89),Z4757,(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,⟨(R Z1019 u116 116),Z5385,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R Z1973 u104 104),Z6953,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u63 Z2833 63)⟩,⟨⟨(R u28 Z562 28),Z4906,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u71 Z1175 71),Z5489,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2210 u171 171),Z7206,(R Z2210 u171 171),(R Z2210 u171 171)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3754,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z751 71),Z5095,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u32 Z1555 32),Z5797,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2434,Z7697,Z2434,Z2434⟩⟩,⟨⟨(R Z298 u69 69),Z4330,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z917,(R Z5290 u124 124),Z917,Z917⟩,⟨Z1817,(R Z6837 u116 116),Z1817,Z1817⟩,(R (R Z2665 u113 113) u123 123)⟩,⟨⟨Z478,Z4791,Z478,Z478⟩,⟨Z1064,Z5404,Z1064,Z1064⟩,⟨(R u71 Z2018 71),Z7001,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z2875 u127 127)⟩,⟨⟨Z594,Z4948,Z594,Z594⟩,⟨Z1224,Z5544,Z1224,Z1224⟩,⟨Z2246,Z7294,Z2246,Z2246⟩,Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3986,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z805 u96 96),Z5173,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5825,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R Z7789 u104 104) u116 116),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4581 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z964,Z5322,Z964,Z964⟩,⟨Z1894,Z6889,Z1894,Z1894⟩,Z2719⟩,⟨⟨Z503,Z4810,Z503,Z503⟩,⟨Z1103,Z5428,Z1103,Z1103⟩,⟨(R Z2056 u36 36),Z7055,(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R (R Z2927 u104 104) u116 116)⟩,⟨⟨Z638,Z5006,Z638,Z638⟩,⟨(R u121 (R u89 Z1280 89) 121),(R Z5584 u124 124),(R u121 (R u89 Z1280 89) 121),(R u121 (R u89 Z1280 89) 121)⟩,⟨Z2281,Z7417,Z2281,Z2281⟩,Z3446⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4182 u124 124),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z864,Z5201,Z864,Z864⟩,⟨(R u100 Z1740 100),Z5854,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u57 Z2518 57)⟩,⟨⟨(R u7 Z344 7),Z4711,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z981 28),Z5367,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1923 u69 69),Z6920,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R (R Z2771 u113 113) u125 125)⟩,⟨⟨Z540,Z4873,Z540,Z540⟩,⟨(R u7 Z1139 7),Z5470,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7139,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R u57 Z3033 57)⟩,⟨⟨Z679,(R Z5040 u124 124),Z679,Z679⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z5745 u124 124),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R (R Z2342 u105 105) u125 125),Z7508,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z722 7),Z5080,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1461,Z5776,Z1461,Z1461⟩,⟨Z2408,(R Z7603 u116 116),Z2408,Z2408⟩⟩,⟨⟨Z286,Z4287,Z286,Z286⟩,⟨Z905,(R Z5266 u124 124),Z905,Z905⟩,⟨(R Z1789 u36 36),Z6760,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2620⟩,⟨⟨Z452,(R Z4766 u124 124),Z452,Z452⟩,⟨Z1023,Z5390,Z1023,Z1023⟩,⟨Z1977,Z6974,Z1977,Z1977⟩,(R u63 Z2840 63)⟩,⟨⟨(R u28 Z566 28),Z4922,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1195,Z5494,Z1195,Z1195⟩,⟨Z2220,Z7257,Z2220,Z2220⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3795,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z770 32),Z5099,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u63 (R u32 Z1563 32) 63),Z5804,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨Z2449,Z7773,Z2449,Z2449⟩⟩,⟨⟨(R u7 Z306 7),Z4350,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z938,Z5299,Z938,Z938⟩,⟨(R u100 Z1859 100),(R Z6854 u116 116),(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2671⟩,⟨⟨Z482,Z4795,Z482,Z482⟩,⟨(R Z1073 u69 69),Z5409,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u71 Z2023 71),Z7006,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2884⟩,⟨⟨(R Z598 u92 92),Z4956,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1231,(R Z5549 u124 124),Z1231,Z1231⟩,⟨Z2254,Z7308,Z2254,Z2254⟩,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4042 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z809 u96 96),Z5179,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u1 Z1666 1),Z5832,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2487,(R Z7794 u116 116),Z2487,Z2487⟩⟩,⟨⟨(R u71 Z331 71),(R Z4615 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z969,Z5329,Z969,Z969⟩,⟨Z1900,Z6894,Z1900,Z1900⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨Z518,Z4854,Z518,Z518⟩,⟨Z1114,Z5456,Z1114,Z1114⟩,⟨(R u57 Z2093 57),Z7071,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z647 u69 69),Z5015,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R (R (R Z1313 u25 25) u30 30) u58 58) u154 154),Z5713,(R (R (R (R Z1313 u25 25) u30 30) u58 58) u154 154),(R (R (R (R Z1313 u25 25) u30 30) u58 58) u154 154)⟩,⟨Z2295,(R Z7456 u104 104),Z2295,Z2295⟩,Z3472⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4215,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z877,Z5205,Z877,Z877⟩,⟨Z1746,(R Z5864 u124 124),Z1746,Z1746⟩,Z2563⟩,⟨⟨(R u71 Z365 71),Z4733,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z985 28),(R Z5371 u124 124),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1931,Z6931,Z1931,Z1931⟩,(R u126 Z2807 126)⟩,⟨⟨Z545,Z4883,Z545,Z545⟩,⟨(R u7 Z1146 7),Z5475,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2183 u105 105) u122 122),(R Z7143 u116 116),(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,(R u28 Z3091 28)⟩,⟨⟨Z689,(R Z5045 u124 124),Z689,Z689⟩,⟨(R u28 Z1398 28),Z5755,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2347 u105 105) u125 125),(R Z7517 u104 104),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3586,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z702 u94 94),(R Z5054 u124 124),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u28 Z1404 28),Z5762,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u126 Z2386 126),Z7532,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4243,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z888,Z5213,Z888,Z888⟩,⟨(R u100 Z1753 100),Z6716,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨⟨(R u1 Z389 1),Z4745,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z990 28),Z5377,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6937,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u126 Z2816 126)⟩,⟨⟨Z553,Z4891,Z553,Z553⟩,⟨(R u71 Z1163 71),Z5481,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2189,(R Z7163 u104 104),Z2189,Z2189⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z739 71),Z5085,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u89 Z1484 89),(R Z5784 u124 124),(R u89 Z1484 89),(R u89 Z1484 89)⟩,⟨(R u63 Z2418 63),Z7653,(R u63 Z2418 63),(R u63 Z2418 63)⟩⟩,⟨⟨Z291,Z4299,Z291,Z291⟩,⟨Z910,Z5273,Z910,Z910⟩,⟨(R u100 Z1794 100),Z6789,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R Z2635 u179 179)⟩,⟨⟨Z467,Z4777,Z467,Z467⟩,⟨Z1049,(R Z5395 u124 124),Z1049,Z1049⟩,⟨(R u7 Z1990 7),Z6979,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2857⟩,⟨⟨Z579,Z4941,Z579,Z579⟩,⟨Z1201,Z5500,Z1201,Z1201⟩,⟨(R (R Z2238 u105 105) u123 123),(R Z7263 u116 116),(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z785,Z5148,Z785,Z785⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5814 u124 124),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2454,Z7779,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z315 7),Z4539,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z945,Z5313,Z945,Z945⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z6872 u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,Z2681⟩,⟨⟨Z487,Z4803,Z487,Z487⟩,⟨Z1079,Z5420,Z1079,Z1079⟩,⟨Z2044,(R Z7022 u104 104),Z2044,Z2044⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨Z620,Z4962,Z620,Z620⟩,⟨(R u121 (R u89 Z1268 89) 121),Z5568,(R u121 (R u89 Z1268 89) 121),(R u121 (R u89 Z1268 89) 121)⟩,⟨Z2269,Z7337,Z2269,Z2269⟩,Z3422⟩⟩,⟨⟨⟨Z162,Z4098,Z162,Z162⟩,⟨(R u1 Z823 1),(R Z5188 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),Z5840,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2502 u104 104),(R Z7828 u116 116),(R Z2502 u104 104),(R Z2502 u104 104)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4666 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z974,Z5336,Z974,Z974⟩,⟨Z1909,(R Z6899 u116 116),Z1909,Z1909⟩,Z2749⟩,⟨⟨Z525,Z4863,Z525,Z525⟩,⟨(R Z1126 u94 94),(R Z5462 u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2136,Z7079,Z2136,Z2136⟩,(R u57 Z3020 57)⟩,⟨⟨Z654,Z5025,Z654,Z654⟩,⟨(R u28 Z1347 28),Z5734,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7463 u104 104),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z707 7),Z5067,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u28 Z1410 28),Z5768,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u126 Z2393 126),(R Z7537 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z265,Z4254,Z265,Z265⟩,⟨Z895,Z5218,Z895,Z895⟩,⟨Z1757,(R Z6726 u104 104),Z1757,Z1757⟩,(R (R (R Z2608 u113 113) u116 116) u122 122)⟩,⟨⟨(R u65 Z418 65),Z4751,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1008,Z5382,Z1008,Z1008⟩,⟨Z1968,(R Z6944 u116 116),Z1968,Z1968⟩,Z2826⟩,⟨⟨Z557,(R Z4899 u124 124),Z557,Z557⟩,⟨(R u71 Z1171 71),Z5485,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2200,Z7198,Z2200,Z2200⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨Z35,Z3706,Z35,Z35⟩,⟨(R u71 Z746 71),Z5092,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5793,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2429,(R Z7673 u104 104),Z2429,Z2429⟩⟩,⟨⟨(R Z295 u69 69),(R Z4306 u124 124),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z914,Z5281,Z914,Z914⟩,⟨Z1803,Z6823,Z1803,Z1803⟩,(R (R Z2662 u113 113) u116 116)⟩,⟨⟨Z473,Z4788,Z473,Z473⟩,⟨Z1056,Z5400,Z1056,Z1056⟩,⟨(R u7 Z1996 7),Z6986,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2872 u127 127)⟩,⟨⟨Z587,Z4945,Z587,Z587⟩,⟨Z1215,(R Z5506 u124 124),Z1215,Z1215⟩,⟨Z2242,(R Z7278 u104 104),Z2242,Z2242⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z797,(R Z5163 u124 124),Z797,Z797⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5820,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2472,Z7786,Z2472,Z2472⟩⟩,⟨⟨(R u71 Z320 71),Z4567,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z952,Z5319,Z952,Z952⟩,⟨Z1879,Z6886,Z1879,Z1879⟩,(R Z2690 u36 36)⟩,⟨⟨Z491,Z4807,Z491,Z491⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5425,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R Z2052 u36 36),(R Z7036 u116 116),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2913⟩,⟨⟨Z631,Z4973,Z631,Z631⟩,⟨(R u121 (R u89 Z1276 89) 121),Z5578,(R u121 (R u89 Z1276 89) 121),(R u121 (R u89 Z1276 89) 121)⟩,⟨Z2275,Z7400,Z2275,Z2275⟩,Z3430⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4131,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u65 Z849 65),Z5198,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1734 u36 36),Z5847,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2506 u104 104),(R Z7849 u116 116),(R Z2506 u104 104),(R Z2506 u104 104)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4686 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z978 28),Z5364,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1920 u69 69),Z6911,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R (R Z2767 u113 113) u125 125)⟩,⟨⟨Z532,Z4869,Z532,Z532⟩,⟨(R u7 Z1132 7),Z5467,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7119,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5034 u124 124),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u89 Z1379 89),Z5740,(R u89 Z1379 89),(R u89 Z1379 89)⟩,⟨Z2325,(R Z7484 u116 116),Z2325,Z2325⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z716 7),Z5077,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u28 Z1414 28),(R Z5772 u124 124),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2402,Z7599,Z2402,Z2402⟩⟩,⟨⟨Z270,Z4274,Z270,Z270⟩,⟨Z902,Z5260,Z902,Z902⟩,⟨Z1779,Z6739,Z1779,Z1779⟩,Z2613⟩,⟨⟨(R u89 (R u65 Z430 65) 89),Z4761,(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5386,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R Z1974 u104 104),Z6955,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u63 Z2834 63)⟩,⟨⟨(R u28 Z563 28),Z4914,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1182,Z5490,Z1182,Z1182⟩,⟨(R Z2212 u171 171),Z7223,(R Z2212 u171 171),(R Z2212 u171 171)⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z754,Z5096,Z754,Z754⟩,⟨(R u63 (R u32 Z1557 32) 63),Z5798,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨Z2438,Z7701,Z2438,Z2438⟩⟩,⟨⟨(R u7 Z302 7),Z4334,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z924,Z5294,Z924,Z924⟩,⟨(R u100 Z1846 100),Z6848,(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2667⟩,⟨⟨Z479,Z4792,Z479,Z479⟩,⟨Z1067,Z5405,Z1067,Z1067⟩,⟨(R u71 Z2019 71),Z7002,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z2876 u127 127)⟩,⟨⟨(R Z595 u92 92),Z4949,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1227,Z5545,Z1227,Z1227⟩,⟨Z2248,Z7296,Z2248,Z2248⟩,Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3990,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z806,Z5174,Z806,Z806⟩,⟨(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R Z5826 u124 124),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7791,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4582 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z966,Z5323,Z966,Z966⟩,⟨Z1897,Z6890,Z1897,Z1897⟩,Z2731⟩,⟨⟨Z514,(R Z4811 u124 124),Z514,Z514⟩,⟨Z1105,(R Z5429 u124 124),Z1105,Z1105⟩,⟨(R u57 Z2086 57),Z7059,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z2928 u104 104)⟩,⟨⟨Z641,Z5007,Z641,Z641⟩,⟨(R u89 Z1282 89),Z5708,(R u89 Z1282 89),(R u89 Z1282 89)⟩,⟨(R u100 Z2283 100),Z7428,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3447⟩⟩,⟨⟨⟨Z184,(R Z4183 u124 124),Z184,Z184⟩,⟨Z871,Z5202,Z871,Z871⟩,⟨(R u100 Z1741 100),(R Z5855 u124 124),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u57 Z2524 57)⟩,⟨⟨(R u71 Z361 71),(R Z4714 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z982,Z5368,Z982,Z982⟩,⟨Z1924,Z6923,Z1924,Z1924⟩,(R u126 Z2800 126)⟩,⟨⟨Z541,(R Z4874 u124 124),Z541,Z541⟩,⟨(R u7 Z1141 7),(R Z5471 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2175,(R Z7140 u104 104),Z2175,Z2175⟩,(R u57 Z3034 57)⟩,⟨⟨Z680,Z5042,Z680,Z680⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5748 u124 124),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R (R Z2344 u105 105) u125 125),(R Z7510 u116 116),(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z723 7),Z5081,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1469 u25 25) u30 30) u61 61) u157 157),(R Z5777 u124 124),(R (R (R (R Z1469 u25 25) u30 30) u61 61) u157 157),(R (R (R (R Z1469 u25 25) u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2409 63),Z7604,(R u63 Z2409 63),(R u63 Z2409 63)⟩⟩,⟨⟨Z287,Z4290,Z287,Z287⟩,⟨Z906,Z5268,Z906,Z906⟩,⟨(R Z1790 u36 36),(R Z6762 u116 116),(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2621⟩,⟨⟨Z453,Z4768,Z453,Z453⟩,⟨Z1027,Z5391,Z1027,Z1027⟩,⟨(R u7 Z1981 7),Z6975,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2848⟩,⟨⟨Z573,Z4932,Z573,Z573⟩,⟨(R u32 Z1196 32),Z5495,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2222,Z7258,Z2222,Z2222⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z771,(R Z5100 u124 124),Z771,Z771⟩,⟨(R u63 Z1566 63),(R Z5805 u124 124),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2450 u127 127),(R Z7774 u116 116),(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u7 Z308 7),Z4351,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z940,(R Z5301 u124 124),Z940,Z940⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z6855,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,Z2673⟩,⟨⟨Z483,Z4796,Z483,Z483⟩,⟨(R Z1074 u69 69),(R Z5410 u124 124),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z2024 u104 104),(R Z7007 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z2885⟩,⟨⟨Z599,Z4958,Z599,Z599⟩,⟨(R Z1232 u96 96),Z5555,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2255,Z7314,Z2255,Z2255⟩,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4058,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z810 u96 96),Z5180,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u1 Z1668 1),(R Z5833 u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2490,Z7795,Z2490,Z2490⟩⟩,⟨⟨(R u71 Z332 71),Z4650,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z970,Z5330,Z970,Z970⟩,⟨Z1902,Z6895,Z1902,Z1902⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨Z519,(R Z4857 u124 124),Z519,Z519⟩,⟨Z1115,Z5457,Z1115,Z1115⟩,⟨(R u57 Z2095 57),Z7073,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z650 u69 69),Z5016,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u89 Z1322 89),(R Z5715 u124 124),(R u89 Z1322 89),(R u89 Z1322 89)⟩,⟨Z2306,Z7457,Z2306,Z2306⟩,Z3488⟩⟩,⟨⟨⟨Z188,Z4227,Z188,Z188⟩,⟨Z879,(R Z5206 u124 124),Z879,Z879⟩,⟨(R u100 Z1749 100),(R Z5866 u124 124),(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2564⟩,⟨⟨(R u71 Z366 71),Z4735,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z986,Z5373,Z986,Z986⟩,⟨Z1937,Z6932,Z1937,Z1937⟩,(R u126 Z2809 126)⟩,⟨⟨Z546,Z4884,Z546,Z546⟩,⟨(R u7 Z1148 7),Z5476,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2185 u105 105) u122 122),Z7144,(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z691,Z5047,Z691,Z691⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5757,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u126 Z2377 126),Z7518,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3547⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41037 ok41037)
