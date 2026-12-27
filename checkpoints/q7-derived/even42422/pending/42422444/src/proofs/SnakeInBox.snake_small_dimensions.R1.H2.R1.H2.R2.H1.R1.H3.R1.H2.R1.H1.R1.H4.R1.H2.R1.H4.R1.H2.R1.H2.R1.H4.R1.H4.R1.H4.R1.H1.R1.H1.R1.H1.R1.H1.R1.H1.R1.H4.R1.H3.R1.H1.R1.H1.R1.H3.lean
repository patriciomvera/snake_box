import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s37746 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473785) (lf 7969930269934786052116) (lf 90117)) (node (lf 125905692565667) (lf 15435874344) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107668971721) (lf 116556688998484) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676909) (lf 1103509463195516966) (lf 15906676909) (lf 15906676909))) (node (node (lf 352267) (lf 102261695397899) (lf 792718201510559770) (lf 352267)) (node (lf 103915460010125) (lf 94566456573996) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229187940496) (lf 15033417824) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1693419988264583272) (lf 1103509465611436106) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14026940553) (lf 774704903586414620) (lf 936849888703545382) (lf 14026940553)) (node (lf 12819259559) (lf 1008908577555529786) (lf 12819259559) (lf 12819259559)) (node (lf 6510321741) (lf 1130485979237498892) (lf 6510321741) (lf 6510321741)) (node (lf 3326221) (lf 8560027915313891016712) (lf 3326221) (lf 3326221))) (node (node (lf 711654513434574986) (lf 1035913684658733084) (lf 1044953873154637912) (lf 711654513434574986)) (node (lf 9445602264933595545776) (lf 1008916274136957000) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029942616135) (lf 1130500273828397082) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440961) (lf 8560027917512914272268) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597573) (lf 112159246352395) (lf 936831191234117654) (lf 1597573)) (node (lf 15503581351) (lf 9150422824656682041388) (lf 15503581351) (lf 15503581351)) (node (lf 112163810721930) (lf 136353669906516) (lf 112163810721930) (lf 112163810721930)) (node (lf 131407076245678) (lf 1103486374122078256) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 95118293049477) (lf 1138774) (lf 972874282441244704) (lf 95118293049477)) (node (lf 7449468967) (lf 112157300195380) (lf 7449468967) (lf 7449468967)) (node (lf 12544308438262711230484) (lf 137997837049864) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1007725) (lf 5534653800828964536328) (lf 1007725) (lf 1007725))) (node (node (lf 14161207443) (lf 102265050841116) (lf 792726997603581994) (lf 14161207443)) (node (lf 1531963) (lf 12483117114) (lf 1531963) (lf 1531963)) (node (lf 6510272543) (lf 1130517865075179532) (lf 6510272543) (lf 6510272543)) (node (lf 3195163) (lf 792708305905909768) (lf 3195163) (lf 3195163))) (node (node (lf 103914386137229) (lf 5771788328) (lf 1044949469739221062) (lf 103914386137229)) (node (lf 15369576643) (lf 13422805064) (lf 15369576643) (lf 15369576643)) (node (lf 1108016365787996386) (lf 16443179040) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3342667) (lf 1044912086343794700) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409392645) (lf 109960223064104) (lf 7674638250666331865110) (lf 1409392645)) (node (lf 58827831877675) (lf 8412634126500250615852) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898132620) (lf 1117018059967332438) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007267) (lf 16443179078) (lf 2007267) (lf 2007267))) (node (node (lf 647215) (lf 1035953267949748324) (lf 828753601907441700) (lf 647215)) (node (lf 91880723694654925561987088) (lf 123151745499188) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332287348821) (lf 1103464381204840456) (lf 53332287348821) (lf 53332287348821)) (node (lf 1941693) (lf 7453151213295266594824) (lf 1941693) (lf 1941693))) (node (node (lf 10256777031044682629126) (lf 918820093004709916) (lf 101166881488944) (lf 10256777031044682629126)) (node (lf 9224227823600260169882) (lf 1116998268757917760) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944727638820388896) (lf 138001058529300) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3326247) (lf 8781695088973470040072) (lf 3326247) (lf 3326247))) (node (node (lf 516127) (lf 109956934729768) (lf 516127) (lf 516127)) (node (lf 1026937276696379524) (lf 1008918473160212556) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 66527500509225) (lf 1130496975964553252) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359067) (lf 8559982885914686996500) (lf 3359067) (lf 3359067)))) (node (node (node (lf 581639) (lf 1116987273641295879) (lf 7674755344256643710998) (lf 581639)) (node (lf 26941055131685) (lf 1035922479141044268) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 15301640282) (lf 1712209) (lf 1712209)) (node (lf 958549) (lf 1130522266477199422) (lf 958549) (lf 958549))) (node (node (lf 7600842271574581133446) (lf 16644137080) (lf 972878685588357156) (lf 7600842271574581133446)) (node (lf 1532083) (lf 7527136375461634375738) (lf 1532083) (lf 1532083)) (node (lf 15101272265) (lf 134699301781512) (lf 15101272265) (lf 15101272265)) (node (lf 3252619) (lf 693629111553441800) (lf 3252619) (lf 3252619))) (node (node (lf 101165137297544) (lf 1035913683047989276) (lf 8781587024572645507120) (lf 101165137297544)) (node (lf 12953575599) (lf 918844281186779208) (lf 12953575599) (lf 12953575599)) (node (lf 15504007363) (lf 1130500273559961622) (lf 15504007363) (lf 15504007363)) (node (lf 3326257) (lf 675616912067182604) (lf 3326257) (lf 3326257))) (node (node (lf 11208532131) (lf 7114244136) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745223) (lf 136353133035596) (lf 57730333745223) (lf 57730333745223)) (node (lf 61030076801067) (lf 1103512761596231716) (lf 61030076801067) (lf 61030076801067)) (node (lf 3359083) (lf 792714902975676436) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548871) (lf 3219847) (lf 693636808134836246) (lf 548871)) (node (lf 1026915284114751620) (lf 1032232) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044953874766045320) (lf 9150593983432754987092) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 61030076833871) (lf 1130500274902138922) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1400971) (lf 102263910547514) (lf 909811792090808346) (lf 1400971)) (node (lf 8707709976289488486540) (lf 12482723892) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839151171) (lf 125352782151780) (lf 5839151171) (lf 5839151171)) (node (lf 141303956185305) (lf 1103500669920936016) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1543675923) (lf 9150359765465805717532) (lf 909818389160575014) (lf 1543675923)) (node (lf 16577454231) (lf 1008908577555562554) (lf 16577454231) (lf 16577454231)) (node (lf 6241755165) (lf 1130493675819008012) (lf 6241755165) (lf 6241755165)) (node (lf 3260687) (lf 828753600028393480) (lf 3260687) (lf 3260687))) (node (node (lf 1286173) (lf 10470015004) (lf 1044939574134489150) (lf 1286173)) (node (lf 1153027620096901296) (lf 1008916274808094792) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 61029808365607) (lf 137999044624410) (lf 61029808365607) (lf 61029808365607)) (node (lf 3162439) (lf 7453250294686092181516) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597575) (lf 774704907143184412) (lf 828752501456273430) (lf 1597575)) (node (lf 57727112241189) (lf 864785693569187884) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388921869) (lf 125351037190230) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 1103492971191943216) (lf 974947) (lf 974947))) (node (node (lf 7526974222789667537028) (lf 123154362794074) (lf 127555697704992) (lf 7526974222789667537028)) (node (lf 12819243183) (lf 116554273030196) (lf 12819243183) (lf 12819243183)) (node (lf 14832836821) (lf 134701181263908) (lf 14832836821) (lf 14832836821)) (node (lf 2105595) (lf 6124949611188743929864) (lf 2105595) (lf 2105595))) (node (node (lf 1220629) (lf 105563585773596) (lf 1044936280029069354) (lf 1220629)) (node (lf 32439015923739) (lf 12483280954) (lf 32439015923739) (lf 32439015923739)) (node (lf 8523571231) (lf 1044912087619141644) (lf 8523571231) (lf 8523571231)) (node (lf 3490077) (lf 909828288926007304) (lf 3490077) (lf 3490077))) (node (node (lf 990895282651873420) (lf 8456142888) (lf 1071984262045827142) (lf 990895282651873420)) (node (lf 14295867593) (lf 8412670172889455689804) (lf 14295867593) (lf 14295867593)) (node (lf 1108016365787996326) (lf 16844898336) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3244369) (lf 675621310113693716) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074084997) (lf 9060433960) (lf 909828289865531414) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 918828890439909420) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 663631) (lf 868438) (lf 663631) (lf 663631)) (node (lf 2023635) (lf 134704134553680) (lf 2023635) (lf 2023635))) (node (node (lf 1302673) (lf 125353654730852) (lf 8781397866791225835556) (lf 1302673)) (node (lf 106114751783085) (lf 1026943867054456884) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769431) (lf 137997836353544) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800639) (lf 8781316786604770230280) (lf 8523800639) (lf 8523800639))) (node (node (lf 1237139) (lf 954848888681562140) (lf 1044936280431722544) (lf 1237139)) (node (lf 12953559213) (lf 1008911876761583680) (lf 12953559213) (lf 12953559213)) (node (lf 123709823844560) (lf 1130517865612050452) (lf 123709823844560) (lf 123709823844560)) (node (lf 3195179) (lf 6051198665889813790732) (lf 3195179) (lf 3195179))) (node (node (lf 104464276209814) (lf 112156226453544) (lf 104464276209814) (lf 104464276209814)) (node (lf 47833655337027) (lf 13690945612) (lf 47833655337027) (lf 47833655337027)) (node (lf 128108608659657) (lf 134702523777060) (lf 128108608659657) (lf 128108608659657)) (node (lf 3318163) (lf 972858889278324756) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 105562444922932) (lf 8560226081394077073430) (lf 1122313)) (node (lf 59926672416781) (lf 8412724198492798189612) (lf 59926672416781) (lf 59926672416781)) (node (lf 12396644407632502292496) (lf 868442) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007253) (lf 134703730999366) (lf 2007253) (lf 2007253))) (node (node (lf 3288473613) (lf 85765396955164) (lf 7969930278730879074340) (lf 3288473613)) (node (lf 12550824083) (lf 864793390150582330) (lf 12550824083) (lf 12550824083)) (node (lf 6241869899) (lf 1103496267042521096) (lf 6241869899) (lf 6241869899)) (node (lf 3350935) (lf 7453178234893030866952) (lf 3350935) (lf 3350935))) (node (node (lf 118759605043336) (lf 1026906483659063324) (lf 972881985465417790) (lf 118759605043336)) (node (lf 864796144299262110) (lf 954873077937373256) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 107598678076773038304280612) (lf 134700241305622) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473717) (lf 7674521151578461880332) (lf 3473717) (lf 3473717))) (node (node (lf 11476983971) (lf 126450683035688) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852041) (lf 1026937269984608340) (lf 48933703852041) (lf 48933703852041)) (node (lf 109412288176133265261609002) (lf 1130500274633703462) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3244399) (lf 101165002440724) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 286739) (lf 3441021) (lf 7674539171474529533974) (lf 286739)) (node (lf 1368103) (lf 94565113954348) (lf 1368103) (lf 1368103)) (node (lf 58829979607107) (lf 9150611997831264501844) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438291535) (lf 1130514568553513002) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 42333143932933) (lf 105561572507659) (lf 7969930273233320935450) (lf 42333143932933)) (node (lf 3288719403) (lf 109956934729780) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 126452293779558) (lf 14295916691) (lf 14295916691)) (node (lf 9445854497302812229816) (lf 1130534362313244752) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3422773267) (lf 85767947190300) (lf 1071947978161831974) (lf 3422773267)) (node (lf 1107989974287270038) (lf 102263037837370) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 15101304989) (lf 1130500272888872972) (lf 15101304989) (lf 15101304989)) (node (lf 3227925) (lf 8560036922513145774088) (lf 3227925) (lf 3227925))) (node (node (lf 15944730714125) (lf 94564040146984) (lf 7969930293024530235454) (lf 15944730714125)) (node (lf 5570650179) (lf 8486529204579442917448) (lf 5570650179) (lf 5570650179)) (node (lf 108203214782563847118798918) (lf 1130531060154433562) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293511) (lf 792710504929165324) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335443) (lf 85771235835932) (lf 828753600967917590) (lf 1335443)) (node (lf 26940786647049) (lf 900814489246040108) (lf 26940786647049) (lf 26940786647049)) (node (lf 14832738507) (lf 8456454230) (lf 14832738507) (lf 14832738507)) (node (lf 1007699) (lf 1103500667773452336) (lf 1007699) (lf 1007699))) (node (node (lf 253969) (lf 7114276871) (lf 118753161953312) (lf 253969)) (node (lf 16040452267) (lf 1117009263874179124) (lf 16040452267) (lf 16040452267)) (node (lf 5973401671) (lf 16845283398) (lf 5973401671) (lf 5973401671)) (node (lf 2105589) (lf 630578719320277000) (lf 2105589) (lf 2105589))) (node (node (lf 14295408787) (lf 900805694495195164) (lf 972870983906541610) (lf 14295408787)) (node (lf 105016045559979) (lf 9150485886046581620800) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843297) (lf 1103472078591655956) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 1071957875511640072) (lf 3277089) (lf 3277089))) (node (node (lf 2214846487) (lf 12482723880) (lf 8560262142076933308496) (lf 2214846487)) (node (lf 15369576581) (lf 9150539935839179931724) (lf 15369576581) (lf 15369576581)) (node (lf 57731273498697) (lf 138002668584992) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391829) (lf 675621312663830548) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1155205) (lf 126453166161960) (lf 855766397270605846) (lf 1155205)) (node (lf 102816082665643) (lf 9150539918246993887276) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731147) (lf 1032278) (lf 7449731147) (lf 7449731147)) (node (lf 2056371) (lf 138004280049768) (lf 2056371) (lf 2056371))) (node (node (lf 1433739) (lf 1117019160754192486) (lf 828759099465662500) (lf 1433739)) (node (lf 97318457409680) (lf 1117018059967332404) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526426865737) (lf 1130494775062216712) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249018049) (lf 6124994647185017716744) (lf 17249018049) (lf 17249018049))) (node (node (lf 14563860629) (lf 8486457122796149047324) (lf 7969849220534656024624) (lf 14563860629)) (node (lf 69823350956091) (lf 1035933475868033088) (lf 69823350956091) (lf 69823350956091)) (node (lf 1153045214430691536) (lf 1130534358286712852) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3391789) (lf 828743704692031500) (lf 3391789) (lf 3391789))) (node (node (lf 10625612834976808796176) (lf 1117004865827602472) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98530627489893313900199942) (lf 1008918473831350348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108541542600) (lf 134701180829732) (lf 128108541542600) (lf 128108541542600)) (node (lf 3424613) (lf 828752501322055700) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9740205138888510980100) (lf 1138740) (lf 101165404782618) (lf 9740205138888510980100)) (node (lf 103915728511147) (lf 125355869110316) (lf 103915728511147) (lf 103915728511147)) (node (lf 123709085573321) (lf 1032282) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523800679) (lf 134704670638150) (lf 8523800679) (lf 8523800679))) (node (node (lf 5435957257) (lf 85767947091996) (lf 8781415882289246978086) (lf 5435957257)) (node (lf 1387172460461588500) (lf 918836584605384762) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6107521051) (lf 1103509461182251016) (lf 6107521051) (lf 6107521051)) (node (lf 3227913) (lf 972852292208558088) (lf 3227913) (lf 3227913))) (node (node (lf 50031738740763) (lf 85770363420700) (lf 118759604551750) (lf 50031738740763)) (node (lf 175926223028256) (lf 116561655005256) (lf 175926223028256) (lf 175926223028256)) (node (lf 15638241507) (lf 1130522263792844822) (lf 15638241507) (lf 15638241507)) (node (lf 3391803) (lf 693631313126834188) (lf 3391803) (lf 3391803))) (node (node (lf 8338730055520019054755) (lf 8456454184) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99135754527527676485877768) (lf 1117009263874195540) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1941613) (lf 134701315047462) (lf 1941613) (lf 1941613)) (node (lf 3359091) (lf 7674701299961603538964) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 765694402843901974) (lf 1106053)) (node (lf 10847144907794660253702) (lf 7084387488397454164012) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 99740291233317385788735498) (lf 1035944470984310868) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040902862) (lf 1130531061228175402) (lf 16040902862) (lf 16040902862))) (node (node (lf 81000834017446539126980612) (lf 123154362794070) (lf 91264163037216) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 954875276826345524) (lf 3154468903) (lf 3154468903)) (node (lf 51133264076821) (lf 16643981418) (lf 51133264076821) (lf 51133264076821)) (node (lf 1007723) (lf 1130534362850115672) (lf 1007723) (lf 1007723))) (node (node (lf 12013707411) (lf 1116978477548339228) (lf 8781587019075087368230) (lf 12013707411)) (node (lf 1581241) (lf 125356808634426) (lf 1581241) (lf 1581241)) (node (lf 6510305367) (lf 134699570216972) (lf 6510305367) (lf 6510305367)) (node (lf 3277079) (lf 7010528434717234380808) (lf 3277079) (lf 3277079))) (node (node (lf 10478164980977407000588) (lf 11543085096) (lf 972888576092618822) (lf 10478164980977407000588)) (node (lf 1859779) (lf 13422641224) (lf 1859779) (lf 1859779)) (node (lf 131407277777063) (lf 137999849668640) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195211) (lf 936849886958714892) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1089541) (lf 94567328481320) (lf 765694404723032086) (lf 1089541)) (node (lf 10920940892388331929636) (lf 900814491930394668) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14027432077) (lf 15033172054) (lf 14027432077) (lf 14027432077)) (node (lf 679987) (lf 1103512762401538096) (lf 679987) (lf 679987))) (node (node (lf 253959) (lf 136348770959450) (lf 972891874627551264) (lf 253959)) (node (lf 1450033) (lf 126450683002932) (lf 1450033) (lf 1450033)) (node (lf 7986667591) (lf 1103458883646619656) (lf 7986667591) (lf 7986667591)) (node (lf 2007277) (lf 6493920521460625080328) (lf 2007277) (lf 2007277))) (node (node (lf 14295408773) (lf 918820091930968092) (lf 7969903260431649685546) (lf 14295408773)) (node (lf 9224227824150620029098) (lf 116561118134336) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288929) (lf 1130496974890811412) (lf 6510288929) (lf 6510288929)) (node (lf 3211559) (lf 1071931485487415304) (lf 3211559) (lf 3211559))) (node (node (lf 4228112411) (lf 1026926274868150312) (lf 4228112411) (lf 4228112411)) (node (lf 15369674885) (lf 112157300277324) (lf 15369674885) (lf 15369674885)) (node (lf 57731273269289) (lf 138004279394336) (lf 57731273269289) (lf 57731273269289)) (node (lf 3359063) (lf 828747003763834900) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1105927) (lf 9329164328) (lf 936831191234428950) (lf 1105927)) (node (lf 837765199746654346) (lf 11543429164) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14027448523) (lf 15033172058) (lf 14027448523) (lf 14027448523)) (node (lf 9224480056518695862450) (lf 138001460543550) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695879) (lf 1106026) (lf 7969786163542802956324) (lf 1695879)) (node (lf 1466419) (lf 136347495776308) (lf 1466419) (lf 1466419)) (node (lf 15101272277) (lf 134702523547656) (lf 15101272277) (lf 15101272277)) (node (lf 3187075) (lf 7453160220494521352200) (lf 3187075) (lf 3187075))) (node (node (lf 12416360585) (lf 954848891365916700) (lf 7674755358550294872112) (lf 12416360585)) (node (lf 96114251527134608856825886) (lf 136352327729216) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7181492323) (lf 1130493676490096662) (lf 7181492323) (lf 7181492323)) (node (lf 3211569) (lf 7674512144379207122956) (lf 3211569) (lf 3211569))) (node (node (lf 1335331) (lf 14227767336) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 125358016593996) (lf 1646665) (lf 1646665)) (node (lf 61030211084363) (lf 1103496268921569316) (lf 61030211084363) (lf 61030211084363)) (node (lf 3359079) (lf 828753600833699860) (lf 3359079) (lf 3359079)))) (node (node (node (lf 900799099506311300) (lf 102263910252602) (lf 6493992588950267789338) (lf 900799099506311300)) (node (lf 130303739125925) (lf 9150620983040286703660) (lf 130303739125925) (lf 130303739125925)) (node (lf 8265082710607389065360) (lf 126458870415456) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2040055) (lf 1103496271471706186) (lf 2040055) (lf 2040055))) (node (node (lf 9731940489) (lf 1116978477548240924) (lf 8560081975002093977638) (lf 9731940489)) (node (lf 12819308695) (lf 918836587021303866) (lf 12819308695) (lf 12819308695)) (node (lf 6241869909) (lf 666609718516678668) (lf 6241869909) (lf 6241869909)) (node (lf 3178765) (lf 828752500516749320) (lf 3178765) (lf 3178765))) (node (node (lf 85232590957989897477251082) (lf 9150611967044938924060) (lf 1044946176573243466) (lf 85232590957989897477251082)) (node (lf 141300197744817) (lf 109958277021768) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638241445) (lf 137999044313114) (lf 15638241445) (lf 15638241445)) (node (lf 3309887) (lf 76970511826956) (lf 3309887) (lf 3309887))) (node (node (lf 55528357437477) (lf 1117015860944044072) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027399305) (lf 1035944469373599828) (lf 14027399305) (lf 14027399305)) (node (lf 7315693645) (lf 1103496269055787046) (lf 7315693645) (lf 7315693645)) (node (lf 3375481) (lf 972858889278636052) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 8560226080294565445652) (lf 155653)) (node (lf 125905692565637) (lf 126452293746728) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311039013001) (lf 8412724220483030745172) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906480301) (lf 1130531060959739942) (lf 15906480301) (lf 15906480301))) (node (node (lf 614411) (lf 102263910383674) (lf 101165405093914) (lf 614411)) (node (lf 6936768500368374268044) (lf 136350985551916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728595) (lf 1117015861346893920) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583256) (lf 1071967769841221706) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14027202705) (lf 774704903854850076) (lf 972878685722574886) (lf 14027202705)) (node (lf 12819259543) (lf 102261695627322) (lf 12819259543) (lf 12819259543)) (node (lf 6510321693) (lf 1130488178260787212) (lf 6510321693) (lf 6510321693)) (node (lf 3162383) (lf 8781388844198808289288) (lf 3162383) (lf 3162383))) (node (node (lf 837756402579759242) (lf 10469851164) (lf 1071975470918910040) (lf 837756402579759242)) (node (lf 1153027620231151800) (lf 109958277054536) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 61029942616103) (lf 138001058578458) (lf 61029942616103) (lf 61029942616103)) (node (lf 3506497) (lf 828753600296828940) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1138823) (lf 9060401163) (lf 972859988789952534) (lf 1138823)) (node (lf 1035923583015338118) (lf 864785692227010604) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113263322349706) (lf 14228111444) (lf 113263322349706) (lf 113263322349706)) (node (lf 131407076245678) (lf 1130507971886301232) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112710479093893) (lf 136348502523990) (lf 12348604448) (lf 112710479093893)) (node (lf 7449600047) (lf 13690830900) (lf 7449600047) (lf 7449600047)) (node (lf 14564368595) (lf 137998776573974) (lf 14564368595) (lf 14564368595)) (node (lf 1007709) (lf 5682227753418909384712) (lf 1007709) (lf 1007709))) (node (node (lf 12013756563) (lf 7822284264148849655836) (lf 7969786166841337839658) (lf 12013756563)) (node (lf 34638576115755) (lf 1116994970223198266) (lf 34638576115755) (lf 34638576115755)) (node (lf 8523620383) (lf 1103500665357533196) (lf 8523620383) (lf 8523620383)) (node (lf 3244315) (lf 7969786148149640167432) (lf 3244315) (lf 3244315))) (node (node (lf 846763051944411276) (lf 123151745187880) (lf 1071971067906097222) (lf 846763051944411276)) (node (lf 14295867587) (lf 954875276960628812) (lf 14295867587) (lf 14295867587)) (node (lf 9076870068535266394278) (lf 16845832224) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490125) (lf 7674755338759085572108) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483134469) (lf 109960491499560) (lf 7969786155846221561878) (lf 2483134469)) (node (lf 58827831894059) (lf 918828889097732140) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695823) (lf 125352782102614) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 12349038662) (lf 2007219) (lf 2007219))) (node (node (lf 81605370723245044590002182) (lf 15301927012) (lf 747687702794911780) (lf 81605370723245044590002182)) (node (lf 11215841098488869093392) (lf 737332) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106603593) (lf 1130485978969063432) (lf 48934106603593) (lf 48934106603593)) (node (lf 1810621) (lf 7674512142180183867400) (lf 1810621) (lf 1810621))) (node (node (lf 1252047976952643590) (lf 112160655638556) (lf 909828291610361904) (lf 1252047976952643590)) (node (lf 12953559227) (lf 1008911876090445888) (lf 12953559227) (lf 12953559227)) (node (lf 123709890961617) (lf 1130507970007253012) (lf 123709890961617) (lf 123709890961617)) (node (lf 3408169) (lf 5534689831825006821388) (lf 3408169) (lf 3408169))) (node (node (lf 10671579287) (lf 13422362664) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276964814980) (lf 1026932871938129996) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 13282128667113555558440) (lf 1103478676735262756) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391835) (lf 101165002129428) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122439) (lf 1116987274916986924) (lf 7969903249436533407766) (lf 1122439)) (node (lf 26941055131661) (lf 94565114265644) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395977) (lf 126450951569498) (lf 53331750395977) (lf 53331750395977)) (node (lf 958517) (lf 1103509464806129726) (lf 958517) (lf 958517))) (node (node (lf 1187857) (lf 1106046) (lf 1044936279626416164) (lf 1187857)) (node (lf 1466531) (lf 7822284280641524072506) (lf 1466531) (lf 1466531)) (node (lf 16711950553) (lf 137997836664840) (lf 16711950553) (lf 16711950553)) (node (lf 3260675) (lf 6051225685288554807304) (lf 3260675) (lf 3260675))) (node (node (lf 118757323341960) (lf 85769021210652) (lf 8560262124484747264048) (lf 118757323341960)) (node (lf 12953575583) (lf 8265060189303468556360) (lf 12953575583) (lf 12953575583)) (node (lf 15504007331) (lf 134702523662358) (lf 15504007331) (lf 15504007331)) (node (lf 3375413) (lf 6124994649384040972300) (lf 3375413) (lf 3375413))) (node (node (lf 11476967587) (lf 704552) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964745) (lf 13691240524) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076604459) (lf 1130534359360454692) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391851) (lf 7453277320681902964756) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 155659) (lf 3375485) (lf 828747003898052630) (lf 155659)) (node (lf 125355399856260) (lf 864785690750517292) (lf 125355399856260) (lf 125355399856260)) (node (lf 1663051) (lf 1008922873220038740) (lf 1663051) (lf 1663051)) (node (lf 61030076833839) (lf 138001058709546) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1663115) (lf 1026926277485690944) (lf 936833390257684506) (lf 1663115)) (node (lf 8707709974640019669132) (lf 1116994970222805044) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107586627) (lf 136354743648356) (lf 6107586627) (lf 6107586627)) (node (lf 136904835801273) (lf 1130522267685158992) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1812111379) (lf 918820090991247388) (lf 936839987327451174) (lf 1812111379)) (node (lf 16577257623) (lf 1035930175722438714) (lf 16577257623) (lf 16577257623)) (node (lf 105180088500219139439820828) (lf 1130494775330652172) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3293455) (lf 7010510420318724866056) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236565) (lf 864785690750451752) (lf 7674755366246876266558) (lf 18143888236565)) (node (lf 1597507) (lf 123158724870216) (lf 1597507) (lf 1597507)) (node (lf 65428391780423) (lf 1130514567479771162) (lf 65428391780423) (lf 65428391780423)) (node (lf 3211591) (lf 7969759128750899150860) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204363) (lf 837755301926486044) (lf 738672806958759958) (lf 1204363)) (node (lf 26940786663433) (lf 105564659515436) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249124504285802504204) (lf 7114276950) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 974931) (lf 1130514568956166192) (lf 974931) (lf 974931))) (node (node (lf 7527046280383705464964) (lf 123154631229530) (lf 104458302767136) (lf 7527046280383705464964)) (node (lf 16040468655) (lf 1008922871206674484) (lf 16040468655) (lf 16040468655)) (node (lf 14564368533) (lf 137999850315814) (lf 14564368533) (lf 14564368533)) (node (lf 2056429) (lf 6272523563778688778248) (lf 2056429) (lf 2056429))) (node (node (lf 46732801187861) (lf 7527172387765978988572) (lf 7674701312056231444522) (lf 46732801187861)) (node (lf 11585104751532957909034) (lf 900825484362317888) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12913153246644708950046) (lf 1130534357749841932) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3178785) (lf 936849886690279432) (lf 3178785) (lf 3178785))) (node (node (lf 990895282651824268) (lf 102260621656104) (lf 8560226109981379395658) (lf 990895282651824268)) (node (lf 15369609417) (lf 8486457149184428113996) (lf 15369609417) (lf 15369609417)) (node (lf 1108016365720846502) (lf 134703730999328) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3260753) (lf 6051207677487115059220) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1122437) (lf 123154362794024) (lf 936849887629803542) (lf 1122437)) (node (lf 90068884532267570048622602) (lf 954857685043019820) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449747535) (lf 136347495776342) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 138002669437008) (lf 2023603) (lf 2023603))) (node (node (lf 1433745) (lf 15436144742) (lf 6494019616045590200356) (lf 1433745)) (node (lf 106114751766673) (lf 15033172020) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882121) (lf 1103472077786349576) (lf 66526426882121) (lf 66526426882121)) (node (lf 8523735103) (lf 5682272789415183171592) (lf 8523735103) (lf 8523735103))) (node (node (lf 1302679) (lf 954848888949997596) (lf 1071957878195994672) (lf 1302679)) (node (lf 12953559197) (lf 9150593972437638709312) (lf 12953559197) (lf 12953559197)) (node (lf 140752589652184) (lf 1103500665894404116) (lf 140752589652184) (lf 140752589652184)) (node (lf 3244331) (lf 6124985642184786214924) (lf 3244331) (lf 3244331))) (node (node (lf 35736342749213) (lf 1008918473160097832) (lf 35736342749213) (lf 35736342749213)) (node (lf 47834058006599) (lf 1117004865827717196) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835915977) (lf 138001058660388) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490145) (lf 1044916484389994516) (lf 3490145) (lf 3490145)))) (node (node (node (lf 40134925950981) (lf 125353654517812) (lf 8560262110191096102934) (lf 40134925950981)) (node (lf 11068532859376786292772) (lf 1008900881645305900) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12396644407632502259728) (lf 136347495776346) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523817079) (lf 138002265882694) (lf 8523817079) (lf 8523817079))) (node (node (lf 5435957261) (lf 918820090991149084) (lf 8781695104366632828964) (lf 5435957261)) (node (lf 29140480991253) (lf 105565599039546) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241869851) (lf 1130517864806744072) (lf 6241869851) (lf 6241869851)) (node (lf 3383707) (lf 101164196823048) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 1035913683048022044) (lf 1044939579503476798) (lf 1269787)) (node (lf 1581121) (lf 954873078205808712) (lf 1581121) (lf 1581121)) (node (lf 13134604255219359170596) (lf 137998776188950) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3506485) (lf 7969669056758351577100) (lf 3506485) (lf 3506485))) (node (node (lf 12013854883) (lf 7114276904) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874249) (lf 1035944469373567060) (lf 57729796874249) (lf 57729796874249)) (node (lf 109412288176133265261412394) (lf 134702523793446) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3285391) (lf 936849887495585812) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548883) (lf 3473789) (lf 8559982887014198624278) (lf 548883)) (node (lf 10846892702916925472774) (lf 11543150636) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 99739700883462732043010058) (lf 1026937271729553492) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503516619794991923246) (lf 1130517867088445482) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 42334217805837) (lf 13422878792) (lf 8560262112390119358490) (lf 42334217805837)) (node (lf 3288719399) (lf 1008916274136809524) (lf 3288719399) (lf 3288719399)) (node (lf 116562394103954) (lf 136354877866086) (lf 116562394103954) (lf 116562394103954)) (node (lf 9187586568371679461560) (lf 1103509466550960216) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5570256915) (lf 1008892084880834588) (lf 8781559997477323096102) (lf 5570256915)) (node (lf 1107986675349635222) (lf 1008908578226700346) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14832804045) (lf 134702523580428) (lf 14832804045) (lf 14832804045)) (node (lf 3162391) (lf 8781397851398063046664) (lf 3162391) (lf 3162391))) (node (node (lf 18143888187405) (lf 1008900880973791272) (lf 8781587032269226901566) (lf 18143888187405)) (node (lf 6644392003) (lf 125357748158536) (lf 6644392003) (lf 6644392003)) (node (lf 131407277777123) (lf 1130534358689366042) (lf 131407277777123) (lf 131407277777123)) (node (lf 3342663) (lf 7969786150348663422988) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597587) (lf 1008892087498440732) (lf 747680006213517334) (lf 1597587)) (node (lf 57727649128485) (lf 8265042159511796252716) (lf 57727649128485) (lf 57727649128485)) (node (lf 13758980237) (lf 1026943867054456918) (lf 13758980237) (lf 13758980237)) (node (lf 1007667) (lf 1130522265537675312) (lf 1007667) (lf 1007667))) (node (node (lf 385041) (lf 9329000538) (lf 127550328717344) (lf 385041)) (node (lf 12819226791) (lf 6040502324) (lf 12819226791) (lf 12819226791)) (node (lf 5973401623) (lf 138002266234954) (lf 5973401623) (lf 5973401623)) (node (lf 2105581) (lf 5534689829625983565832) (lf 2105581) (lf 2105581))) (node (node (lf 117108525670547) (lf 109961632350236) (lf 1044928579018211370) (lf 117108525670547)) (node (lf 105016045559963) (lf 112163071557696) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510321745) (lf 1130493676355878932) (lf 6510321745) (lf 6510321745)) (node (lf 3326241) (lf 936823494653034504) (lf 3326241) (lf 3326241))) (node (node (lf 4228128799) (lf 1116994970222805032) (lf 8781695128555888640080) (lf 4228128799)) (node (lf 15369674957) (lf 954875279644983372) (lf 15369674957) (lf 15369674957)) (node (lf 57731273498665) (lf 134704670638112) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424597) (lf 7674521155976508391444) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074183301) (lf 1105960) (lf 7674701301061115166742) (lf 11074183301)) (node (lf 102815948431523) (lf 94564040491052) (lf 102815948431523) (lf 102815948431523)) (node (lf 647239) (lf 136347898544214) (lf 647239) (lf 647239)) (node (lf 1859795) (lf 134706147819630) (lf 1859795) (lf 1859795))) (node (node (lf 1695883) (lf 126452897923174) (lf 7010555471708161441828) (lf 1695883)) (node (lf 864788446912544912) (lf 125352782102580) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769417) (lf 1130496974085505032) (lf 66526963769417) (lf 66526963769417)) (node (lf 17248821441) (lf 6493929528659879837704) (lf 17248821441) (lf 17248821441))) (node (node (lf 12416376969) (lf 954848890023739420) (lf 936845484885590064) (lf 12416376969)) (node (lf 69823350956079) (lf 12885770304) (lf 69823350956079) (lf 69823350956079)) (node (lf 1859683) (lf 1130488178931875862) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 7010429357724455305228) (lf 3457325) (lf 3457325))) (node (node (lf 10625756950164884652048) (lf 116554004594728) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98531217785703672605851654) (lf 123158993305676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117020816129425608) (lf 137999715713060) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457381) (lf 738671707447132180) (lf 3457381) (lf 3457381)))) (node (node (node (lf 79791760605864921497911300) (lf 9329164340) (lf 855768595756744730) (lf 79791760605864921497911300)) (node (lf 97318390292621) (lf 9150611975841031946284) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556937) (lf 136347898544218) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523800663) (lf 134705744511046) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288604689) (lf 1008892084880736284) (lf 828759099599880230) (lf 3288604689)) (node (lf 12819308723) (lf 8265060181606887161914) (lf 12819308723) (lf 12819308723)) (node (lf 104576584816600607743361050) (lf 1130531058946473992) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260681) (lf 6125057697579801018376) (lf 3260681) (lf 3260681))) (node (node (lf 50031738707987) (lf 8412724189696705167388) (lf 127555697705030) (lf 50031738707987)) (node (lf 175926222913568) (lf 9150539933640156676168) (lf 175926222913568) (lf 175926222913568)) (node (lf 15906676963) (lf 1103509462121775126) (lf 15906676963) (lf 15906676963)) (node (lf 3440955) (lf 7674539165976971395084) (lf 3440955) (lf 3440955))) (node (node (lf 1351717) (lf 1026943867054456872) (lf 1351717) (lf 1351717)) (node (lf 12101532535098593320968) (lf 116556688965716) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 7315742821) (lf 137999849930790) (lf 7315742821) (lf 7315742821)) (node (lf 3391859) (lf 8560145015501272629268) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 792716001010778134) (lf 1138821)) (node (lf 10847144907794593103878) (lf 837764094731173932) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 927853687049044106) (lf 14227947604) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040902830) (lf 1130534359763107882) (lf 16040902830) (lf 16040902830))) (node (node (lf 81000834017453136398098442) (lf 123151745466379) (lf 93463186325536) (lf 81000834017453136398098442)) (node (lf 4228243499) (lf 112155958018100) (lf 4228243499) (lf 4228243499)) (node (lf 12544308438262711230546) (lf 1032298) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1007707) (lf 1103512766159634536) (lf 1007707) (lf 1007707))) (node (node (lf 14161191059) (lf 7527109337371195686940) (lf 8560262118987189125158) (lf 14161191059)) (node (lf 16711688377) (lf 1035930175990972474) (lf 16711688377) (lf 16711688377)) (node (lf 8523620443) (lf 137998105100300) (lf 8523620443) (lf 8523620443)) (node (lf 3293463) (lf 765686708141637640) (lf 3293463) (lf 3293463))) (node (node (lf 86322065875085) (lf 1116987273641295912) (lf 1044946171204288582) (lf 86322065875085)) (node (lf 14161633475) (lf 1117002666804592712) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288167) (lf 138000118136864) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244363) (lf 1044936278015803404) (lf 3244363) (lf 3244363)))) (node (node (node (lf 872488965) (lf 9328558120) (lf 7674611229068567592982) (lf 872488965)) (node (lf 10920940892388331913224) (lf 7822338316140471222316) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 130306155323533) (lf 1117015860944044118) (lf 130306155323533) (lf 130306155323533)) (node (lf 111830139851395718072385586) (lf 1130534360165761072) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 385031) (lf 9060728922) (lf 1044953867785797664) (lf 385031)) (node (lf 35737416622121) (lf 704564) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839052823) (lf 1130480481410842632) (lf 5839052823) (lf 5839052823)) (node (lf 2007261) (lf 828743704423596040) (lf 2007261) (lf 2007261))) (node (node (lf 954848892909928580) (lf 8265060165114212745244) (lf 8560199070791429079082) (lf 954848892909928580)) (node (lf 9224227824150620029082) (lf 1008911876090413120) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510223393) (lf 1103478675661520916) (lf 6510223393) (lf 6510223393)) (node (lf 3227943) (lf 7969930263337716285448) (lf 3227943) (lf 3227943))) (node (node (lf 253979) (lf 12885426216) (lf 253979) (lf 253979)) (node (lf 1026937276964864194) (lf 13690912844) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 66527500738633) (lf 138004682096672) (lf 66527500738633) (lf 66527500738633)) (node (lf 3178841) (lf 693635711173345300) (lf 3178841) (lf 3178841)))) (node (node (node (lf 73735) (lf 1026915282369413164) (lf 972859988790263830) (lf 73735)) (node (lf 837764100167843978) (lf 1116987273641639980) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040730831) (lf 1117015860944044122) (lf 16040730831) (lf 16040730831)) (node (lf 2007157) (lf 1130514569895690302) (lf 2007157) (lf 2007157))) (node (node (lf 1433759) (lf 1138794) (lf 8560081973902582349860) (lf 1433759)) (node (lf 3959857203) (lf 8456585268) (lf 3959857203) (lf 3959857203)) (node (lf 14564368585) (lf 138001058430984) (lf 14564368585) (lf 14564368585)) (node (lf 3195139) (lf 7674521149379438624776) (lf 3195139) (lf 3195139))) (node (node (lf 14563844233) (lf 85767947468828) (lf 8560199074089963962416) (lf 14563844233)) (node (lf 11732696719620923834398) (lf 12885934144) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15504023779) (lf 1130494776001740822) (lf 15504023779) (lf 15504023779)) (node (lf 3244337) (lf 7969660049559096819724) (lf 3244337) (lf 3244337))) (node (node (lf 2617548835) (lf 1117009263874179112) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852103) (lf 1026932873683042380) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030211084331) (lf 1130517866685792292) (lf 61030211084331) (lf 61030211084331)) (node (lf 3457383) (lf 747678906701889556) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1138699) (lf 1008908577555300359) (lf 828753601236353050) (lf 1138699)) (node (lf 97318390243469) (lf 1035922480751755308) (lf 97318390243469) (lf 97318390243469)) (node (lf 941365585509941392) (lf 15033253984) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023655) (lf 1130517869235929162) (lf 2023655) (lf 2023655))) (node (node (lf 11879456909) (lf 774704901304713244) (lf 855785095410728998) (lf 11879456909)) (node (lf 16577454265) (lf 954865382698156090) (lf 16577454265) (lf 16577454265)) (node (lf 6241869901) (lf 1103463281961631756) (lf 6241869901) (lf 6241869901)) (node (lf 3195149) (lf 7010501413119470108680) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957989897410068490) (lf 1026906485403975708) (lf 972891881070067792) (lf 85232590957989897410068490)) (node (lf 106115557171377) (lf 13422477384) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906676901) (lf 1130493676758532122) (lf 15906676901) (lf 15906676901)) (node (lf 3350935) (lf 972854491231813644) (lf 3350935) (lf 3350935))) (node (node (lf 55528894308389) (lf 15301640232) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638143177) (lf 116555346821204) (lf 15638143177) (lf 15638143177)) (node (lf 7315693613) (lf 1130517866820010022) (lf 7315693613) (lf 7315693613)) (node (lf 3408249) (lf 1044916484390305812) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 8781587009179482718228) (lf 286725)) (node (lf 94569074278532) (lf 868392) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107132035209) (lf 8486511196778003169364) (lf 128107132035209) (lf 128107132035209)) (node (lf 1957999) (lf 1103512761730449446) (lf 1957999) (lf 1957999))) (node (node (lf 1155211) (lf 12483387450) (lf 936849887898239002) (lf 1155211)) (node (lf 8707709976289488486564) (lf 11543756844) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839167571) (lf 126459138850916) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988130267224) (lf 1103512764146368586) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 936845489248239752) (lf 8412490002516081475612) (lf 1044936279760633894) (lf 936845489248239752)) (node (lf 12013854871) (lf 12482953274) (lf 12013854871) (lf 12013854871)) (node (lf 6241820749) (lf 137998104789004) (lf 6241820749) (lf 6241820749)) (node (lf 3211535) (lf 6272640657369000624136) (lf 3211535) (lf 3211535))) (node (node (lf 837755303000948874) (lf 85770363551772) (lf 1071984267011932264) (lf 837755303000948874)) (node (lf 1153027620231151792) (lf 13422510152) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 57731273252903) (lf 1130507970409906202) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522881) (lf 747674508655378444) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1204359) (lf 123154362793995) (lf 1044917583901622294) (lf 1204359)) (node (lf 26940786663461) (lf 864785692495446060) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 1117009264277127252) (lf 1679437) (lf 1679437)) (node (lf 974965) (lf 134701986136112) (lf 974965) (lf 974965))) (node (node (lf 112711552966797) (lf 9060728918) (lf 114361557975072) (lf 112711552966797)) (node (lf 11879702699) (lf 1117004865827602484) (lf 11879702699) (lf 11879702699)) (node (lf 14832804051) (lf 137999045009434) (lf 14832804051) (lf 14832804051)) (node (lf 893021) (lf 630578716770140168) (lf 893021) (lf 893021))) (node (node (lf 14161240211) (lf 864776896402423836) (lf 8560081977201117233194) (lf 14161240211)) (node (lf 34638576115739) (lf 102263037968442) (lf 34638576115739) (lf 34638576115739)) (node (lf 8523571287) (lf 1130522263121756172) (lf 8523571287) (lf 8523571287)) (node (lf 3277083) (lf 8560081958509419560968) (lf 3277083) (lf 3277083))) (node (node (lf 990878240020267148) (lf 426024) (lf 1044953867785797702) (lf 990878240020267148)) (node (lf 15369609411) (lf 954875277229064268) (lf 15369609411) (lf 15369609411)) (node (lf 1071984270166999206) (lf 138001460477984) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3178833) (lf 7969930265536739541004) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9463472261) (lf 112159246352424) (lf 8560081966206000955414) (lf 9463472261)) (node (lf 58827831861283) (lf 112161729380396) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436465227) (lf 15435874390) (lf 5436465227) (lf 5436465227)) (node (lf 2056439) (lf 16845832262) (lf 2056439) (lf 2056439))) (node (node (lf 1187979) (lf 15301959780) (lf 7969741127546529169444) (lf 1187979)) (node (lf 11215908654132681342992) (lf 136347495645236) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426882133) (lf 1130488177992351752) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445858999802391134396) (lf 7969660047360073564168) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1252047977422446598) (lf 9150503880653881835548) (lf 936849889374634032) (lf 1252047977422446598)) (node (lf 12685107373) (lf 105560230543424) (lf 12685107373) (lf 12685107373)) (node (lf 141302345441489) (lf 134700107087892) (lf 141302345441489) (lf 141302345441489)) (node (lf 3457321) (lf 5682263784414951669772) (lf 3457321) (lf 3457321))) (node (node (lf 12819095707) (lf 954875276826345512) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276964864132) (lf 1035940071327088716) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 108807751456828358694338600) (lf 792723702625468452) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178845) (lf 81368558338068) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1237127) (lf 94567329153068) (lf 8560199059796312801302) (lf 1237127)) (node (lf 24741897609229) (lf 11543461932) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553310987325458780586000) (lf 15435874394) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040053) (lf 1130531062570352702) (lf 2040053) (lf 2040053))) (node (node (lf 1140957193) (lf 1032203) (lf 936838887815823396) (lf 1140957193)) (node (lf 1466515) (lf 864793388808405050) (lf 1466515) (lf 1466515)) (node (lf 16711885001) (lf 1103492968507588616) (lf 16711885001) (lf 16711885001)) (node (lf 3285391) (lf 828747002958528520) (lf 3285391) (lf 3285391))) (node (node (lf 118759605059732) (lf 10469687324) (lf 8781623053369664536624) (lf 118759605059732)) (node (lf 12819325103) (lf 918844282260521032) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 138001058545686) (lf 1876069) (lf 1876069)) (node (lf 3391797) (lf 6493929530858903093260) (lf 3391797) (lf 3391797))) (node (node (lf 12013838499) (lf 8456421416) (lf 12013838499) (lf 12013838499)) (node (lf 57729259986953) (lf 116554273046612) (lf 57729259986953) (lf 57729259986953)) (node (lf 58830516477995) (lf 1130496976098770982) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457387) (lf 7674638249566820237332) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 286731) (lf 3391869) (lf 7010456384819777716246) (lf 286731)) (node (lf 1026915284114751620) (lf 918828887084269612) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979623499) (lf 1026937270387376212) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324303) (lf 1130507971483648042) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1155085) (lf 1035933476740448320) (lf 1044919782925189146) (lf 1155085)) (node (lf 8707709976289488437388) (lf 1026926274868150324) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107586579) (lf 15301853284) (lf 6107586579) (lf 6107586579)) (node (lf 9445854497302812360920) (lf 1103509466014089296) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1812127763) (lf 954848888547082268) (lf 972868784883286054) (lf 1812127763)) (node (lf 855785096216887446) (lf 102261695660090) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 15101305045) (lf 1130496974353940492) (lf 15101305045) (lf 15101305045)) (node (lf 3326223) (lf 747672309632122888) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236557) (lf 954857684640038952) (lf 7969903271426765963326) (lf 18143888236557)) (node (lf 5033746499) (lf 9150593976835685220424) (lf 5033746499) (lf 5033746499)) (node (lf 65428391780391) (lf 1130517866014703642) (lf 65428391780391) (lf 65428391780391)) (node (lf 3227975) (lf 8560054939110678544396) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335435) (lf 954848891969896476) (lf 7674584207470803320854) (lf 1335435)) (node (lf 57727649128487) (lf 864785694911365164) (lf 57727649128487) (lf 57727649128487)) (node (lf 14027432139) (lf 737366) (lf 14027432139) (lf 14027432139)) (node (lf 974899) (lf 1103496269726875696) (lf 974899) (lf 974899))) (node (node (lf 7527046286980976582794) (lf 126450683035659) (lf 972881979022753824) (lf 7527046286980976582794)) (node (lf 11745452199) (lf 1035944469373550644) (lf 11745452199) (lf 11745452199)) (node (lf 14832803989) (lf 138000118751274) (lf 14832803989) (lf 14832803989)) (node (lf 2056413) (lf 6493884492663606050824) (lf 2056413) (lf 2056413))) (node (node (lf 10182981046450943836164) (lf 900805693153017884) (lf 7969849217236121141290) (lf 10182981046450943836164)) (node (lf 11585104751532957909018) (lf 8265042170506912530496) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913288357932333383710) (lf 1130488178797658132) (lf 12913288357932333383710) (lf 12913288357932333383710)) (node (lf 3211553) (lf 972878683709308936) (lf 3211553) (lf 3211553))) (node (node (lf 1302559) (lf 1035930175722176552) (lf 8560262138778398425162) (lf 1302559)) (node (lf 15369674953) (lf 954875278302806092) (lf 15369674953) (lf 15369674953)) (node (lf 1908841) (lf 138002265882656) (lf 1908841) (lf 1908841)) (node (lf 3293521) (lf 6124994653782087483412) (lf 3293521) (lf 3293521)))) (node (node (node (lf 10000375941) (lf 125353654517800) (lf 972878684648833046) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 954857686116761644) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 8456585302) (lf 5302214727) (lf 5302214727)) (node (lf 2056419) (lf 134704671424600) (lf 2056419) (lf 2056419))) (node (node (lf 1695889) (lf 15435874315) (lf 7969759141945038684196) (lf 1695889)) (node (lf 864788446912544912) (lf 1117015860944044084) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287332425) (lf 1130493675550572552) (lf 53332287332425) (lf 53332287332425)) (node (lf 14093884496544902529086) (lf 675614713043927048) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10134659209) (lf 8265096193911231774748) (lf 855780690921766960) (lf 10134659209)) (node (lf 12684992669) (lf 125357211287616) (lf 12684992669) (lf 12684992669)) (node (lf 140752589652176) (lf 1103509461987557396) (lf 140752589652176) (lf 140752589652176)) (node (lf 3260715) (lf 6272559594774731063308) (lf 3260715) (lf 3260715))) (node (node (lf 53328528777233) (lf 112157300195368) (lf 53328528777233) (lf 53328528777233)) (node (lf 56630151028807) (lf 112158642487372) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835899593) (lf 1103486373316771876) (lf 136904835899593) (lf 136904835899593)) (node (lf 3514795) (lf 6125057704176870785044) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926016521) (lf 126453166161972) (lf 8781623039076013375510) (lf 40134926016521)) (node (lf 11068532859376786243596) (lf 123156845821996) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12396644407632368042000) (lf 8456585306) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8121147495) (lf 134704133701702) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731785) (lf 954848888546983964) (lf 828755801064947750) (lf 2214731785)) (node (lf 1387172460461703204) (lf 900822186095870010) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6107586635) (lf 1103500665089097736) (lf 6107586635) (lf 6107586635)) (node (lf 3178761) (lf 74771488571400) (lf 3178761) (lf 3178761))) (node (node (lf 32437539397651) (lf 85769021243420) (lf 111063023042630) (lf 32437539397651)) (node (lf 35738356162593) (lf 8265096218100487585864) (lf 35738356162593) (lf 35738356162593)) (node (lf 13134604257418382426148) (lf 1130514567211335702) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3522869) (lf 8559964867118130970636) (lf 3522869) (lf 3522869))) (node (node (lf 12013887651) (lf 737320) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745161) (lf 116555346788436) (lf 57730333745161) (lf 57730333745161)) (node (lf 109412288167125515646877738) (lf 138001058676774) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3309935) (lf 1044936278552674324) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548899) (lf 3506557) (lf 738672804677025814) (lf 548899)) (node (lf 88859811084653856798556166) (lf 1116987273641361452) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291179273090748661770) (lf 1035944469642133588) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503584176538449985582) (lf 1130522265135022122) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 80999653353768227677749252) (lf 116557292945492) (lf 90164651393056) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 109958276907060) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 15436071014) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 1044953869060997208) (lf 2056315) (lf 2056315))) (node (node (lf 10134659219) (lf 1026906483658752028) (lf 7969930279830390702118) (lf 10134659219)) (node (lf 1107989974287171734) (lf 123157785346106) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14832803997) (lf 138001058463756) (lf 14832803997) (lf 14832803997)) (node (lf 3211543) (lf 6494019600652427411464) (lf 3211543) (lf 3211543))) (node (node (lf 51129505521685) (lf 1035922479140667432) (lf 8560262132181328658494) (lf 51129505521685)) (node (lf 1663171) (lf 9150611991234194735176) (lf 1663171) (lf 1663171)) (node (lf 128108608643239) (lf 134701180551200) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457353) (lf 8560081960708442816524) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597603) (lf 10470088732) (lf 7674593214670058078230) (lf 1597603)) (node (lf 57727112224777) (lf 109962706092076) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832771277) (lf 1035951066443415638) (lf 14832771277) (lf 14832771277)) (node (lf 811091) (lf 1103509463866605616) (lf 811091) (lf 811091))) (node (node (lf 647185) (lf 737291) (lf 936859778536783904) (lf 647185)) (node (lf 16040452263) (lf 123151745466420) (lf 16040452263) (lf 16040452263)) (node (lf 48934106488855) (lf 138002668888144) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105565) (lf 666607513789169672) (lf 2105565) (lf 2105565))) (node (node (lf 10537312389) (lf 7822338307344378200092) (lf 1071950177185087530) (lf 10537312389)) (node (lf 103916399583387) (lf 954868680159297600) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321697) (lf 1103473178103300116) (lf 6510321697) (lf 6510321697)) (node (lf 3195173) (lf 972852292208869384) (lf 3195173) (lf 3195173))) (node (node (lf 270367) (lf 102263037575208) (lf 270367) (lf 270367)) (node (lf 14295867525) (lf 112156226535500) (lf 14295867525) (lf 14295867525)) (node (lf 66527500755017) (lf 138003205521440) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490133) (lf 7969669061156398088212) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1220741) (lf 1138728) (lf 7969849206241004863510) (lf 1220741)) (node (lf 6862972516324592599178) (lf 1008900880974135340) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731143) (lf 1026943867054456922) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 138004682702958) (lf 1859763) (lf 1859763))) (node (node (lf 1302663) (lf 126452293746699) (lf 792723699068698660) (lf 1302663)) (node (lf 105564995960976) (lf 126452293746740) (lf 105564995960976) (lf 105564995960976)) (node (lf 12691792317210438565960) (lf 1103478674856214536) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 141303889002688) (lf 828744803935240200) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14563860617) (lf 116558702215196) (lf 972874282441424944) (lf 14563860617)) (node (lf 69823216705583) (lf 1116998268758081600) (lf 69823216705583) (lf 69823216705583)) (node (lf 6913040483) (lf 137998775877654) (lf 6913040483) (lf 6913040483)) (node (lf 3522861) (lf 666609715362562060) (lf 3522861) (lf 3522861))) (node (node (lf 87046201075363972919820304) (lf 116554273030184) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98531217821735768226848774) (lf 9150593979034708475980) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136355080093896) (lf 1103492970386636836) (lf 136355080093896) (lf 136355080093896)) (node (lf 3506533) (lf 7674584206371291693076) (lf 3506533) (lf 3506533)))) (node (node (node (lf 9740205152083120300038) (lf 918836587893719098) (lf 84667093221402) (lf 9740205152083120300038)) (node (lf 103915460059301) (lf 1026915281496997932) (lf 103915460059301) (lf 103915460059301)) (node (lf 123709085524113) (lf 9150612004428334268512) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986798679) (lf 134706147213382) (lf 7986798679) (lf 7986798679))) (node (node (lf 5436088337) (lf 1026906483658653724) (lf 792724798580326438) (lf 5436088337)) (node (lf 12416606375) (lf 918836585679126586) (lf 12416606375) (lf 12416606375)) (node (lf 1810525) (lf 1103512759717183496) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 6272631650169745866760) (lf 3293449) (lf 3293449))) (node (node (lf 85231410240267290920763402) (lf 123155772080156) (lf 130854232637510) (lf 85231410240267290920763402)) (node (lf 106115691421873) (lf 109957203279944) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369789605) (lf 1130531059885998102) (lf 15369789605) (lf 15369789605)) (node (lf 3244351) (lf 7969687071156861091852) (lf 3244351) (lf 3244351))) (node (node (lf 29139809902627) (lf 1035951066443415592) (lf 29139809902627) (lf 29139809902627)) (node (lf 14564335817) (lf 1008922871206723668) (lf 14564335817) (lf 14564335817)) (node (lf 7315742797) (lf 1103492970520854566) (lf 7315742797) (lf 7315742797)) (node (lf 3473779) (lf 909808493555925012) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 855766396733489174) (lf 1204357)) (node (lf 11745419427) (lf 837764095804915756) (lf 11745419427) (lf 11745419427)) (node (lf 927853687049044106) (lf 1117009263874359380) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407076245678) (lf 134702523875376) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 95118293082253) (lf 1106006) (lf 972870983906312224) (lf 95118293082253)) (node (lf 7449468971) (lf 112156226453556) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400632852) (lf 136347898544234) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007675) (lf 1130534363923857512) (lf 1007675) (lf 1007675))) (node (node (lf 10403111059) (lf 837755298638151708) (lf 8781695105466144456742) (lf 10403111059)) (node (lf 2039993) (lf 126456320278586) (lf 2039993) (lf 2039993)) (node (lf 6510272591) (lf 1103492968776024076) (lf 6510272591) (lf 6510272591)) (node (lf 3326231) (lf 8781415865796572561416) (lf 3326231) (lf 3326231))) (node (node (lf 103914386186389) (lf 94566456066088) (lf 1071967769371164742) (lf 103914386186389)) (node (lf 15235375299) (lf 109959619362888) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 134701985955872) (lf 131407143526567) (lf 131407143526567)) (node (lf 3260747) (lf 7674701295563557027852) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1409359877) (lf 102263909990440) (lf 8560054944608236683286) (lf 1409359877)) (node (lf 1400875) (lf 918828888023990316) (lf 1400875) (lf 1400875)) (node (lf 14832738445) (lf 123153758814294) (lf 14832738445) (lf 14832738445)) (node (lf 2023669) (lf 138001461477438) (lf 2023669) (lf 2023669))) (node (node (lf 385055) (lf 9329164378) (lf 1071975465952673824) (lf 385055)) (node (lf 35737416605737) (lf 136347495612468) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511405016791359471638) (lf 1103463281693196296) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007229) (lf 7010429355525432049672) (lf 2007229) (lf 2007229))) (node (node (lf 1237015) (lf 8412634117704157593628) (lf 8560262121186212380714) (lf 1237015)) (node (lf 9224227824150619963546) (lf 105560230510656) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555800657) (lf 1130500273425743892) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260711) (lf 8560226073697495678984) (lf 3260711) (lf 3260711))) (node (node (lf 4228112407) (lf 1116998268757737512) (lf 4228112407) (lf 4228112407)) (node (lf 954875284611940484) (lf 1117004865827684428) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 66527500738601) (lf 1103473179177041956) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227993) (lf 7674539170375017906196) (lf 3227993) (lf 3227993)))) (node (node (node (lf 188423) (lf 1035922481624170540) (lf 1044917583901933590) (lf 188423)) (node (lf 837765199679471754) (lf 94566456410156) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16040714443) (lf 123153758814298) (lf 16040714443) (lf 16040714443)) (node (lf 991349) (lf 1130517868430622782) (lf 991349) (lf 991349))) (node (node (lf 1695903) (lf 9060728938) (lf 101166076182564) (lf 1695903)) (node (lf 3557187619) (lf 16643981364) (lf 3557187619) (lf 3557187619)) (node (lf 16711885013) (lf 1103486371437723656) (lf 16711885013) (lf 16711885013)) (node (lf 3219847) (lf 7969669054559328321544) (lf 3219847) (lf 3219847))) (node (node (lf 14564139157) (lf 1008892084881113116) (lf 7969930285327948841008) (lf 14564139157)) (node (lf 11732696719070832476190) (lf 7822338331533634011208) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15369789635) (lf 1130496975025029142) (lf 15369789635) (lf 15369789635)) (node (lf 3260721) (lf 8559955859918876213260) (lf 3260721) (lf 3260721))) (node (node (lf 2885984291) (lf 123151745466408) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874311) (lf 126457528238156) (lf 57729796874311) (lf 57729796874311)) (node (lf 59930564976683) (lf 1103500666968145956) (lf 59930564976683) (lf 59930564976683)) (node (lf 3228009) (lf 7674593213570546450452) (lf 3228009) (lf 3228009)))) (node (node (node (lf 106507) (lf 1026922978950807610) (lf 747682205236772890) (lf 106507)) (node (lf 103915728511117) (lf 11543593004) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229322190992) (lf 123153758896224) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2039929) (lf 1103500669518282826) (lf 2039929) (lf 2039929))) (node (node (lf 14026940557) (lf 7527046286976412385308) (lf 101166210400294) (lf 14026940557)) (node (lf 12416508055) (lf 116560715481146) (lf 12416508055) (lf 12416508055)) (node (lf 6241869853) (lf 666609718919331852) (lf 6241869853) (lf 6241869853)) (node (lf 3244301) (lf 738665110377365512) (lf 3244301) (lf 3244301))) (node (node (lf 102814874558611) (lf 1035913683316555804) (lf 1044949475108126800) (lf 102814874558611)) (node (lf 141300197695665) (lf 1117002666804428872) (lf 141300197695665) (lf 141300197695665)) (node (lf 9003074085041039229092) (lf 1130494776270176282) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375425) (lf 6493992581253686394892) (lf 3375425) (lf 3375425))) (node (node (lf 55528894341157) (lf 1117018059967332392) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270217) (lf 14227816532) (lf 14564270217) (lf 14564270217)) (node (lf 7315497005) (lf 1103500667102363686) (lf 7315497005) (lf 7315497005)) (node (lf 3424633) (lf 7674755343157132083220) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 8560262109091584475156) (lf 548869)) (node (lf 125355869642914) (lf 16643981352) (lf 125355869642914) (lf 125355869642914)) (node (lf 128107668906121) (lf 123159530176596) (lf 128107668906121) (lf 128107668906121)) (node (lf 69826438324327) (lf 1130534359494672422) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1269899) (lf 102263642112058) (lf 1044936278955327514) (lf 1269899)) (node (lf 8707655931444491223180) (lf 102261695397940) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107603027) (lf 15301689444) (lf 6107603027) (lf 6107603027)) (node (lf 136905775456473) (lf 1130534361910591562) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1204243) (lf 94568469331996) (lf 1071957877524906022) (lf 1204243)) (node (lf 12819161239) (lf 102263037804602) (lf 12819161239) (lf 12819161239)) (node (lf 6241820701) (lf 1103472078054785036) (lf 6241820701) (lf 6241820701)) (node (lf 3244303) (lf 6494001586253917896712) (lf 3244303) (lf 3244303))) (node (node (lf 837756402512576650) (lf 136349911810076) (lf 936853181466984510) (lf 837756402512576650)) (node (lf 1153027620231119024) (lf 109959619231816) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 61029808365639) (lf 134700509741082) (lf 61029808365639) (lf 61029808365639)) (node (lf 3547567) (lf 7453232280287582666764) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335431) (lf 1105931) (lf 6493992586751244533782) (lf 1335431)) (node (lf 22542605918217) (lf 8412580083304722071596) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132727140427) (lf 123151745499222) (lf 51132727140427) (lf 51132727140427)) (node (lf 1007735) (lf 138000521019440) (lf 1007735) (lf 1007735))) (node (node (lf 6346382602072256233604) (lf 8456421387) (lf 118759604551712) (lf 6346382602072256233604)) (node (lf 11879702695) (lf 116554004594740) (lf 11879702695) (lf 11879702695)) (node (lf 14295916693) (lf 137999716098084) (lf 14295916693) (lf 14295916693)) (node (lf 1711434936395595868) (lf 6051162634893771505672) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 7748434236364146507923) (lf 864776897476165660) (lf 936849888971980842) (lf 7748434236364146507923)) (node (lf 34638576050203) (lf 136351925076026) (lf 34638576050203) (lf 34638576050203)) (node (lf 8523571279) (lf 1103509461450686476) (lf 8523571279) (lf 8523571279)) (node (lf 3440925) (lf 101164197134344) (lf 3440925) (lf 3440925))) (node (node (lf 990895282651873428) (lf 136347495333928) (lf 1071975465952673862) (lf 990895282651873428)) (node (lf 15369674947) (lf 8265096220299510841420) (lf 15369674947) (lf 15369674947)) (node (lf 1108013067185963174) (lf 16442245152) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3211601) (lf 8560262104693537964044) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000343173) (lf 9060401192) (lf 101165136658454) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 9150503889449974857772) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 126452293746774) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 138002266783818) (lf 2023651) (lf 2023651))) (node (node (lf 1187975) (lf 1117018061242564708) (lf 8560036937906308562980) (lf 1187975)) (node (lf 11215908654132681310224) (lf 8456454196) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53332287348809) (lf 134699301470216) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523800687) (lf 8559955857719852957704) (lf 8523800687) (lf 8523800687))) (node (node (lf 10256777031044682629126) (lf 918820094346887196) (lf 972878686393663536) (lf 10256777031044682629126)) (node (lf 12685107357) (lf 105561572720704) (lf 12685107357) (lf 12685107357)) (node (lf 1153045214430691536) (lf 1130514567077117972) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3162411) (lf 666609712812425228) (lf 3162411) (lf 3162411))) (node (node (lf 12819095703) (lf 112155958018088) (lf 12819095703) (lf 12819095703)) (node (lf 43435608825923) (lf 112157300310092) (lf 43435608825923) (lf 43435608825923)) (node (lf 136904835916005) (lf 1130500274499485732) (lf 136904835916005) (lf 136904835916005)) (node (lf 3277151) (lf 936830091722489876) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1368199) (lf 102263909990452) (lf 7969930271034297679894) (lf 1368199)) (node (lf 26941055082509) (lf 1116987273641672748) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396576851988690042896) (lf 126452293746778) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007269) (lf 1130534361105285182) (lf 2007269) (lf 2007269))) (node (node (lf 2214731789) (lf 774704900767809564) (lf 972867685371658276) (lf 2214731789)) (node (lf 12550824099) (lf 864793389076840506) (lf 12550824099) (lf 12550824099)) (node (lf 1117015867454554312) (lf 1130514566271811592) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3318163) (lf 693629114103578632) (lf 3318163) (lf 3318163))) (node (node (lf 118759605059720) (lf 1116978477548617756) (lf 8781695110963702595632) (lf 118759605059720)) (node (lf 12819325087) (lf 112163608428616) (lf 12819325087) (lf 12819325087)) (node (lf 13134604257418583777378) (lf 1130507970141470742) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3424565) (lf 7453160222693544607756) (lf 3424565) (lf 3424565))) (node (node (lf 15235063971) (lf 123151745499176) (lf 15235063971) (lf 15235063971)) (node (lf 57730333810761) (lf 1008922871206690900) (lf 57730333810761) (lf 57730333810761)) (node (lf 109412288176133265261609034) (lf 1103478676869480486) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3162479) (lf 8560081965106489327636) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 548875) (lf 3416479) (lf 693636810684973078) (lf 548875)) (node (lf 125355869642884) (lf 1008900880973856812) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829979639883) (lf 125358553464916) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324271) (lf 138000118366250) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 42333143965709) (lf 105560230330379) (lf 7674755346455666966554) (lf 42333143965709)) (node (lf 1433647) (lf 105560230330420) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 15435907174) (lf 14295916739) (lf 14295916739)) (node (lf 9445854497302812360888) (lf 1130531063778312272) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3422740499) (lf 85767678754844) (lf 1044926379994955814) (lf 3422740499)) (node (lf 1107989974287270054) (lf 12482986042) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 15101305037) (lf 1103478675124649996) (lf 15101305037) (lf 15101305037)) (node (lf 3195157) (lf 7969741112153366380552) (lf 3195157) (lf 3195157))) (node (node (lf 51129505521691) (lf 94563771711528) (lf 8560199081786545356862) (lf 51129505521691)) (node (lf 5570617411) (lf 1008916276150272072) (lf 5570617411) (lf 5570617411)) (node (lf 61029808136231) (lf 1130522264061280282) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260743) (lf 828759097855049740) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597579) (lf 85770967367708) (lf 7969732112650693017622) (lf 1597579)) (node (lf 57727112241161) (lf 7822320301741961707564) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082829) (lf 136347495645270) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007715) (lf 1130517867491098672) (lf 1007715) (lf 1007715))) (node (node (lf 7527046286980775231620) (lf 126453166162010) (lf 114354578571296) (lf 7527046286980775231620)) (node (lf 12819226795) (lf 14227767348) (lf 12819226795) (lf 12819226795)) (node (lf 9003002018649834406036) (lf 138001460928574) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056381) (lf 828739306377019400) (lf 2056381) (lf 2056381))) (node (node (lf 10537312403) (lf 900805693421453340) (lf 936842186350706730) (lf 10537312403)) (node (lf 11585104749883086422042) (lf 900825485704495168) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12913288354633530064926) (lf 137998641659924) (lf 12913288354633530064926) (lf 12913288354633530064926)) (node (lf 3244321) (lf 1044936277747367944) (lf 3244321) (lf 3244321))) (node (node (lf 2214846491) (lf 102261695397928) (lf 8781623067663315697738) (lf 2214846491)) (node (lf 14295834757) (lf 116561923440716) (lf 14295834757) (lf 14295834757)) (node (lf 66527500755045) (lf 134704133701664) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342673) (lf 6493929535256949604372) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074117765) (lf 126450682626059) (lf 1044936278686892054) (lf 11074117765)) (node (lf 96218878664867) (lf 116559775957036) (lf 96218878664867) (lf 96218878664867)) (node (lf 647243) (lf 16643981398) (lf 647243) (lf 647243)) (node (lf 2056403) (lf 134705745166440) (lf 2056403) (lf 2056403))) (node (node (lf 1302667) (lf 15436177510) (lf 8560054952304818077732) (lf 1302667)) (node (lf 105564995961004) (lf 15301640244) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526963769429) (lf 1103473177297993736) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018081) (lf 6051207670890045292552) (lf 17249018081) (lf 17249018081))) (node (node (lf 12416376981) (lf 8412670146501176623132) (lf 7674701315354766327856) (lf 12416376981)) (node (lf 1564735) (lf 126456722931776) (lf 1564735) (lf 1564735)) (node (lf 140752589619408) (lf 1130531059751780372) (lf 140752589619408) (lf 140752589619408)) (node (lf 3309867) (lf 6493920523659648335884) (lf 3309867) (lf 3309867))) (node (node (lf 53330676293661) (lf 13690830888) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630687899719) (lf 8412724216084984234060) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355080093924) (lf 1130507971080994852) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391845) (lf 6493992585651732906004) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9740061023700435124228) (lf 1105972) (lf 8781695096670051434518) (lf 9740061023700435124228)) (node (lf 97318390292645) (lf 1026915280154820652) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573325) (lf 16643981402) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147479) (lf 138002668585030) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473609) (lf 85767678656540) (lf 765703200816054310) (lf 3288473609)) (node (lf 1387172460461703188) (lf 900822187169611834) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6107586587) (lf 1130522262853320712) (lf 6107586587) (lf 6107586587)) (node (lf 3211529) (lf 936823494652723208) (lf 3211529) (lf 3211529))) (node (node (lf 50031738724379) (lf 10469720092) (lf 114361557975110) (lf 50031738724379)) (node (lf 175926223028272) (lf 954873079279550536) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134604257418583777316) (lf 1130517865746268182) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3359035) (lf 828747003226963980) (lf 3359035) (lf 3359035))) (node (node (lf 15235113123) (lf 136347495645224) (lf 15235113123) (lf 15235113123)) (node (lf 12101532535098593321030) (lf 14227783764) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 109412288176132714901618730) (lf 1130507971215212582) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3482023) (lf 855765297758978068) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 747680004065984534) (lf 77978150488493595035746308)) (node (lf 10847144904496058220550) (lf 94566456131628) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99740291233317385855918090) (lf 126458065109076) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503584176538181550126) (lf 1103509463463952426) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 81000833945388945089052676) (lf 9060434006) (lf 101166210138144) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 13422362676) (lf 7449485359) (lf 7449485359)) (node (lf 51132995624981) (lf 1117019159881777254) (lf 51132995624981) (lf 51132995624981)) (node (lf 1040507) (lf 1130531064315183192) (lf 1040507) (lf 1040507))) (node (node (lf 10403094675) (lf 85769020932124) (lf 8560226090190170095654) (lf 10403094675)) (node (lf 1107989973884518550) (lf 1008908579568877626) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14832738461) (lf 1130507969470382092) (lf 14832738461) (lf 14832738461)) (node (lf 3227927) (lf 828755799051681800) (lf 3227927) (lf 3227927))) (node (node (lf 10478164982626875818004) (lf 94565113888808) (lf 8781623061066245931070) (lf 10478164982626875818004)) (node (lf 1728707) (lf 126457259802696) (lf 1728707) (lf 1728707)) (node (lf 135805726957799) (lf 137999715434528) (lf 135805726957799) (lf 135805726957799)) (node (lf 3162443) (lf 101164465569804) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7158066364012550996100) (lf 1116978478555529244) (lf 7969741119849947774998) (lf 7158066364012550996100)) (node (lf 57727649128457) (lf 9150485875051465343020) (lf 57727649128457) (lf 57727649128457)) (node (lf 15906513101) (lf 123152416637014) (lf 15906513101) (lf 15906513101)) (node (lf 811059) (lf 1130531061630828592) (lf 811059) (lf 811059))) (node (node (lf 385035) (lf 1138778) (lf 972888576092618784) (lf 385035)) (node (lf 16040583343) (lf 125351037157428) (lf 16040583343) (lf 16040583343)) (node (lf 5839151175) (lf 138004682154094) (lf 5839151175) (lf 5839151175)) (node (lf 2105533) (lf 6124985639985762959368) (lf 2105533) (lf 2105533))) (node (node (lf 14295474325) (lf 918820091662532636) (lf 7674755355251759988778) (lf 14295474325)) (node (lf 105015911211163) (lf 954868681233039424) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288977) (lf 1130494775867523092) (lf 6510288977) (lf 6510288977)) (node (lf 3162407) (lf 1044909887320539144) (lf 3162407) (lf 3162407))) (node (node (lf 2080595991) (lf 105559156588584) (lf 2080595991) (lf 2080595991)) (node (lf 15369609349) (lf 1008918473160179788) (lf 15369609349) (lf 15369609349)) (node (lf 66527500754985) (lf 134705744511008) (lf 66527500754985) (lf 66527500754985)) (node (lf 3539285) (lf 8559964871516177481748) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1351813) (lf 136348770959400) (lf 909809593067552790) (lf 1351813)) (node (lf 783720904639398026) (lf 1035922479141011500) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 909391) (lf 123152416637018) (lf 909391) (lf 909391)) (node (lf 1728691) (lf 134702925660222) (lf 1728691) (lf 1728691))) (node (node (lf 1433735) (lf 126453166358630) (lf 7453277329477995986980) (lf 1433735)) (node (lf 105564995944592) (lf 868404) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709622493385) (lf 1130500272620437512) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162371) (lf 675614715594063880) (lf 3162371) (lf 3162371))) (node (node (lf 14564139159) (lf 9150539909450900865052) (lf 1044931877553094704) (lf 14564139159)) (node (lf 11732417495893935505438) (lf 105561572851776) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 7181475939) (lf 1103472078725873686) (lf 7181475939) (lf 7181475939)) (node (lf 3178801) (lf 7453151215494289850380) (lf 3178801) (lf 3178801))) (node (node (lf 10625756967207516225552) (lf 1008922871206674472) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98531217821735768159698950) (lf 1026932872340865100) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355080077512) (lf 1130514568150859812) (lf 136355080077512) (lf 136355080077512)) (node (lf 3539301) (lf 6494001592850987663380) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13490069641) (lf 954865384912748602) (lf 972862187813208090) (lf 13490069641)) (node (lf 95119232770189) (lf 126455380754476) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322191048) (lf 1026943868799320160) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16712130791) (lf 138004682096710) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436219409) (lf 10469310492) (lf 7969786164642314584102) (lf 5436219409)) (node (lf 12819308711) (lf 112162668904506) (lf 12819308711) (lf 12819308711)) (node (lf 6510321755) (lf 1130534357481406472) (lf 6510321755) (lf 6510321755)) (node (lf 3326217) (lf 6493992579054663139336) (lf 3326217) (lf 3326217))) (node (node (lf 85232590831888008332066826) (lf 125354795368476) (lf 936859785516154954) (lf 85232590831888008332066826)) (node (lf 106115691389105) (lf 1008916274136924232) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906709733) (lf 1130534358420930582) (lf 15906709733) (lf 15906709733)) (node (lf 3277119) (lf 101164465258508) (lf 3277119) (lf 3277119))) (node (node (lf 29140078370853) (lf 15033172008) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638077641) (lf 1026937269984641108) (lf 15638077641) (lf 15638077641)) (node (lf 7315742765) (lf 1130514568285077542) (lf 7315742765) (lf 7315742765)) (node (lf 3252619) (lf 936830091722801172) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 9060024331) (lf 82468069965846) (lf 1335429)) (node (lf 15503515811) (lf 102266124582956) (lf 15503515811) (lf 15503515811)) (node (lf 113263389532298) (lf 116556689129556) (lf 113263389532298) (lf 113263389532298)) (node (lf 16040706222) (lf 138001058758704) (lf 16040706222) (lf 16040706222))) (node (node (lf 112711552868493) (lf 704523) (lf 96761721258016) (lf 112711552868493)) (node (lf 4228243495) (lf 1008918473160097844) (lf 4228243495) (lf 4228243495)) (node (lf 12544308438262509879316) (lf 16644030584) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056379) (lf 5460866824533992112136) (lf 2056379) (lf 2056379))) (node (node (lf 12013723795) (lf 837755299711893532) (lf 828759099868315690) (lf 12013723795)) (node (lf 16711688377) (lf 1035930177333149754) (lf 16711688377) (lf 16711688377)) (node (lf 8523620439) (lf 1130514566540247052) (lf 8523620439) (lf 8523620439)) (node (lf 3162395) (lf 828759097586614280) (lf 3162395) (lf 3162395))) (node (node (lf 103914386186381) (lf 105557411659816) (lf 972891874627551302) (lf 103914386186381)) (node (lf 13758963907) (lf 136352864600136) (lf 13758963907) (lf 13758963907)) (node (lf 135805726941351) (lf 138000520839200) (lf 135805726941351) (lf 135805726941351)) (node (lf 3293515) (lf 936825693676290060) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483101701) (lf 105562444922920) (lf 792716002487304214) (lf 2483101701)) (node (lf 58827026571307) (lf 8265060173910305767468) (lf 58827026571307) (lf 58827026571307)) (node (lf 15906480269) (lf 15301640278) (lf 15906480269) (lf 15906480269)) (node (lf 2056437) (lf 12348989510) (lf 2056437) (lf 2056437))) (node (node (lf 647199) (lf 15033491552) (lf 6494001601647080685604) (lf 647199)) (node (lf 35737416572945) (lf 8456421428) (lf 35737416572945) (lf 35737416572945)) (node (lf 1777753) (lf 1130484879457419272) (lf 1777753) (lf 1777753)) (node (lf 1941725) (lf 666607516339306504) (lf 1941725) (lf 1941725))) (node (node (lf 1252017190627065862) (lf 8486421093999130017820) (lf 8781623050071129653290) (lf 1252017190627065862)) (node (lf 9224218816401005428890) (lf 12885606464) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332287299617) (lf 134702523645972) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309863) (lf 8560262102494514708488) (lf 3309863) (lf 3309863))) (node (node (lf 253975) (lf 954873077803057192) (lf 253975) (lf 253975)) (node (lf 1026932878649868420) (lf 112158642454604) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 57731139051561) (lf 1130494776941264932) (lf 57731139051561) (lf 57731139051561)) (node (lf 3277145) (lf 7969687075554907602964) (lf 3277145) (lf 3277145)))) (node (node (node (lf 319495) (lf 11543863340) (lf 1071939182068809750) (lf 319495)) (node (lf 1417261) (lf 1008900880974168108) (lf 1417261) (lf 1417261)) (node (lf 130855844045002) (lf 125351439925338) (lf 130855844045002) (lf 130855844045002)) (node (lf 958565) (lf 1103500668712976446) (lf 958565) (lf 958565))) (node (node (lf 1695919) (lf 16644104312) (lf 936849888569327652) (lf 1695919)) (node (lf 3557187603) (lf 1032244) (lf 3557187603) (lf 3557187603)) (node (lf 136904298930377) (lf 1130507969201946632) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227907) (lf 8559964864919107715080) (lf 3227907) (lf 3227907))) (node (node (lf 14564139145) (lf 1026906483659030556) (lf 8560226095687728234544) (lf 14564139145)) (node (lf 12953575611) (lf 918844280918343752) (lf 12953575611) (lf 12953575611)) (node (lf 15369789603) (lf 1103478675795738646) (lf 15369789603) (lf 15369789603)) (node (lf 3309873) (lf 8781316788803793485836) (lf 3309873) (lf 3309873))) (node (node (lf 2886000675) (lf 126450683002920) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 13691076684) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076801099) (lf 1103509463061299236) (lf 61030076801099) (lf 61030076801099)) (node (lf 3309929) (lf 8560036929110215540756) (lf 3309929) (lf 3309929)))) (node (node (node (lf 221195) (lf 1035930178205564986) (lf 8560054946807259938842) (lf 221195)) (node (lf 130304007577741) (lf 1116987273641803820) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229322158224) (lf 136354475212896) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13872496543863466164312) (lf 1130522267282505802) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11879456905) (lf 7822194192156302082076) (lf 909828290939273254) (lf 11879456905)) (node (lf 16577405095) (lf 102260621885498) (lf 16577405095) (lf 16577405095)) (node (lf 6510321749) (lf 1130484879725854732) (lf 6510321749) (lf 6510321749)) (node (lf 3293453) (lf 7969732104954111623176) (lf 3293453) (lf 3293453))) (node (node (lf 6862900449933387776138) (lf 126454307012636) (lf 1071971072872398928) (lf 6862900449933387776138)) (node (lf 869299194305118384) (lf 109959619199048) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892455) (lf 1130496975293464602) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 7969732107153134878732) (lf 3408193) (lf 3408193))) (node (node (lf 88255274378863047984037892) (lf 125352782102568) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012041) (lf 1117009263874228308) (lf 15638012041) (lf 15638012041)) (node (lf 15906676941) (lf 1130522264866586662) (lf 15906676941) (lf 15906676941)) (node (lf 3449251) (lf 8560199058696801173524) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p37746 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16e413d8e3b045609dc70d81df0522494c90c51f5858247d41095273900e1cda925c6dd0b7209ec35786a90d3e0da418c83888dbb1b74067924a8dbb34ac6dd80e700fa1abc35692731c36492c0e381c51aee364c0d4818d021a01744c7923924b2030c09f87130e2a1b6436e872b0e42074c0bb81750a36090c4c2524b8b7249c4154869f24960da293bc8090e4149ce69585b924e236ec0739239055201f412f869f04de09746f18031006a010c92a8d93031a025437c86d90e3e49cc1b480dd038e108c6bb8e87021a49d62788176a4e716e492592718d5e1aac34f8289051a0224157926ca45316e435786ab0d3e031406480cb06d20b2c914828924df0a34936c1e304b948a62dc869f0192032c1b482cb1c760dac06680c504be1abc354809f01fa03e420f8e911b760e2467b8e8724720bdc02d80831c0e0a4c1159228a4d7201c3c45269888e01840dd80c30e061c1c36c86e10f4a1e34232851907a1499e390926590121c122dcc5b91ca9498e39581d2a4b3043402e9258a43f1abc354869f243d498634f836901c20dac221925f83a24976061922d0e55496e34f9251810e060a910d221031a0214695524d8ca219140328067062516e634f924d0b7238ec1bb836901920b323aec6d90dda01ba2dcd2471c3616e41308de304c634ac02780850522493434f8dbb2472495c67b875d0312029c064818305f20bdc6c98d771c0e04340ef92508ebb016c0799239052202043ae81c7038a35dc6c9898f021a030c92cc7030e0a1c1c36c86dd0dc21cac390871703a605dc28c81408ebb0a4434f836905ee0dac3ae8e06a4af013c04286af0d5a03e410280a7006205640d39255838a295a3aec22b01e648e40e887310dca1d74163524d819603449238e1b0b720aa471d82611bc6098c695804f014e0acc70381df051e036c17c924d1aed494e02f82130e6e1b6437680ef24724944001806ea49b013c102803114ae364c0db810d249a49440ac8cf6a4a3017c115813f0426493e38c87eb0e79493635786ad034d492609f806f14a71c4c480c8070dd91c3e404870e8b73240472a83771c761bac2dc82071bc6089417b8e069203240434f924d06d1240652989012491493637585b905660aa47038e3b044a081c6f14a53838e35dc73b84bb14a549260e38d77249239da925c3771ca9492625d8a5ca48f1a7c91ec08924794916217841ea44b041c0869224a4871b9c39f49018d5e1ab435480c9019e03740e28d931b76149428d84f124423a1c20f890114aa06a4217854ca48303cc6dd47e3901e1f8a91fc73f01861b9c38552338d3e48ca91ec2af04b1081e103801f041d48ee6dd9239835a1a7c0d781b11b2635dc91bc087246502e605e80b9246b077c1095219a43235da919c11d030d48c6160922f81861d5c916c8070e0548a607b82c10eae1b6438180c3088e39da910c189031606346a88d2b13230134053498f88a639da375c99d132214944c745b98b721aa4322863f0dd60c7434746eb8b721bac3458e5494f3019c15981e1044516e62dc8a791505487e06580ff243b0e241b44a79869e1a5437584bf0b5a2a1451bc66b0d9a46ec33f45b98b7228dc51a885f14fa29941d583a1243a291251bce9d0b8226622dcc64d1d3a191490f8a37133616e453c921b0b451bae3759221146a3a649148e9107b639da914ce99245239da915c021006a0812914c3e319ee489e02591d2a44b295c6c95221a4421734541522390161a9a910c6a90c8a18fc346921f87560e8453f8a6710c6291c90ec421081a3a1a375d2190dd5295e34f87d9810e061a375d21b1d321934322834f1aee1bac74e85a30fb212d473b47d994ae16dc4c746eb9aee3a6465b86950b5a46f4540921d1472172453d85590cda1a043fc86eb0fb2164425a8a5ca43b3a642658a5ca37b19ac8de521b85ee395290cc2f91ca9485e06e8368a41b48343b7419782de065a903d2070edd48563fd9213901e1d92908c6790cca1b4418d8690a41f479c01b477d8dd61df2906c81b0ec5482e17791e98d4e47a43b352098cba1a0a3d9c7ff0f651f0640d87c0a40f206c3fc47b990361ee2393c727240b1ffc3b3520386961b12900c2af04a91206156825688ef11dc0668480a3ff19842618485093547f600e8033077947ee19d91f30112078c1578256a3f347e479d83dd1e6947e61f38f3d07c23cca8fbc2c323eb1cdc4038756867f1a7c1a2833ea3e71a7c19f51f186921b121f3c3e707b63cda8f7c78f23db1fac38c51eb81a6036401b47d18d4e1f448f4c7ff1021479e0f281e70cb1479633b8692a3c7111423451e180c6101403c51df80c603fc03c51dd80c6476e1ff8078a3b3201c3d251d7855618828eac4f119cd106e04583950835474e031810107f201e220dc42d08b2106a8e8c6a706de2034407877ea39f145c1a686c4a39b145c36251cb9036202a8e4c2b104b117ae34d85f5081a17aa8e3c65d0d0215a43e7c7fb0ea7203c3e7426b84d61a9c3a987ef1025471628786c489e71a6c27d840d09e5470e08d91c1824a069a8dfc47108ea03828dec6810d9a46ee3fc91b9903620628dbc12503012d2e5a591b5980e131461c4b4b8992133c5f74b418cba17042698684965b123c248803696572cac26484cb16592cae59584d316752cc65a08b4b098e2cc233fc65d0cfd) (ReplayFast.packedGroup 6 0x21c34f921ea51f021c34f803b007a345c6a1921f822e066c0c2521d856e475622d861e857f35fc2f18d8a841f0ae41078e1f057e486a511c0c9243d0afe3268645251d083e10782b90d5e1aa434f82b7057e4872375d1d519890afe107924705721abc35481ad038a071c943838914463914375845305760afc6b28d830976043497b4a23945a28942928a22a63f116c070531d85220a4c6f2524180ba383c92081bf24f14c6e2298df2a63308c46df531581f24b32989c2b70c3d48ee08b9254841f0ae4107923b25f94c2e0f08204932303240678990a4af495c9858cff0316340a985c193031a34b292bcd2f1af2064468246e18d3e1b82906c6632419083e107923b856e1a7c37082b7132f037430f46e186320da2107c20f243608443268645150a181c2d58a76841f1b8410781ad0d3e298c4cb8a1d044a05c491d8153251548ee34f8a1d069e1a5452b8031003a08146538a11241b0b6c90646e58af20822370c20f035a486c108864d0c8a0be49458a570062007410293032475083e989822d0456089490d9247262a083c669930b0dc1083e9898225045a4c54542921b05f20a4c02f924702b2083c6e08d591a6602040ef81090dca1842107d247041e020403e92571a19083e9898225045a4c5490d82f90526017c923820f1aba490409f87190fd61c2406184551c1d083e02486ad02b24c4c112822d262a2a1490d82f90526017c357869f03be495c1078205035600b401881850c221fac38c93170af235d298bc13f021a0424696461180be1c2439e80c30c22086a98ac0e325da03dc0798db91b624a7c6cb5313a43608443268645247716ac91d531184924c3e06192650e911d1e4038746a617115467146e180be486c14b808101861c1c370873b03be4c2c671528f8b564a3a92cc05f052e496290cc089055e1a7c12e81d924314c360ef930b8b1e086a984c05f246a08642c78e0ea60f1fdc39d5305827e3572981c22504563332980c72f25ff1fdc37852e780be08ac97352fd85f2387c95992ff1ab64bf40d88d98a5671a7c03d807f010235f46f281c525654bfe0798d98a5fb387c6ad805d24364be414b80c30e0e1b8438b92f125f7017409f52f988aa37ca97bc05d25eb030c9498146a5e3041c08692f0a41b0bb4906832ca5e7206c3b752f1a4aa35f2977c08b083e346c2178e6ea5db03cc0778cc8a5d3193432285a325d236e2975c66305da485434052e98b06323a973c03d00dd4b963b282eca5c737dc2c78e6aa5c3202437d522fa45e0b0a96fcd7d2397163c6c447f18c761a9c8e587f0a5bb03f496dc04f014d4b6606187070dc21cec10c52d790121d2296ac05f25794b4e6fb8ce7257a03bc8fb52d1835e06340618097259f1c0c40386f8a59b021402280a6a59705340d3524588b2491239bc45108aa39aa374c7930dcf030c374870c8db31cdc39f86d90dce1bb43c89288a5931b84942c70701852c7694282970d3e4a1c6bf8e0f19a611546328b1d02e24b1e06187030e0e1b6437086ed0f1a4a269448072a58b030c1e9870725871fdc3c652c180be01846f952bf83b2097295ec1df042949160429244a57719443228312a573389c95bc38d09760f5a95ac69f00fe02046c08e092567295c15792b180620972957c05f0d3e084c91a81d91c124ab6157825ca46706bc0d88d8124663582955c4551c4d4aa62f1838d09e21062953c08724654a3e53b8a7d0c0e2a1270fd28f24e2491c17b8e1f1c154a9638b813ea483041c08692551afd387e90d82f705661abc354869f0102387c1c48369060e06b40e29240a547281412089b0a54301bc001813ea53f01248f04759812a0b0437d88090eb1387e17b8e1ea52f022c22c80e0a51f0bdc159921b251e06b40e381c5252d4a7694980c2a5374a4406152998fee1c5a94bc08524524a1c9208e1ea52b12ec6b25241852e35946d18d8300ba0434079813f24824a4e38b87f70e0d4a463728708a51f0acc35786a90d3e4872946c0c30e160b143afc6e70ebd4a2e0dd81bf1aa54a2600383d2a50f01fc0408d7ea50b03dc0778ceaa507201c389528183f6284a93fc05d007e03b493ec06f24f7030c916d22d0dd949e625d8146a483359402e845701851c963f58724935b1a7c12089b50c0e26b291dc997133a181c4ca52298d3e07a412e521ba43616e28edc36b03a139560fd8c328dbb49ac39545b99caa378c36e92291c0e16e4113822919ee3a74031804523b516e691d85b8a4730dac8fa45b99c0e48e471d92410b721b741398e1b0532020402f898f24b3030c929c70724971b8439d9234a4831b746dd80ed01ea33dc748804523a51b963728719027d48e672a8de31c0e076c36e80850b721abc355869f05720a14157825d006249546c9807f131e490490cc29300be3a6606187070dc21cec1094e558dba16e413b827b1c3638ec04082911d3206b40e381c51aee364c6dd898f00ba03cc06187070dc21cec90d8e07246a03cc1158cf71caa48e492c4e998dba16e413d86af0d521a7c74c82b306d20bdc1c44e999b763a6490c8cf69203240439b4e999d32062492d8d931caa48e60ac8dbb03163542912c1b7027d3a666dd86dd0b7209ec71d923901e6492c1598e0700be494c67b8e5505f2057c6bb8e99244a04fc38986d90e5614e40e95253a4960acc90cce070dba)) (q (ReplayFast.packedGroup 6 0x16c10882f7047203bc15d8c891aaa366c6d28081037a0d4409f93450495322632e869506da4cfc70691bd036204fc040845725392a3e34f8ae926522a3a5abc65d25d12d560fa8ca708da4a9c6ac8b230c7e021c502805b00d21abc32886450d561d9c98b8d970cd603b40d88b55062e084446e828b050a487c15c81631a6612fc01e81090d0604fc40087130fde201c3a286ed047217040384b558d5e1aac0e286e1055e0aa41424b238c7e07d42368a0500d22c8c3b3931706322d5417b81c50dc236fc154822b1b8d2d569928dc1194e4a9c32886450d3e0c5c6e78a29168a371c11b82bd25d22ba454787fb0646203c9724b45810e1abc356869f054e0b3406480fb0306295c08b81aa964711b4440820515b34a9c32886450062078492a8316911f0af41b94881810e1abc356869f003a014c027935083eb18fc3b3865d140a08d4118846d00d21a7c97487fd0ffe1e040fa931706322a1c547877d86a20dba3b7c2a504b91d9e23680690ece4c5c18e8ad88ecf18fc2368069262e0c7418c8a050d2a1a7c5aa8b2305d70d443be41f5940a07dc11a823103e611b403493170632198c31f92a7010e1abc32886450d561a7c97481f50ffa0b6c17587ff15d228743c0836f069e0c5c46e888f0516487c69c41f5940a08d4331846d00d24c5c31f92e90ffa1ffc3c087fb101e1dc43b281f703ea08c40f9831900b64a9c04386510c8a1a7c177876701da1dbc1b7834f03660d4c1a88a29062e2c34440888f0a4e030c38387f70e2e23746ae81092609237634f935e911f1aac357934e8edf1a5434f888f168a2ba4197832d053609240d9874910121c1429380c28ecf11b495386950d3e35541b98109111e2ba4197832d037e0a6c9a3463f88da01a498b831d06324a9c502869f164a2d5c56d8c9d0cc60b6c31f876705de0bb40948231046a058c1b984bf0f0a1a143c388048ecf18fc34a8a0508da01a498b869f164a0c645ab8adb063a32743be82db0cc64a9c35786ab0eda1d8c3b3878710361ffc402876f0f020cbc1b9823d057208dc15e8685145212fc144921f02c518fe34a8a0508da01a498b869f164a0c645ab8adb063a32743be92a70ca21914997831704220b6c33188dd18da021c31f864d0d560db49a682ed0eda1da43c387ef0f6e1d1411c85ad0b8216dc2de8b9d1922322410f857d00ae0eb41d08c1f006e121c27c8117241a126a9a6c695140a11b403493170d3e2c9418c8b5715b60c7464e877d254e1944322932f062e0b6c35786ab03e608d40fb8a29269a206c3b7832f269f08f4142828b01f6193a9a6c6630ec61fe417786850252483625f81628efb0b6c906832d04621df2997c695069e0bdc0e2920d0dc208c411382a91bd14c5e95386510c8a058491d8310a453187c6dd4d2d901e1dc263ec05b01da06c40e8813f167b4a643974b1381920b52236c46d1a5a2c4c63e8cc4962728142368d2d162635e46c0822b1b0635f418c815d029e0bdc6a98d850e9a0db459e4c7d82b2360a5a4c6ad0d524d32589cb1326622c4c328864516920c641884b49962611b49a78d2c966f03ec9ad4b13962611b4696815d1b052c4e5898d8f0d5a1aa434f82a91af20da40e3934d1aa52c4e2368d2d0ca219146c28b130c9e0c3c0a793329627363c35686a90d3e040c6c68d790aa214fc5898c7d06a22d224c2cd7b122f03ec13d82cc8e9b363c25a8d888c9f0a9c16a446d9b0635e423681b325160be46c2446d88da360435786ad0252069c6c183190c9e495c96d8d7b01f6021448b8d85130a0bf41538d5324520b3402e93171afe4a1c12f8719053607743f5874c930b360c5028d7d2666089c493c1531989245e2368d810d5e1ab409481a71b060c64327925725b635ec07d82f705f20aa46be8d53059a017c0ed931704be09cc38c8d7f250e1fac14c874d8e9a0922327c6950d3e245c4938985123e0b6c1a8932e88db1abc3568129034e35e46c18319140a1a5434f846d122e249c48f836d241a361411282f71af911b66bc80f30d5e1ab409481a71b060c64502863f0c9e495c0429361095e2cdc1b681cf0396361417b82f91afa354c0b1805f044a08b498b8063008a03e46bd8d910e2601e4054929f100e0f642128d8d0f4a11b259bcb37151d4d8609492571af203cc6c18a0502ae057c6a9928b198a017498b823104561c4c6bd8d7d100e013c17b81e10eae3614102829506da097c1624b3782562cda96dc08501f609ec96d46e78dce1eba9afc1e9055a09729aec6cb1aed4d6e13d82d0a6b31a049abc6a70ff6203c40653558fde1d12916c0c3245a01c29a9c01d008a4d460d58184a69f1abc354814f07054c3e30f8d76a5d319ac34052b58af24ba2919d2b5246638249558cd7049203b4987534b810e1a7c0c381830d5e1ab4018801d022e4d2c102534d8a7212cc2a58c36a69709ec0d55349a5fa37a23e1c80f0f854d1e124813f268b4a643a553438ffe1ff29a0c70b01854cfe6c292a71acd4cf69538d82a677203c3d853398cc60b6c17753378846396a99ac25d1c1928a634f8a1d15020d4451453338ca2191418b533186ee360a997c32d0efb0dbc3be876ea65b4af4995c57f0c314ca616d82eca5df4bbc72d53279cb611447335325810e1a7c12d82590062036c52b532383b2096a990d3171aa54a9e0e192a6a43f) (q (ReplayFast.packedGroup 6 0x49d60c68094930b386c5438de2913703b40d680c901b6016c44d807f0e8a1c4c38c88070fd61bb4384873d130a08ac11382d523b706b406e80db1b8e077c14c80c304364aac2bf88818c4638ea37dc36b021e1abc35681a91102226c03f86af0d5a043c0d4805b035a226c3a287170fee1c8c086818924ea1bea4c2c0ed035a037406d805b249201bc14982990542001401f8dc7042e32442bf86231c35226e076810f035a036c44d924905260a646c08c911afd226e08780db0456089c4c246fb821e06b402d86fb0fd61c643a281450976362237dc0ed0de61bec44d4985930a360237dc73d0d5e1ab408781a901ba033c37d803f000a036c6eb92890456476a944c0ed035a037406d805b2492085c14f82a10afe396c31185b891371abc356810f0352036c02d806f0456089c44d8dd723b7245c715489b81ba033c37d48818d5e1ab408781a9031206b406e80cf00b635f403f810d0e8a1c5c3fb872302ee13c46fb86fb8866107a087c6510c8a4a9c0e283172512037406d8a95047e4da4087423f8d5a1aa4040807d0106366c6868e111c1e491425d854d1c2614ec44d410f952a4a240e281ad00b608fc7068d9b01da1bec0618707021e1fdc00192a48df72a5406e80db0546187c70d410fa5122a546cd80ed038a38340d680c901b6033c02d869f0e061c1c40387f70df21cac38b813f256a041c1b5836d030a38240c482cd021e097c04a423f8df64a240e281ad00b608fc001928f027e0a6c94e423f8df64a240e281ad01ba036c06a80cf00b61a7c11f8185006200cc0838423027e1c643f587090f1e030c14d82231cb615fc95b8e588df70394440423f80d208fc9a381c5047e2d040c4928902d6060c0d6805b01861c0c3838709021e201c3fb87eb0df61cac38b877704c609040a28d9f1c46074c28f835c96830a6c1488e22847f06240e281ad01ba036c02d823f1102043c061829b053a187c7334ac78a7612ec580410fa512071495381ad00b6194432287030e0e1c2440387f70fd61bb4395871700de01c409f81450212043c8ed932f03a6147c188831d158e31cc33182ef242a2d028edcd05243e34ba440c16b0306037406d80ed01e236c4682924526ca36b211fc189152a05ac0c181ad00b6023407286fb04be08fc13280c30e06201c39591db03c2220410246fb81ca4a240e281ad00b6025437e86fb0fee202438b8705028a030c25d936d853639629b5c61f1c0d34de01d803d1a16487c69b536988ae187c4c753678546386a9b2c5e324514d861b682c6a6970e542115289a54e4b3c0e28d672696356c54a8d5d0536355407681ad00b6020406187090fd61ddc38387f70f1a1c0c40386ed26c24a246bb86cb06b60db49ad8d60a6c715fc111528981ba036c02d8623269e15fc6b58d7507ca4a229b0d2a7259e07146b3934b1ab62a546ae829b1aaa03b40d6805b0102030c38487eb0eee4d846b0836d046e0d6c6ba86cb269e35da9b0d2a7259e07146b3934b1ab62a546ae829b1aaa03b40d6805b0102030c38487eb0eee037406d935b261d4d7e29d846aa6b706b406480db0d960d6c9a8c36b05a94d3e06e80db269b1664311534b838a4a9c328864504220c5a9a3c0ed25da367a95fc0db019e1a7c91a8213257e366a924c05b25421f2439f82130022001492452a180b61bd438d92a0a68b115c4c7532f8e621c640d680cf00b61a7c09f8145020e14640c2818903a5365e6cd8a871b2d4ad60d680cf00b61a7c09f81d1020e4ad2974c25f05994b966488d00a59f114c6b552b583120612936c44f0185476e0d680c901b61abc355828b1b2e476c1665265802e030c93286da8e9f1f243a74dc78d3e371c704808924d948ce9198d92950f078c54352678a7611245775233864e386a906c4231c5547660f182889b730a946f247938ef61e4a699c28f01f632446f2829b1bde329e1bb82d49923021434f827304b13226155861e96ab4b3c0614b2f83c60812591c70501852bee19380c324ce05d2577c0c308d647643814ad99c120c9c7114a9581122372547c189031a4b6c68a4a878d3e0224137825a8fff4c040e847fd85ee0e123b3c05b01ca1d9a3d8c03b007a34cc67f92db1a791d9e04a80710ecb4bfc37e4745821a04fa370c327048d1a0e34f81c505520da231fc61f1c750bae06d8b1283eb0204123418380d219443228a0508da4a9c0fa863f16aa1d9c98b83190dc21d141758317038a4d2c0c1822f1bd10bae50281f50c7e11b45aa8ad90ece01a498b83190dc21d14440820b0cd6197495380870d2a1a7c1088067164617043b28683097e058c08b803707422bbc59782eb15291d963fd87fd101e1ffc3b287b10f022a3c1b7869f06a22c345438aef05da0bc41d6863902522bec0b184f9097e126a591cb5704724d5440047458cba08dc1158e0316ae36e417b87fb1cca203c1b68765151d1b860fa863f0ece197434f85ad16ae1fec407876515ae4ca4590418388da2d544408ad9140a01a431f8b23262e082c3b3865d04be4a9c043805b0d5e1ab432886450d2a1a7c0c18a572696045c0d582770e8a0c5c1a786e1237a0a3c15b934904564ad470481df24651d165918b55140a11b40fa863f0d5e021c34f81830d5a295c08b81ab04ee041c034931706321d9c32e8b570ff6203c3b28a8f10021fbc3a2825f254e) (ReplayFast.packedGroup 6 0x220606e80db0afe160444052cf8e121fac3bb810f0e2636041c881ad269e38ec54a8e09053648fa963c6cb06b91c4e06e80db0c3e1c4a951c23707ca2ba602d92c68e274a8c1c88e1f1b4a1c4c1c88a951c3e4a8c08786af0d521a7c6dd8d791b360e1419392cf15d14b9606187090fd61ddc1ab4713a54636ec02d810f07224a8c70f8a951b2e36943898d9b259f178c06e80cf269636b24d7c7090fd61ddc1ae4713a50e11b46cd81ad064e26bc3a488090e0a1c4c06149af8d3e092c15e89aea57f12ec97b52b587222a54706810f250e0374067805b007e077400b82490716178c99b52a38d521abc1c880dd01b6187c70f8385152a1a7c95a92a316b62bac5a982411c361b2c70652a3952a1a7c1b682bd2546383295ac391152a037406d861f1c3e365c35486af070a043c0d6805b0d5a1aac95f836d256a3614046818d03520a2448352bfa50e1a7c9468b5b15d62d4c30692331ccd4ad606e836d1cce4ad4225845108aa4bba95ac36d021e36141c88a95250e06b402d80c30e0e3a643fb8d670e2e1d1239bc7371cee113474352758e06030a8edd2451cb5472e1b6832714313a6617e8e3c9b2f2d0414a8e0c8723037406d861f072132ae9438d7f03be328a4c7c4531b11226e1938b088727114c72c43918726071c1c8889191220a841518dee9123381c14f8e668723226c1c981c7021e06b406d80cf00b61a7c1c88e071b2636ec733898f00fe030c38188070dda224470d825d03c64dc46f14891821e364c03f81ad00b6263c061870510121d2439080dd0192033c19381df048e097c910817909e24d2c743439191360e4c0e386af0d5232ac1c2839111224aec6cb8d991bde37dc6f486cb1d31365e06d91cb1b2e08ac1138dc6a3971aa435781c7070a036c067869f03b2076c93a825d1b8e1b2c6cd8e111d330db42788b469b2f115c0d6805b00fe3a62448c6a90d5e0e4c0e3838508ae043c0d68d7d1b0a35e46c086cb04560db444891da87230e4c0e38cab08ae043c0d68081072235f46c28d791b0208ac1b691da9957115c44d810f01ba033c65581831afa365c9a582be9b2f043c0d680db019e016c34f825d19222a1c0ec8d031af601f411391cb194532ae22b889b035a016c03f80c30e06201c3768391195636649b88d969957115c44d81ad00b601fc061839125761c0c40386ed0df20e4c0e3810f01b6033c34f8cab257e4b9436592cf09e2384412c8c9104be4ad468f52e580fe036c067869f1c1a0964648825f256a345a967c89b1c1e043c06d86af0d5a324454381a912e206349b88d08a57f1abc3568def1bee379436584f1192206a4685818d12e132ae22b889b035a016c03f80c307224aec38487eb0f8e1c1440487990726071c32686450d2a1a7c2d592bf195637bc6fb86cb09e20e3420c8b110a5e14b463385590bb20c9425c84b70a6a1fc295fc457035a016c03f80c30e0e1fdc39d8703100e1be406d80cf0d3e163c363825d04b2324454381d904be085411392b51a111b1e7068e110d9613c4633439188ae226c0d6805b00fe030c38487eb0eee1c1440487990e921c841c981c701ba033c9a5807f08ae06b434a869f0df648fc6f79275195e396c27885e3161a0924636841708320ca43638390a47f1b2c193835c8df71a7c37d8da491370e4c0e3810f01b61a7c07680ef01ca03c46bc8da51b76367c6828db1192249146cd86fb9b5a0c9c2f184f116190e4e37d810f035a036c067805b0d3e354c6ad807f11364b3c1c98d5d04ba078c6ac8227268e35dc150923f194603bc07292e51ac148fe2c78d6a994748fc10a43938df6037406d930f0df6356c14c92cf1136043c6a9807f194606b402d86950d3e4aec6b684f10bc631b458686c70652355407680c30e0a202439087490f32092420b8419072317f4009839107261fc40c78176a5770374067934a9137036c067869f03b2077c12e8d5c8df71944322813d11361bea389c4551b511bee37d87131b494ace2f18e0ca3b70a8402d80ef01861c0c4038757058d1c4e37d8713021e35e48ed80c901b608ac6d18ca71b3d48a640787f30c75476e38986fb01ba036c8ed82a12451476e02d81ad257e1cfc3e4871b0e89226e1a783168e7b077c193825f048d1c4e6cc86fb8e7a1bec9b2871326364bc4959810f1afa03b40d680dd01b6016c3a28c7d0e3206343f58d0b0e1232440618de5053a4daa39ed3650df61c4c09e80dd01b637a495d861f25f91c4e08781ad254a1c4c6c08d8306ee226a389c1ad254a03b402d807f021a1d1463e87130e3206240c688070fd6226c37687090e7a4dc48ed837726dd4dc602d8227007e01ba9b7cd1525b6372a9b2c13d26654d1e06e80db0c3d4cd697f875aa65f49ec03a527581b6033c34f81d903be4cd2699c43901511bee1b580ed021e06b406480db00b61bec44d8d7d00fe1d143898719100e1fac37c86ed0e124c6c061932f1b7e00fc03782311bd237b41668d3304be49d4685532f81da0324067805b265e01bc01c803b1a164b6c0538de904ee4c72997c10f1afa01fc1b580ed0192036c15d8de925b60b34685825f256b00ec93a489b821e06b406480db254a226c16a8d80913706b4952889b01da016c03f87450e261c6440387eb0dda1c2439e82eb1a22476c01d822700dd4a96076822b05264922944c57f0c45)))) (q (q (ReplayFast.packedGroup 6 0x201c40487f70f4a1c843a4878d02ea187c73d844901e2034c06c80cd1cd60f7c9b18af9048d4e168ea9384a39738ac708834f0d5e1aa4355869f01fa36b41c28d1f0512098c8e5537b8d5e1aac34f808904b2097407081e326f54e160b9936905364e049c2861ea70f1124078805b07be11ac28c83d4a70b01fc2788e7b01e206ec02d844901861c1c3fb878d0e0a20243a487210e06201c3d286ed00ca034c0668e6b07be4d8c1238af902ea4e0e0018070a6c7016c0ec801503be0f4c9b18df695f3062412f8af900a2029a57cce7b08921ab4355869f0882347c0498af90a3611929b4c4f1037601fc9c1937926d2383a9c1ce7b08920724735537f805203820b9d36502e54dd6130820e8e27383c7098d5d08a60f7c3894173a6ea13c49bf817302de043c34f89911cb60adc1b4836b18fa36b29c0c45d0c3d4dfe278937526ca4df672d82f91c8d4dd6278832726ea383c9bc8e6aa6f703f414653798d3e4dde04482b104ba00d422e8422a6eb0c9c0b8845309e201fc02d936908c2116c9b78e111b360e44045841f01da00ec21292d126e70a3c30f536f88b64db6158861ea6d3114c278807f03924d96045845d269549a603f80f107be49a20e4c05b0d3e36b47088e7b01da022446e82b104ba0f7c6fb81e3053e375c0618227007e05b638392ff00e5043e06d80dd021e05b407280f10392340c6c692450c3e4d9295dc4bb1aed14d66b38e671cba345c25d92450a6a30aa954ce0d1aba386c25d86cb1861476e69592451d211bee72e8d1709e2476a1c8cd0d1c2613c49228e10839305b4076839103920bdc6d141c982da03b40728d0501e236c49228391152a366c9a386fb1b7505b6087816d03923622910c00700e135066dd8e6724420c9c12f817b0022091a699c70d018526462788d6c91034db454a8e0e8c7f4bc49b941c98c7e0e4408781c905ee05b4722463f872205b44c88a951c1e043c94381ad00b6071c72c83270536030c440870510121c843a4934702ea0044123825f021e0e4454a9287035a016c06187090fd61ddc0b6863f0192036c73b86cb26de0d624c8c0dd01b64da2440c391152a05b470781c71cb20a6c0879287035a016c06187090fd61ddc9a38e5905360c9c73b86cb06b236a435686a90d3e062c0e78b170a96055c0a88d4082db05b469945358bc6396a0b6c16d0d3e4aa4587416d82da26442299347021e0e4454a9287035a016c9548535018607249ba921a8a6b264429a810f07222a5494381ad0e0a20243908177021a22046b352a99322114c9a3810f07222a5494381ad00b64aa495d80c2a6e7383414e8e66a5770e4454a810f01ba033c0e4921b053a13c49a58e10a5531c1c3fb8717035a016c3a2899101ba033c278934b1ad9264629a8453268e043c1c88a95250e06b402d81c71c1a399c14e80c30e0a20243cc92bb2552396a0b6c16f02da4d1c4c8921b038e0e4454a937326eb0a746ae84bb1856183c61853739322071c1c882f708a6043c54a9287035a016c06187070fee1c5c6b292b589764bba4c8c1890a6a114c9a3863f021e0e4454a9287035a016c7068e671b4a0a740c5818d0186350c68b870525b626444048dcf04be1b6c3a492b4a6bb4a1c34f9373162205ec086935ca6e748cc1938d5d0d9612ec29745358a6a34ce9a380dd019e4d2c9b245358a6a043c1c88a95250e114c0d6805b268e4bc406187090fd61f1c6998e1b1c26366c9b986cb0a7614b2699cd33021e0e4454a928708a606b402d934725e2030c38288090e921c8431f80c901b60c9c0ba8011048e097c16853738a6a043c1c88a95250e114c0d6805b268e4bc40618703100e1e9406e80cf1c26366c1ef84f10a7638442328dc1884a107a699cd33021e0e4454a928708a606b402d934725e2030c38288090e921c846e0832702f60044123825f26e537060c48535021e0e4454a928708a606b402d934725e2030c38188070dda18fc7098d9b07be063468692db1b8200fc0384d3387222a540879287268e4bc422981ad00b6030c0b7863f0e121fac3bb8d32a5fb109423252ef80b60502699c391152a4bc40d680c901b64dd229ac10f07222a549438453035a016c9a392f101861c243f587c70e0a20243cc87210d2a1a7c977936526ee386c6568e11071a366c97e8d330d9613c420c852d162205dc29785df0bb214d4192811309721fc2699c391152a06240c58d39009a34ca9bbd34725de4d94193810f07222a549438453035a016c97880c30e121fac3bb863f0192036c54a92f126eb4d441ab5373821e0e4454a928708a606b402d934725e2030c38487eb0eee18fc06480db059a0dac1ab536f86d60b329b5c69f16222c1c2789367897635b29b2c391152a043c99bc18326370afc6c9530f8bc61062699c0c9019e34ca97ec391152a366c0878d7f0d5e1ab468681a912e3063436584f112e14bc614d9366a5df037406792cf885a107a71bc53b15dd220617b8d648e27016c440463f8722043c0d680dd01b6016c3898d810c7e388c0e38e1f1ac2188c9a7810d0afe38dc71383e508a6220625d814123de0f5231fc71301ba036c44092ab0c7d220638988811c4d483614d8327002600540bd8411049922060878391152a4a1c3898e09053606b402d80c30e0e1fdc3c680dd019e4b3c71b83e511020f4c1c5838d2419) (ReplayFast.packedGroup 6 0x1082277d3450536016c06187070fee1e3438188070f4a1be434f8e771c762c7c2778b28963f022c8ed8e911607098c22c89919b82378a1aed34500b6030c38487eb0eee4b1c0878887268a016c06187090fd61ddc38387f70f1a1c0c40387a51cee3a44277835c8b1713ac68484eb021e264407680ef01e2162c4d7c8871b6126461c88173135e399c14e84eb268a06ec03f805b01861c1c3fb873b13222c7c964841b16054b269a2807f0376399c14e805b01861c1c3fb878d0e06201c3d292c90b1e4e1a964cdef19674d246f64b1f9cce37cc30a8e26932305cc9a2807f03760e444d78e67053a016c06187070fee1cec3c68703100e1e9432284eb0c9a16ac08786ad0d521a7c4438cb3247e264458f92c9162f36a42a68b16a5930f7c583c58f26be36624c8c07f03760a7402d80c302de2644583523f821e1a7c2778e5923970da41bb8e4499672c0c73749918e06201c395810f132207560ea853b1b512c1e087869f1bde472c1b449918e161f243f6829d1321221e045888696070a7402d930d1bf5075634f8e5906d20dac0ea8da8935f05cc2758391037601fc34f8327272626bc07280f123b526be70381df0536022c9a2805b01861c0c38287070e12201c40487f70fd61e943a4878d0eee091c4d78e3b04c60e546958433084126be73b808b268a043c1ae84ef1d22221e22c810326fe108a277c05b07be022c292851b07a211941c5842508410e462758173268a06ec03f810f0d3e13bc7338887152a383c70682b306d20e44183836b1aba366c08684bb18fa4bdc0b78b030c1e2c1a443c4eb0116221c4d7817309de399c275810f0d3e0e446598891052e0a841b48de923970ddc6f64cb381161a7c12e803508421094211845903c6096412f9345037601fc02d80c30e06201c37c8de3086632ca733d21b1ccd26be27784eb02e64d140dd807f00b6386c6f28e0d0542472c1c892c9135d472e2758d098116221a4d7c7172482357417c8e0a89df13ac04584ef110f037c9a547f581de03c42c5d37d248a38ba277c4eb02e60e444438a951c1e106c27784f10b0f2a5470d86cb0d3e161c5944359952a4bc49a883588b0f2a5470983df268a01fc0dd805b25e2030c38587c90fda1c0c40387a51c361b2c6568695064a185c2c3858b0c761fd43f787e51936119c2fa85ec8723022c087869f01c603bc07280f10722097401380e108b238bc6488d20910f05cc1a7889109d6022c9a281bb00fe016c34f80c30e06201c37c88870d9626bc12c825d006a078c211842108b234240b78b289bc700ec04c4d09884a097c02d80c30e06201c37c809b196602944c44cb39a42342c68d8d0907be163c1138ae8935f1b2c0b9934500fe06ec1a7889100b6030c38587c90fda383c6f289918b1e185a443c08b00fe1a7c70d825904ba097c01a81e30842378c2128433007e026469544eb89e205cc9a281bb00fe3a1c27588871c22264472d82b305524e3c659499182e613c474388871c2213ac1479345037601fc02d93950d960c9c0dd89ae910f05cc9a2807f037613ac147805b09e20a9471580ef01a2237474382af1cb61b2c971858981861c2c3e487ed0c2d13ae275817309e23a1c9a281bb00fe043c02d85891c220a749c688871cb64e3c06187070e121fdc3f587170e761ddc4c8923e910f384434f83270d96222444380e10206472a9c6c17309e23a1c2c48e11053a4d140dd807f00b64e349cac0c3271f03b46d6538d82e613c474385891c220a740dd810f00b61a7c38387f70e2e1cec92c8e5b06d24e444c88df6a4b31c243f587771d0e0a740dd83270d960d641b5875d1c560db46d6475d819a0b522c6ce870c9a191434f858c8b1305cc2788e87268a06ec03f875d01de03947158c911a3d13ae0b984f11d0e13ac2779345037601fc73d80f1271a1624708938f1cb60acc1548cb39bee38ac30ac22b24b116362d592e3163d16269a2807f037639ec078805b051e030c38587c90fda03447438cb30d2a1a7c15788dd054a396c6fb8e2b0d9608ac30a8b290c2e48bc192858d0b1217dc3f8538d89e239ec07881731d0e4d140dd807f00b61d74708829d01861c1c38487f70fd61c5c39d8777247e4e344c88e5aa7271b2c5944b178a762c5a91fc29d021e1a7c6fb923f1cb64e441b4523f853a06ec91f475d80b61a7c044875ca723016c91a822b1c8e0ddc715538f89e24e36743832727171b2c34f8b288ebb237412e8df703c60a846eb80c3044e00fc3ae8702a7134bfc3a5538581de113495152cf888a016c1c692cea6d3016c967c3df07a526461838745132149a606187070fee1e341e98af98afe186a0b9d26915f2037c06884f1037605cc03f92cf26d14df607780e51a214da615882b505560a3c06f805b1c2238ac6fb80ef04564da29bdc0ef08a61614951536983be1a7c30c857f1946149c594526995f20adc14780df01a213c49b48e591cb6397420f8423084a0e2c934536995f20ad4155828f01be034427881bb00fe4da49a5937a82db05b4061537b80b639ec7158df701e211240ef822b26d74cac6514af9a3aa187c0b98af909e21ab4354869f08ba39ac9be899126d612ec28d854d16012be68ea8af8a6c71a7c044825d004e4dea57cd38126d20a6c9c284f1037605cc03f805b132239ec08680f10892030c38187050e0e)) (q (ReplayFast.packedGroup 6 0x3162959c1bb05520d3c95991cb8c3e399a45dc8bb0e7a1a7c154810f23954ace6d1810f05521a7c1b4836b2565368e08782a90d3e0da41bb8da2a56701fc02d82a101861c0c403872b151f14ec0eb48bb8e7a043c154869f06d20ddc45d81af1b4522ee45d873d24361a7c154810f06d20ddc6f6810f0e7a0aa434f836906ee0dac03f805b0542163c06192d90e06089c4038da31b961cac54781d09177043c39e82a90d3e0da41bb845b1c961cf40dd869f0552043c1b483771c8a1cf434f82a9021e0da41bb88bb1bd9345614c923491771cf422e869f0552043c1b4837700fe22ec14c8af91c8e0e34967869f0552043c1b4837702e601fc3c588090f32104c2148e0b03aa345245dc05b01861c1c3fb878d0e7622ec9b48015043522ee1548af88e7b22ec0b9873d19122c1c72c4e8b8a121fc26a0c089256622ca583ce671bde19343228b068e7b1cf445d8e5d1bde05cc326864508b639642d58dff1ccd22ee6a088ba9b731cdc20d8e6e9a834d142218c88960f16ac6ff48bb8e7a05cc087869f160e32246a08dfb1c0e1b2c0818b11117622f407083271b7135060dc807f00b62c1c64488911a82030a701c1030f613506448873d02e6193432285ab272e35046ffc58f18c9350638288090e921c840dc817300fe3a444c28103064e35040bc4b078e7a3a2c4488b07037201fc02d80c30e121fac3e381730c9a19142d593a11bf6319e70386cb0a5e319c25883cf0b0237fc5c384011c054e860b993a12747163c97153a1837201fc02d80c30e0a20243cc87490e42037c0b986950d3e32dc748898508b24964193920d161a2c440bc817b082617742f286c9273f142408981110fe13a2e06f81b90e7a01fc02d845d08b639ec6fd8e6f071a0a7c06187070fee1e3457c92b707a635bc1f193931d154e763c5939b90121e623d8c089054a038220fc08b083d1cf63d88e590e7a1ec40b98c89272d4e661939383a70605ea9cbcdd31ced4e5602d80c30e06201c3768073000a328a39ec7b10e7a396295dc4270fe11cf63d8817300b61cf45834dd38d9631c2297c6cb0a5d2c1e0b9869f1be639dc3658b11064e383c5438dd3044e27c239ec1b90886037c069807f0d3e11747358df3053e030c3818705100e202437c87210e921e6439e8413000e483470781d504b2346c12f80988e7b0a7c06680d300fe10942148d1b03aa0144707873d01551ec60b9807f00b61934322844707be1ec464488910b562c1c6f78e670376163c0618c670e061c1c40387f70f4a1e34235851f25752c1e3d88c891122111c03f805b03722c1c06152e38d96319a583cc890e0e1fdc3c68703100e1e94376889b07be111c9108b0726d1226e23086a90d5a15340b9869f1b76261429d889aa443016c91052bb87a20f541c5838d26964b8c74347b187be111c0b9807f00b6193432287b11bde06ec95d8e67112216ac2c780c318ce1c0c38388070fee1e943c6846b0a3e0f5295dc0df088e05cc03f805b08ba396c1c692bb26bb2be496752bb8f161e3440487f70f321c1c20980c308520a646accd1703aa38323d8c3df088e0ae403f805b03724e5444880c30e06201c37693971ab205ac02d86af0d5a1944322830f029e01c40d3803f0f61356603f81b900b6030c38487eb0f8e1c14404872101be034c0b9816b0d3e4d7495d8a8704ba12ec6ac81d91606356a9cbc7070fee1e3438188070dda0f7c223937f80b64dfa9cac45d0372111c230817300fe016c35686a90d5615349ca80c305360a7c0e48de51b32075429d84411a1610a45e0539588ba037c22387050e0e20243fb87210f1a4e3457c9368a72719443228157061d4e360dc817300fe004c1c6817b064e07229c5d3131ccd4d2632686451be64d24713538781861c0c38388070fee1bb43c6937f80e2001c1e8537d82d606bc94583071b494d4607d92c6935f0aa44d7534b8116108a9a4c5ab04562804502860714114bf66d68c7d1ad94b2614b82a11bd12c7602d80691c123794115858f16394b1e03382a701c148fe6cd81d51a09476e69081d51c253706045934a9a130a9c30f4c9180b615fc651822b1c4d2ca606680df05a12c5e15a861e9607016c2c782271945261638188070dda386c04488dd1c0e4dc44c24991932239ac707844526de39ba4c8c44d088e38449b78e7a8df70a5414f8de88b17016c34f8df31c1e389c04482b104ba08ac0ec8214839338449b781c889d710842128466872348841e9435d8b1e2c6a0eac2a5192105ce0b9810f09d60e442c5835d03aa03b407280f10df60acc4d78e1e83ab0e440b984eb0b160d74733829d01164d140dd807f00b6030c3818707100e1fdc37c87a50f1a075470f8e231cb213bc72e8b030df51fd6131899083ab05cc9a2807f03760e44275858b06ba399c14e805b01861c1c3fb878d0e06201c3d2810f054e221c0ea87f5021e221c35686a90d3e48fc58b84ef8116016c2774b1f87be022c02d8b1e83ab043c153888700fe06ec14e816f03aa1fd672e82f71c950756153805b01861c0c403872b021e075402d80c30e06201c3d287070fee1e3404584ef87be11ac2338519084a0f441c5842086bb06ec03f832706ba0a9c3fa835d054e13ba1aec0670116043c1ae80e301da03c407084591b610d7614d835d09df4e2c2774b1fa6d20f541c5851925fa) (q (ReplayFast.packedGroup 6 0x8ac9ca80730b1e000c733923302f532de7118cad1c752c7644892c90b7113ae19280df01a61a7c0b5846107be1cf458e825d006a01fc02d80c30e06201c3d2845f07be13aa58ec6450c9a16ac58e8e1a8e7b06ec39e489b81be034c34f825d04b2076412f91f48e7b0c9439e823d1136261698e82991bd1226e39e810f01be1a7c44d836908ba01fc02d80c30e0e1fdc39d8789272237da3c4c07f00b6030c38387f70f1a4d7239ec69f01be226c22e80d307be0c9403f805b0e7a09740ec81e3130a32dc1498df71b7e00fc11880730dda201c3c4935c996f037c192807f00b637a47158dc7071a00fc11380730dda201c3c486d707a2005c25d84b1021632d66b08e3302a234f24c2c0df01a61a7c1ef810f06d20dac39e825904be117402d80c30e0e1fdc3c6873b130a186c918857f04564b3c6fb498581be034c6f48dc7044e4aba39ece091bca0a4c39e48bb864e26aa44dc45d01be034c1ef832500fe016c34f88bb113609740f188bd1bde388c6e78293045600fc0b648bd864a01fc02d86fb115522ee22e80df064a01fc02d88b3968222ae45d80c29137037c192807f1c1238346f282950e7b08ac57c9394864b043c39e82a7064a110c2c3889b0c3e36e244dc58708860a9c226889b110e322439b489b9b8239ea2c3c443088e11146e08e6a864b1cf445585870e7a0a9c54a806702e601fc0b5810f00b61abc356869f064a226c1b4836b060e261430f921b196a0a7406187070fee1c5c45e8103110e038404288b30352178c4188dad031a347a65ac10f1c26366c6ae8103021a038463e8085031a34324c2c07f00b6383c2ef829d01861c1c3fb8717261d22f602d87451add226e19285870e7a0a9c54a806702e6043c65a861f1136261445e489b9cba399c0818887113603824c2c69f130922f670d8e0d1c261b2c08188bd01c132d670785df1cb232b634f83270d962c422efce770bb3116c737432582e60c942ec8c890bbd1766192873d060e161c54a81730bb2177e90d85df1959183e30780c2995b0c9439e810f054e0c1c2c38a9502e601fc02d8d6f1aba221c14e8d6d01864a54307d39b0e09177e03f810d097630ac618860f25ed176603f86ad0d52116c2a68e131ade4e9c08684bb1856090c97b43258b0e1cf41538a9502e601fc087805b0bb2187c31f80c30e0a20243cc85df00fe016c39e8a95054e161c2ec861f0c7e030c0338173021e1a7c1928985864e2c4443c86cb01c2040c74845d98b0e1cf41538a9502e601fc087805b196a18fc061870510121e642ec85df9c1a39747338887252a396a2ecc07f00b6030c38288090f321d2439085870e7a0a9c0b986950d3e0c941938b0d162205ec0bc86cb0d92004c0088113022232dc748841b048e49642fb85e51d16104a192c7090fd61f1c38288090f32161c39e82a7152a05cc03f810f0d2a1a7c4c28e13195a1b2c2978887162231b429684b9096e384419285df0bb20e3420985010fe132d603f86950d3e117422d8e7b1cba32d4709838d05360c9c0618b0d16221c142ee85e50d922024390879902f64e7c0bc45878e7a161c455c1b926f9220629d88aa8b0f220439e82a7060e0bdc1a78587152a35948e5489b9a82396a440c07f00b61cf471b88810186342444d8e589c6f161c39e8a9502e601fc02d8d090c7e030c38288090f32226c7068e67252a370472d489b8e121fac3e3873d152a05cc34f8e99113534262c38d090e79309e9d08e368b0f1cf42c382f7184e3912987c7451ad5359603f805b1c160a7406187070fee1c5c3a28d64984f161c39e8307069e4df417b8a95274a309c90d5295871a4c3a0a3c3d100260e340a38d6c984f0f7c0b9807f00b6309c14e80c30e0e1fdc3c6929527314e962c3873d060e118435486ad0a9a0d3c9be8a9502e601fc02d8c27274a030c9d3824318da315c28f8c2aa74f1a7c5888b090a3e2bfa9d2c45d0b0e1cf4183834f26fa016c38387f70e2e4e946b6810d24f14e9638387f70f1a1cf4153935c984f118435486ad0a9a366c6ae853b0976309a2c3c5871cb21cf454a8587256705cc34f8e0f064e2c3a74cc6cb162214b4193853b1b35161e39e8587037206dc74c8d668b0f1cf454a92b30c7e0f7c959873d02e601fc02d80c30e0e1fdc3c685871cce3a646b384bb273330ac1ea86071861161e03f805b01861c1440487210e06201c376846108be0f7c0b993990e121fac3e3840b08c21cf40b989850a5e12dc2c352b38e7a2a540b9807f00b61a5434f845d03764acc72c8cb11c1e39ac193829b161a2c4406185dd0bca1b2438288090e421d243cc817902f648349cfd39f08254e8623086ad0d5214ec2a693a0a567117439e8a9500fe016c9d292b30186369414d8d9aa74b118439e8a9502e601fc02d86ad0d52153495980c30a764e8634f8b0918ba315c12183551c194ace39e82a711772be4457c7070fee1e3438288090e424b3c9b4938d1cb51cf6087873d115e110c2248c890552486c22a8e6f110e1cda457c73d0d3e0aa4087836906ee49340b988bb256622bc6fd8103110e32240708df72436022445985e31bc922be39e869f0552043c1b483771c8a4acc45d873d0d3e0aa4087836906ee49340b9864d0c8a322490d85ab0b1e392c457810301c14ace45d873d02e61ab435484610a9a4acc6cc93978a76) (ReplayFast.packedGroup 6 0x7262758179052201fc02d822b246a1cfc3e4870b0376030a0bcc4eb0222051c15b921d021e1a7c1b4836b00b6384c04488dd248e09746fd825f03b208ac14991f4828f05cc12381470b1639620a3c24702f204440e4807f00b613ac1928147152a365c061870510121e6438188070df205cc3638e5d1cce4a5472d808b248a11643fa8d168d8f22ac123458b864e1e22123c179028e2a540b9873c82f304440e4807f00b613ac1928147152a365c061870510121d2439082b50b1605e472e845b0c4615fc2cc8e59254639920bcc2b5022205cc03f869f064e21e40bd81790022042c0c4824704be098c13091d51a9234846ed8b1700a60334053458b856a2a54709845b0c4615fc2cc8e0f254638620a3c58b1cb2162c6f9858b039201fc02d81471122030c38188070eae13ac0b9822b25b239dc4f8869f0c0e2c341a882c68b1704440e4807f00b6051c44880c30e0e1fdc39d870510121d2439084eb02e622bc2c586c7064e37bc733822b0b1e4af2363c6450c9a16ac0b9807f0d3e2c34588887902f605e458580110216062430382471aa2097c13180551a5603f4053458b828e22440e484eb00fe016c34f858b1bde3834733822b0112163c658458b82e604440a388af0c8a19342d581c900fe016c44880c30e121fac3e38c6702e60c940888147115e072403f805b1122030c38387f70e7613ac087822b0b161b1c9b180cb0c8a19342d581731a1205cc08888af00fe016c061870510121e64275841b26f63a1c74e838d07ee2982363d3091c35162e0b98111028e22bc322864d0b56072444884eb0d3e034c06f84590d8e162c12e46c79c36163c36348af8c8a19342d58dfb1bfe3a420a3c11103920c9403f81470bb222bc5a08ad9117a32446f748bd80fe016c061870510121d2439081110bb213ac19281730d3e0c9c43c817b02f200440c4824704be098c130838f11792b6608881c900fe0c944578b41028e17646488dfa915f04440e481470bb24db470741c9837206bc6d241478392051c1928b4109d605cc03f805b0d3e030c38288090e421d244578def064e21e40bd817900220624123825f04c6098445ecd0b25ba36fa457c7070fee1cec22d805b04564cb20a3c4eb022205cc34f8dfb028e39720e4c4eb02e601fc02d88af08b64dbc9b98e0d0372030c45e870507b22024390879908364e3430f81c90196298620988bb884a11ea457c4eb02221a7c6fd8e131cba0a7c04482b104ba06e42c5c1d90b1513ae088832502e638bc27588af1c4e387c6f48e3b0d5e193432286ab0d3e163c2d58c63161627a411388bb047a178c1208e2b14c2491414448bb9c120abc6e348af89d60d3c08883251c5e181422d938a89d70c947138325115e05cc2758a95196e3822457c325022238bc22d8b17064a388c0dc807f00b61bec061870510121c8471383251c4606e40888e2f02e601fc9b78e0915b222bc0bd83e30216043465a4111889204420a3c22b1175044e1158cb28223051c19281110226387c9a485b8996348bc651825f2645044e0a381131cb22a540a392b2822704440a381730225162e03f805b01861c1c3fb873b0456084a089c64d0c8a347c73b4111828e044408982f71c89044e1928e2700fe016c6f9822b052606ec90c80c324a6383a088c147064a05cc03f805b0d2a1a7c6b2858b152a2c5c6cb845d037632c47358e591c1e030c1938705161a2c4440485dd0bca1b2439087490f3248340bd84130226044495d458b8376051c6b28e37064a01fc2c58def26da0a4c6488e0c8b17051c6b282951156051c6b28e370c3215fc03f805b01861c1c3fb873b064a162a71bc32500fe016c06f81bb1be6396414f822b01861c1c3fb873b15f237cc02d92bd0b1535961928e269923077c1c7cc910c31051e19281730c9a19140a3838f1c3e16e468fc5ab1a110e3e0dd81471a3e2a5431f8173071d22ae19388aa9a3f0c940a3817300fe016c3268645112216ac6b28d1f01853596322864d0b560f7c38188070dda13ac684805b1aca381a275c6450c9a16ac7118de9274638ea0a3c1472626051c58b81bb07be0c9403f805b09d62d040618703100e1bb445788ab064e37bc6b2c22b00e922be03f805b064a2d04061870510121c8438188070dda08f40b98ad9270513ae19284eb115e1bec1498dee915f13ac0a383df00fe016c06188bd26f20ac494488ae917b01fc6f2822b26564e52275c3251c4638249bc82b11179051e0dd8173064a13ac54a81471c3e18fc1c7c3df00fe016c34a80c30e061c1c40387f70f4a1e3439e88ab064e0ca47338caf18e231a423584670bc2176c303850126d20f54339838f0fe122ae0b987898d3e2c3a39ece0d1ba6386a0a3c1bb08ba13ac54a80df07be0c940b9805b0d3e1cf418388ab028e0a444598c2b04862bfa0a3c3df00fe016c06187070fee1e3438b81470f124d9a459c4bb1ac122ae7088d5d071a490425d871d0f260f4239ec45d01be0c9403f805b116611742758a9501be0c9403f805b1c1a382414a88aa89d705cc32686450e7a16ac2758d1f8372399c684cc7118d2181c63244eb864a1cf458e807f00b6030c27587070fee1cec68485b9261a32ca684c3250e7a2c7427583df047a0c9458e8173196e34246f78cad1c0d342603f805b01861c1440487210e06201c376817302d6))))) (q (q (q (ReplayFast.packedGroup 6 0x4440c1810f01be0d640e08713152a4bc415f88790bbd0afe06f8355152a0afc953869f01a6043c0c3810724b6062422188d5110e22ac6b78e130976020497b48d5819a037c088818305aa0dac45e88d50bc64bf246acd7718fa36ea45ecd5d18fa366a15fc1110306043c6c68d93110e0afa389c11106b2037c0698183021e1a7c38985df1b12061c018825d10f3383c2f18e6b110e39ba389c64506aa19342d5835901be04440878713110e3a446c68dfb0b1e4a9c3658d6f0976311a389c1c106aa224432886450e261e2695383168e27110c06f80d30222060c34f8d931afa362c15f8083150e075412e8d7b1a0607640728b0286b3110c0698355021e016c34f80f106b207043c48a9525e210449538187020e1c4a3c4c35903820d5444880f10886037c069810f00b61a7c20892a7030e00c4083825d0e27383c6b5808125351c2e02d813f1aed117e22180df01a6016c385808301864a4c9824411822236221c8c3df01e2110c06f80d300b605cc3858d47010200f4916435986aa0d64953853301b21a7c069810f030e00c406f82230afe097497883df01e2110c02d81c108224aa404080c30e061c1c40387f70dda1e341c8441188c2117c0e0869f01be034c0878359030e00c412e92f101e2110c02d871301021042389c69f01be034c0878359030e00c412e81c1254e118408387128a674a9c999452f837a35dc6b684b98bc635721acc0f10886033406f81110306016c34a8ca51b260a8c3c48a95250e35fc15f85e10bb6070406186cb0e061c1c38488070fee1fac3d2878d0eee1f1c27783590a5a14bc1918533096f12e425b87f08f1304446c9864d0c8a16ac6be858f25c6161e0888d931afa163c322864d0b560a8c07884610886016c0e0845f0d962354208c0c30e061c1c40387f70f4a1e3458f43558222043c35786ad0d3e0aac44d88ab06aa361472e808724b6061c012811711ba044499f8d85251e016c221845d1cb639641c688bc86ab0aac30f8411113622ac088810f0d3e034c221845d03821e242c38d8d1cf64a9c0c380831ade041c25d8c3115fe0d5497b47898222070422180d3113622ac155810f00b61a7c43c8d8901020a6c9538187018635ac08392908b0f04440e0845d0886034c44d88ab0556043c34f85870e16362c040829b0f11161e2c38a950382110c06c80d3113622ac155810f00b61a7c4db92a7030e00c408382230afe4b3c0b9878f05361fac6ae871924f126de2c38a9502220704221889b11560aac6bf829b0649161e08881c108ba110c069889b11560aac087869f0b0e37dc3858d8b053e02043c445878382110c06982ab021e1a7c2c38187006209744db829b13d30a7c6f249b7913622ac15583248b0f04440e08443113622ac1558d7d053e0c92208c89b11560aac088810f0d5e1ab434f85871b0a3974043925b030e009408b88dd02224cfc6c2928f0306016c221845d1cb6104472c49ab810e496c0c38025022e23764d580e08b0f0aac44d88ab0b0e187a455c0ed01e236c22c3c1110382117422180d30b0e0a6c040889b0556043c02d869f01861c1c3fb8717136e23746c692a7030e22ac6b749b78222043c02d869f1b124a9c0c38d6b020e04fa46ec111021e016c34f83251b164a9c0c38d6d1157041c93c4789a54e061c6b68107257d161e44d82ab0222043c35786ad0d3e22ac3c48a951c2635fc2c3808724b6061c08b88dd258e26ae07d81aa91bb04446bf92a71aba1a7c043810f030e045c69c803d0306016c22e870b10f2104620888bd87be12ec03883d1115f49ac376489b88b632222a3c111021e1a7c6c28e0d010e151a3c4cc8911560aac069845d0f1221e438581c1053e226a455c0e501e2476a44dc08308860aac088805b01861c1c3fb878d064a363457c92a7256e35ba43cc111021e1a7c6c485471c1d1e26088810f0d3e35f42a38de48e170444087869f1b1638442a3d2b1030d0c9657c817380b6020c37492ce8223044407680ef1b3e05cc08880ed1b4505ce08880ef01da367c088817301da36920b9c70b064e043c0b9811101de039407883250a8e038c3c4869f10f24b1c4d5811102e61a7c0368aed08e24e9a3c4c70b02e6044407780e501e20c942a387891a2e399c9228e5b0bc61fd66f78e670c9a19142d58e590b1e318a3c4c69f02e61c2c19383250c9a19142d58b0b064a05cc34f8b0d1622181c088873d81da36ea385c11101de03b46cf811101ca03b491f45d98c9a19142c785ab25c5151e7178e5d1d2232b48ed4325864a116c64485468b1749dc3c5454782220e4e07780ed1b3d0c9608880f101ca03bc0b9869f1c5e39748ed8327135604440b986ad0d521a7c0368aed274e044e2708546822305cc192811302220e4c90d8e1f09d64be4115858a872704440898443262505e61b68ae68223044c1c981790bb2044419281730d5e1aa434f8327070a2b9c1b68da88bb30c94713817988a6044a088c11302220c940b9817909d61764363c6af0d52399c70d808911ba381c1c28dbb04560db44db45d988aa36e2275d2ab1c7505e6089814708a6383a0a3c44326d9044e192817309d6051c0bc921b1c3e044c2c5c64d0c8a27c44f586070b5627a20e4c05b0456226a0bcc147056e04442758179052207248ea807f1bf60c1c58b8d6f0bb2091e08681b7257d) (ReplayFast.packedGroup 6 0x498406184111aa913be11f832509db0bdc0888d82864b08fc3288645064a0e44953839309d71a0c1bb8312872303b40888d78864b08fc08786510c8a1a7c192828f06d20dac1c88087254e496c0c38313031200c4083837704ba261445e43918d3e08fc087828f06d204446be829326623602192c23f021e1a7c1928087030e00c49568391057e08fc088818300b601a434f84eb24361fc422a845125f218243068e0f045626d412092d289d70e442219313047d0e46192823f081e0abc1c88081010638421c8c11103060afc11f8325081e0abc15b87f12436016c0618703100e1bb41c885e30c2a37da207c69f010e043c0c381070062496c0c492a7047e016c1b4825d06d622f404080c30e061c1c40387f70e561c5c0e8813f1aa90c9615f823f069e04446c08d8b1afa0c94221845127150c9611581111b16020c11f805b01864864383924b1afd0afe11f8111021e1944322869f05520da41bb933d062508fe088810f00b61a7c15f823f1b0a4cfc04392a7030e0e4c0188033020e0c9472d84230842396406f844308ba1164212854704ba18fc04081bf09da030a192c111047e4cfc6c2869f010e043c0c38107057e0e4c04183251bde2a5422f8355037e016c20880c286ab113472c4325822208fc99f832503623692192c2bf047e388c0888d850d3e021c0878187022e350c1c992e70dda201c38182930106016c936423f857e0c941aa8a9508be0e3c0e0808b0222043c02d869f047e39dc7138d891c1e03bc0c380810066108c210844308b210940618e6f0e06374c365880718a21e9428c8468847f022c087805b0d3e13ac2078187072600cc08384230842110c22c842509da030c040823f1ab913b602d87030e0e201c3fb87a50e2e13b493c8d6e89db0f7c233440f8222016c20744eb8222016c953840f9b024a1c6c980ef08aa030c3818707100e1fdc3d2878d1b8204446c984551b0203bc22c8d8d09de374a1c7c45d162d0d560e082bf0df604441aa8e271b1237cc07792a70e250d5615f83250ca219143c486fb26ca044402d8d931b0235f496f845501de08ac6558dc10222364c22a92df1afa191432685ab08b20d546c6858711590c960888183064a103c54a8359254e14bc192840f152a0d6434f8087021e061c08382bf07264a9c978805b071e35b4708808108224d14061441180b64a421c7c325081e2a541ac869f010e043c0c38107057e0e4c95392f1071e016c041926d0222060c54a805b0e0e1fdc38b8e770bc64c12207c38f08224a9c20781bd1ad5103e15f8325071e22442088393254e103c4438e26881f0c9444882bf071e104408881830e1608f427684eb08a2103c36344eda64a097c041869f010e043c0c3810724b606241c992a700b6030c3818707100e1fdc37c86ed0e2e1cf42768d37012a342c0378277263113b604184ec8e7b016c09f8d608e171cf438544b984be0b0a1c7c325057e04440c1838f152a0d6495383930a5e4bc41ac869f010e043c0c38107254e1cdc088818300b6235404180c30e0e1fdc38b92b5097235da46ac05b1c2235b404088d389764bd23f8ce2b1c12178c71d438f864a0afc299838e89db097c115805b245d0e3e322864d0b5604446c98d7d0b1e04446c0822b0d96280a1aac08900b61a7c06f825d03b207046514325864a2c5c0e083551be60afc1928355071e4a9c1c986fb09da1c4e11592491ad513b615f8e26871f1bec0888d8b1afa04449b68d7f03be020c6c080ef0382263c1c744e989da13a43f84355864a2c5c1928355254e070415f83930df6187c15887131c56221e6fb8d6d10f308ac9244713871a113404186fb0d3e021c0878187020e4a9c02d80c30e061c14383880710121fdc37686db0e2e1cec1c8871324f2356a389c69f010e043c0c38117020e016c0ef8017007a34f4115923487231a7c043810f030e045c7048d3925ce37921aac3250222362c58b82bf022236040888d7d0456187c1588d7f03be1134041829501de016c0e0936a864b0afc087805b0d3e034c06f844308b622ac0e08355254e061c018810704ba117c1928e6b1ad6020c94d4325857e1a7c06f80d3021e0d540c3803104ba117c08b81c108b6036419282230afe16641c8445f9682365c704439187223a3c7098e7b1c5e02049c243258d3e037c069810f057e0d540c3803104ba045c08392a70382116c455844300b61bec22f808101861c0c40386ed0e260c947158df725ce351a389c8ab1bf635249738e2e864b110c15f86fb0382116c45580df06490d5608881c108b622ac22180df1b02362c6c68d89052a0c9215fc1110306043c02d869f06aa0afc6c2933f1cce021c0c3928f00661c4c040829d0bc6396c2118e59088611644558e5d07be06fc9164713857e151c1528e0c857f0d5408782bf0e262a5415385df1b820d62389c7130ca219143c484108e7b1a7c043810f030e041c95381110306016c04184510bc6357409f87190fd61c2406180ed1b351c2e0e0869f010e043c0c38107254e016c70d870b01024d1438c87eb0e121cf40614713857e37043228355057e194438987890c8a19342d58111021e36346c98d7d06b2040c365858f01120a9446980e08e270d540e088910ca219143c480f10e6e04446c98d7d1b16163c0b945df8d5e1ab434f89aa86b3044499b42bf86aa)) (q (ReplayFast.packedGroup 6 0x2994142822d253e39920c7cda5035e01fc71180f300be0a4c22780c30e121fac3e38703100e1f1427886050d5232bc35686950d3e39742a683590a762c2462e852b0ce61b3440c881d1036203c40587710fe6063c19582db1581063e2ee85e506521a9c31d818f084e1214285435d864e2baa0a3c10f06ba1aa4357810f070a051c1c980b919ee3324375836d0d962d1a1aec0b90726335a12cc0890d5e1aac34f926f04b1051e277869f0562022412e81e304b2097c08786fb037201fc1ae8df71c56375c6d6805f044a0db4079814724610d7608784ef0562265c35586af01120ac434f825904ba078c14681d9004e097c0a386a90d5e0e1437d81b900fe1ab42a3858701f2038422d854d258216346fd835d1b3116363288645062e01fc0dc86fb09d21c1c3fb873b15f2085411281531b95161e05c8cd119924bb4981805f06da48c22a3c0b90d5a1aa434f8cd71b3e03e427880e108b61534717853b16862c241a88c5c8a5f1c2406144ef8d521abc0878385072605e2276c6af0d5a1aac14481a909da0c9c27784f10d3e2b9c50d836d04c63412277c69f1b3e34440c684f1123913b67048d0d1b3606341b684f1124905e605c869f19a6335c66486eb064e05e2274c46d1c5e36c4079926c88db111406180f701ea367a211d2cb2599104635486ad0a9a38246cd8e1306bb0db4278853b1685072605c8cd3064e0d72087c69f021e033c06d81ad039236146c58d7d0106017c14f93470722364c54381d504b209742288d7b1a06097c00f804308220c8c0738d78882302e4662842923a63632207c0b90d5e1ab467b86eb199232b466981d5035225c465d432589e232b4192435d8d521ab42a680b90d3e1bac6758cc90a762c220e4c10f03920d7472d438f82b2069a1aecdef01ba32247338e590b1e191432685ab0d5e1ab46d284f10fea178c7068d5903aa06340d4896a839319143288317021e0374644835c821f19443228317021e02e466281531b05043e087823d081e35645438dcf008637bc02f81c9264e396c03f88910d3e0224152825d03b239641c6838f1ace04340db80170db6202438280c301ce36921c7c0b9071e337a207c6510c8a0c5c0e4835d871e191432685ab0172334467b8ce30dd64e8a0e4c0b90ca219140e48cc5071e0c5a0e4c10f0d561ab40ea889b088208f405c81c919be396c72e8d591cb20e3c21484f11ace12ec5da41c980fe072444d810f01120a9434f825904be0754543823d258226441ae8393871e4cca1aec0b906ba339a1c7c6510c8a054c187435d817233446758ccd19760a7c021842901d60c8e5aa8098821f043c0e4c1bb03823612087c6510c8a043c18b41118d920c8c274410f8392043c088839086b3369435686a90a9a397429d8c56864b1ab4354838e8223191432685ab02221abc356869f064a396c6f78e591cce2c1c2c785e3163605bc965897c864b0c9c192835d1d0d0c9603283270d3e0c942f186cb16490c96322864d0b5603fc35686a91cee13c41ac8325071f15341c78e9087234c6c236438f8d3e0c9c6568b090a7636ea1aec6cb0b190d6634f8327195a2c2c70385851d390c96202804b00f1044605c864d0c8a1a7c6688cdf19ce33dc19385e30b560d74671410f913604441928d8d1af203d40878c88864b322444d81c90222043c15f83251cf603d46d64325864e1aa4356854d09e24e9a15fce5d01ea369211fc0b9199203d467541c99c2207246bf8e1b1bca383427885d91c1d072644d8e13055602e466980ff1afe384403281110d5a1aa46cd80f5021e03842a684f111010446088829b053237ba088c9e91c19043e960844311364a1c061810f022203340c1c2ab05a9044644d86a90d5a153405c86af0706249c05c811102a6337a088c0b9064e054c37593a6821f1c243f587c7088638446bf8e0f1c26366c278853b0a5612c49c98e1481730d6411f84ed06b202e404582bf064a02c405e823f0222043c34f8d7d1b02060c6bf82af06d209741b580350392108a0c1c2bf022236046be822b0172362419280bf016202f411f818300b61934322838f243616ac96f89ad132a4af493886d9248a0f7c6c6438f847e0adc9c040b981720d669538325037e06d46aa40b9857e0c9405880bd047e0444087805b0d3e35f46c0822b0172022492382af04ba097c1b481d9247102e611581111b160c9411f83591afe0adc05c873f0c3e186c3e4845b0afe1e446c692cf1b110c9611f832507260e44207838f1c3d103e11f832507260e44087869f05660c1c1b4836b152a022c207925b030e10442ef8189020e117445e829d2435103e192823f072613b41c84393847e043c07680f1135e0e4a1c8c3250116043c34f82bf0722061c019842301be110c22e8b1d081d0e4619282bf047e044402d864d0c8a35f46c48d8104560a4c9b2921b0b5611542c78cab109e4862192c23f0222060c087869f064a2a54159836906d60c1c27788ab271e0e44043925b030e0e4c0c48107113622f42f1921a89df08fc192830705ee2a54277852f00d24c5a297c11103060d646bf82910486360444d8d8d1af2354c35686a90d3e15345638d8889df08fc192810f0d3e0acc17b83690d5e1aa4277838908231a7c043810f030e041c92d8189047e0acc183836906d62a54033805b0bbe22f406684430102) (q (ReplayFast.packedGroup 6 0xd660a692568187043c0dd82bf01fe191432881870626071c92682a90106038422183591b32366c682805f053213c42f185b91136103c6d88da9018610a41c6870d08260d763bd87a086b306ec278810f0c8a19440c38313038e0aa492682bf01fe1abc35681a901061a7c70585e30b72226c20792c1029a495c48e824324c10afe1c78187821e1a7c154837716260da2088c8070e3d043e08781110ca219149538310827f01f4074826700860252088c2bf021e05ac05c835d152a117c088933f19be396c6d28e2300ba06c40ac808301e6350c084815f1cc2113c2a341118d521abc15f8385021e4a9c05c86ad0222339c7158dad1ada0db40af8e7f0a9612cc29c8b3a82230afc1ae8a9508be1aa43578385021e04441ac815902be14d402e81bd030e036c227813f1a5e36d408484b308d904fe35486ad0a9606f42c380f306da017404180870d3e04fc0c2818924bd161e34f8e33096614e459d8b0106a230f209fc05d0106019c0188107044615fc09f87190fd61c243c780c301e64ae20c3c10f057e1aa43578385152a117c0888535037a01741ac80870d5a1a7c92d81870356041c07c858d0b0e1764236c1410e321fac38491d308d917662598db48b1b019c22180e1056a1cda2c3c10f24b6062415f86a90d5e0e1454a845f022214d40de805d0106161c079836d24bd161e08786af0d5a496c0d580f90d3e021c0c3810701060afc54a845f254e38cc2c387f11691161e03382b501c2389c22d88b31c5e03d497b453581060afc54a845f021e4a9c2c38535089a35aa2c3c0611ad5044604192a70172335c9768cc3199201740de836d022232fc084844f2535044605c8cd319ae328435786950d561a7c90f8cbb0512098c5148a25145a28642ee85e50221151e25992f488db020c23680c31c5e03cc6d84535a54e35546b081b301e60db40618703100e1cac0eb85391ae114ce084813e857f0d7415f8e3d0172337c07f82a709d90afe08792a70ca2191415f83108a570a2c285c0fb05a90afe1ae82a7057e13be07f84ec896f00cc1e142bf86ba0a9c08780b919ce0afc67b84b7020613b618c82d4896f02e454a8cd30bc6114414d92a71986017466481b301060a9c675823f01861c1440487490f3212dc5a2825f049200540ee8415199a10a448b8cba896f1c243f58777053602e466481b306d61b2c1ad42bf817233240d98083054e2a5403380870d3e226c0e482bf0afe188c11180dd0062061a213c69f0edd0e3e05c8cda86bb14cc0874359808e021c35786ad0d3e4d4a0bcc1fb238d043e0878a9502f2362c1c88d89089a0e341ac8a95250e36146bc81b31b1201846bf829b1b0203cc06187070fee1c5c3c68703100e1cac1b686a90d5e0e1415a80b9198a019c3288645071e07841ae8223062215fc0eb815507a60f5c2638d8e871f360415a8a951afe1abc3558d7b050a09844c5861b046616646c8435d9b12018405c8cc502b2054c990435982f2362c0878a95072236241c6844d056a36146bf829b250e226c0e48d8d1b220f746bc8061036603d49344355854e0b42192c0350785072615385990c3505e60bc8e5b021e2a54706928703920c9473385e30172337c35786ad0d3e2c84634816f1c7a0e3c4c14325856a47541aa8da5035e388c0798a9508be396403080c30e121fac3e3870510121e641c68e0d195e1aa435686950d3e39742a684f10a760d642098b090a5617742f28427065212da0bcc6a90d5e07241c2810f152a1a7c0bc8e2b1b5a38441b6835c82f3043c0e486a90d5e0e140bc9227064913a60f0820a882307841044393888a11447484325821e072435486af070a2a541c9832508210e4e08782b523aa043c15a81c90d521abc1c2817903722a5422f928700ce2c5c06980cd01ba13b420884ef0a8e011427487050e0e20243fb87210e921e34906861b152a13bc0dc80670afe0e4c1ec807887270e4c1e98e6f1b5213c407b8c2682f32a540bc440f881e36c40758d04881f03d40738d20872711342228e6e857f02e4669823f19d6338c679829b088a01841c683dd258907260878a95250e019c05c81bb0392337c72d8e0d1b4a03fc22784f1057e399c31f85e311620d642308e59252a1e6c3cc87f710121e3438280c301ce345c29a804500f205541ec8e6109624e6215fc44f0172337c6d28a951136397415f8e59274214ec03080c30e121fac3e3852b097612c46b381551cc1072608782a7017207241c98ce68393043c15381c90726103a0e4c10f054e2a5444d81c9072703fc1c982d489df1aa4356854d0d3e01847078e6f1b520c9c29d887a87271abc354818f86320e0a0a3c0892391043e08781471b0a35f437d8d811af203cc6c580830366017c4c780c30e06201c3ab872b06da063c9b080b9198a0404112822d1af64a7c6c8418f9af203cc5478d8c828f051c0878e5b031e399c72d80b919be13c46a0839309de142c733864d0c8a168c684450b8202018c35786ab0d3e101494f8079003e0114146825a89df396c2788e671b4a06bc03f8e2301e637bc02f8293264e030c38288090f32383494a8e588727369435686a91cba15349cb418f9bde36940d7807f089e13c40c7936f1c4603cc02f829301861c1c3fb873b1c1a02e466f810108b6388c149805f0d5e1aac34f8619161e31a42bf8241257a) (ReplayFast.packedGroup 6 0xcba613c1e304ad2d26041808116912d569ab92089693155c2f64b4780be1e449619243250a003410a4b45810611443ca4b43803a08124b8c1d112e202525a0c05101512cf6029820a967708dc598c38d07ca2cae1e98b25915e01ca58fc05d09761f2c8f78140963b010402e80e7162614cc58dd2830df12c4e0c98094961b0a541b683569617199c1054b07852a0db49724b038a2206aa580c8af00e12bfe02280a895f700940c04af9838604740bf4aed8b02184a573c4e10a9f153c35a854895b302544b881d2958f03fc547c04b23b92a1e0de92fa94c301242038078946f0b4406f847a945b040c1684a29807e01ca512c5150d89286e040829b15f527c6480821493d30aa41bb89aa936f0e641de428784fe0a1a4d7c1db102a4dc24d6c80f012926ae08182d4932f11243ca499586f61b124c8c73f08d5263e1b48347131d05d619381b902e9263e17091f2930b14fc2324547838e01942a3497d83a6025c4b8d2e10e5925ae10a801507a5249e38886fc8fff4bfc38892990ffe01c248bc03b00dd237616d832a91ab074c39792990a6522f608091e09167144c25748b1806a082a456c53f03a522ae0a0924f0435005e0a091ed002d226e2bc868b0bad22462bf85d4910f00d41df48818976050243dc79524c5213e15b86209063062409d481b804e081240cc25f0155205e97f8072902b1bb49398212850f10ec0554283850e1b04141481190221be2409c57907812046941870a901f04340d7880d8dfa4a6497d480b812a1bf497f806e901303f421c80aa900f1d3c12447ff825a130c0a047f78d4e1e141b8439987320e5c32c47f580de1fce529870a8fe31bb43f7d28325f51fb627d87188eb303a402182670eb10c563a592990e150c36186864b06291d6603e8758864701f419147eb80be328a3f3c05f25b1184615086108fcb039c96847e181064e120b9c44d02e51b6603086d88fbf06c493f46e181021b823eec44926bd1f6e14a93608fa7020c94a47cd80c24c323e5c44f256d1d9e03e87668f931a5c8de47c78b5a47e23e2c69f23f51efe5958b308a6706c429947bd83624bba3dac1b125491ebe22393688f4701f46f146eb81721baa3d0c697146d0f9e1f483e680e7016c039406f80b601ba038c05b00e101d602d80748bdf1a642f745ed8d3217b22f4c6990bd1179e34c85e68ad7197c2b5456d8cbe15b20bac07f02e9084e02f8212813301f404c4249810209220bbc07f02ed05ee03f817a87a701841e9409580fa025220ac08308290f4603083d087af01841eb43d580c20f5210bc05f042d086e02f821a842b017c10a421980be08620a0c05d0281050e02e8142828b01740a244138106104a20bc083082d025e03e8096813701f404d42ef8cc60bba178c66305e1128633084a0893f198424f449d8cc21272176c66305d90936040824c8833020c20c46818cba1a02195c69d06550cbe34e832e865b1a7419646858cba1a1224dc66109351b3634b86cc84970204125456f8cbe15ba2b3c65f0acd15a632f85688e33203c38c4751901e1d4236fc7f70dbd1e663fb87dc8f2f1fdc3de47118fee1c423cac80724e91b5e40386d68f1b201c3f34787900e1e5a3c2c7870f091db63c3876c8eab1e1c3aa47898f9a1f2a3bdc7cd0f691de63e687a28e531f3439447778fde1f923b8c7ef0fb51dbe3f787948e931fbc3e9474590361f8239fc77b0f5d1cf63e487ec8e771f243ef47378fd61f1a39ac7eb0f7d1cc63f587308e43202439a46a7902e1a9a38fc8150d4d1c6640686a68e2f204c35346e390221a9a00bc6e3002d1b7e36f80168daf1b5c00b453581da016c29a4713864e06e414d83568e1b017c68a470b821a1c2602e92248e0f198c994448181121202382c08924011c0e33291e48df7015c8ee40af810a02ba055c085015515f6333857c883b022c20e442181161082111c06704450976044825c84ab022412a42578112095a12dc08904b50cee34f833a8d1b199434644af8cd212ba054c0850151029e04280a6815b0214056407980c601e2347c6650d1d1a4e33286928d23199434843418d3e0d0219ec69f06790ce634f83388de3021c8db4181810e06020bfc08702fd061604381848187102c06144278112109a36dc04923bd1b26080929e8d8f02e467b4683817233ba31fc0b919d518ee05c8ce68c2b02e4671460d8172335a304c0b919a5181605c8cd08bcb02e466645df817233222eec0b91985176605c8cbe8b7302e465d458d817233122c3c0b919e5151e15b931e8a6b1ffc03744eb84be0812236c43908f5117e37887f70eb64d820d2c0ef25cd068e0d286c30345108e3018284873f0a54079836d05810e460dc8391167a07421c8c1b900be1d121c3c579077d0dfe3d2846886b34a643ba42bfa54207563e48778830f0e1c35b837e8187043c328864501864a9c27540c38d5e1ab43288645030e0c4c15f80c303aa06a40a6925712de13c46c140c3857e1914328818706260d6406186af0d5a06a40a6925713050d6607f86450ca20c4c92686af0d5a108c07f8085008a1abc35686510c9a09ec0a6807903e2069c0a48037073e02a2061c6af0d5a06a415f86450ca2061c18986a90d56030c6bc83911a06226c2208d8d0a9a14ec21483591275030e15f86450ca2061c18980c30d5e1ab40d484f11062)))) (q (q (ReplayFast.packedGroup 6 0x364063854b08fd0c7e18f922580ca018c0b351e9a3d248941f183df22f548968b883e922dd486e03192190f8e486c1ed8f3c863f0c7c1be8e0ea43b12ec44e431f87b23a648e686c50a960c7c707521987c6486218fc3d91bf6018c1bb922524523bc41ed831f1dc24872778c06500c63bc479d8edd0a7648b625d8898a453114c033806500b20f7c1f190b9222a419c8c880ed0976208c73b522587b237ec90f90c3063e3b8290fc06500c63bb479a85391dae12cc44c521d87c20f8c79e521b80c61f1c79f521987be0f948d8520d83be1faa900c3d91d7947ee14c92d4a3bb036406391dca3f3089c4d751f5857208ac71751f18a1e0ef28f4c0631e4e3cb41ed8f2a9dcf3b9c8f2c34502fd0f3614981db04ce0c8c04c83cd0dfa4c1c10a51e186f626aa6f9c2251be5477e0d881d6a3bb10dc23d51dba6ea18228e9c0d7018e0b428e6c0d900ce018c014934b2397030c31d483180320f64076806700ca00941ef83eb208e45cc87e81b1102643749b886f30e6220c40e951c9805200641e085ff077946f611390dea36f18b41774fb9967a3ee48734e2b80ce4434715910aa1cf439c1f490e4a187430c1f483eb2349430e8cf83ed234132ee27c8cbb0ff541d626c83bc9f870f646fd4fb9844e212a75ec0d9018e11ea406c18d10193ae603180671d6e035c063829f05263af46538eb89ef7163c150928525860f5c00992f69d8b3b141ed8ec29ee711fc7614f718f1e4b0c8f6928500160502792c5570be615a2788c55b0af9386e70d8f109dc3035c06385d70c020b423f2c07f0fc93a9614f9248967b15e459e4e9d88fe400a2d4d21305e116962d486470b493a6601480190cd2199c1e04e9183623d0a747c03b24f9204e014801910253a2e0128019033a04ea743c06500c604a40b04dff8af237fa406c03b101a025a493c193124d39ee73d907503223de273dc19303163dc273bc29f197d39be3769283028939961c684129ba7035401281811ba61f62730d21305d9397672e8ea503223b8272ec19303163a8a72dc75303fa17ec2b74927812e249c096482180c601f404188211d5e10cc7944e5980c63c9c1ee8f2e965700540028b2a9c8b01940318edf07ba3b5a6bdc5fb1af538f6031806502c1360e33c831b1b0538ee30086c49c6f121424d4e3385aa3c82717c06700c63c34861823121e938ae033806307b60fa47864e279126133445f4e23844a089c7914d679ace0bb270fc61f0b51386e1128f24996b0d3465a4e19a4260bba70ac3cf108d384e28a8517077938461168ef69c1f035c06382d49c1b08ac11390d09c17019c704c55b0b4d381e11591409bff0064013820a9bf70364063847e9ab31af46ac4df78de61e3c1ef937e961b06cc5864df385261faa36cc6d9042937be12e82571bd30b846f2c3450675378e1508214902f119440b87a89bb710cc20f4dd7821606440bb4dd3868e47320bdc4f102f5373e0db810d0281371e02e81bf26810e761ce86589b7f0a6410d4dbb81f201e265bc343196d36e6032806302c536d60338223005a03826d4c69f06861b126d2c6d323e1368e24783be9b3f155c2b34d5d8c5618b46ae4d9b8a2215326ccc66b0cfd365e31a856c8ef31de43ea4cad8afa015c6564d91869a180c05282889b1f0e841d88036896f007425b4d8d80a202ba6b0c6631ac1361687690ff0bc6441a6c1c6d10d1d27c64f880729b03138c3484d7b83f215ba3bdc77b093535e62828b549aef145c2204d719f863ee40c68f509adf02140448289050618046a34d678e921da26b2c34b1a79231642a85bd118935868f4870690d71fec9098706909b21ac0fb81fd109921ae41d81f910d517b620685ec9abb127417787b78eda1eda6adc01b005a08122c9c5930cb13566585828a9aab1c5c3a485669aa70a246a8c0d1018a0b52598c44d1661351e00d802d041517a663385e89a8711fc2204d41807601c43b287a29a7b021404385110351219e09588669a73064c0c58f729a6f034406282d08f671ecc371471f8e3e126a697c1911ef534ae15681e9044534861538d149a3f014405541ed83da07bc32c4d1781020a449a04d1583c2088a688ccaf069a02a236bc05f03b61b5a686c58f07a9342e041844f0f29342611b91049a07071419b817e8ce319c43664cf7854a0b42679c2a504de078c12a43298d3a0ca49144cef8b762e5a675c5b50b5e2e4a3e7c7cf0d012c0658083d0964b111c1ef8b2507a9339e214809699c713c4209400988a2178c14e80eb0852025c37c87470f0e105420b8009002a2d140b8824c99bf04240868f4499b74e240fa4cd784c6077c0fa4cd38af2082a668c057006d33362b08cc98cf61962662c0cd0196187a04fc2cb0692180c04f8288998711542c083d2997f06c494e81448e0b0cdc3824cbba676128216bc5e9069e08f419c42cf85ae032c1674781a40a1e0265bc35f05c20ce265ac517014a06aa659cadd134a16f456745558aaa15a2658c5110a950f1636886c487770eec01083c4995f03f40554cad872a0ef238fc77b0e3d2d262f98b489957194c2be8057072e0ef23b9c773240a4ce2401c4c510061272652c55f006d200e3bd880324111ece3d9849c994719ac9044ca18abe157401b4c91868a1b12644c137095d319e3bb871698c71a9c313920898bb4d5c33f432f85b6) (ReplayFast.packedGroup 6 0xc7c1ec801900520b4c03183bd09561e840328ec485a70dec18f815d05a50cce0328063036a06fc76642d3884a1e84229837b07b23a6418f80d701aa031c033806300b2176440688210a1e0f340df84bb07e61f7c1f290031fbe477421684390a8a3ffc7ae8fcb0d8a020c07283ed246239dc7e08fe71fe60ccc1be82d3196a49423efc1bf08a6036406b806700c601647618eb70fbe3b1c21684390b0a3b0474f8eb50f96039c96192850542187c76443f38f420c7c1bd880d10420f3425d84bf0b5a1a2c41283f30ede200434288a2904b0c7c1bd868b0f42203441083cd097606fc287845307b23a6403388251062211c21c84331fba3f9444c8ffc908f019c02c8f591e963d3c2168f57010648c2418c3d91d32114c212850f079a06fc3458825106210b4072807d097606fc22983d90bae17542bc857f1092019c02c92311f9a08c4423484980ce01647eb8fe31f9e1f2c4579370906320c47f2482580c61764372cee111290f3628780630bb2109422983d91d32035c0328fb323ba10e42a28f431f521b140da83cd23c23eba1e6c06500c63acc072803b07ca3edc0338fad00b20064013822b05260f3419186e51f55208640687a107b2019441084bb1bf63eca410c80d00c617643d0845306f60f6474c831f00ce019441083e5104a37ec7d98fdd037e21247ac843d086610fc7fe88951fca226604180592461212603185d907b23a646fd868b084a20c47f28ee110922256707837d86fa2652424c0651f66109406a80250a2e06047e383ed1f7920c6072803b00ce3f7402c8019004e08ac14983cd06463f54372c25f0dc9209606c80c71d39208603180d9018e3dca406c7a108a60dec03183df101a14ec75a480d80c61f7c75c80651d6606fc21280590dce03d475a46e78dce11a23efc07d01063a7c2198ec08f430dec18f87a10fbe3fdc0318ebf07d63fec410868b00ca3ec40df844901e2019c7ed83d900b2203494292ff0bae15e49b88fd29043019c7ed8293053e3f847f783771c1d203606c807d01063d546ed8ff48fbf0dec0ae831e8f430dec18f83d91f8605742a180630c2a3a648ee85450d8a00a400c8fc520ea018c75f80651f6203b40df853101aa109421684391fea3d54041844f00760fb47dd87a124a206244be47a180c63afc07680d7018e01641908343068a0ccc1698fef160e3f821f6c0ed07d90dee1ec8e99063e03640638065005200641bd87a123ba1f7c1de8425087220347f490471f2e06fc410847e90471db4178482180c63c9c0728065208e0e3c2a290a30d8a3a2c1f69082901b1e841ec802900321f7c1de842d23ba0dec031838f1d320c7c032880d1d763b5479484bb1bf615143628e8b1dca13c444b480d8f420f643ef831f01b2031c03283e51042413c25d880d08fd208671e83e50f420f6401480190fbe0ef421691dd06f6018c1c78e99063e019c03288131bf6151440686c509763a2c8249031201640a427882271091203625f84e3112a228c44b8cbb0d091f7e18f84ab1c791e8618f80630f4212ac75d8fe907be3faa3d0c06307b2019c03287df0f423cac825910107ca06fc25d917d1026437c852803f044e03b4737806e8f431f7c22983d9005200641de842506f6018c18f806700ca0f7c1ee8e591e123b5441081bf09763bac07a853b101a153434484bf00b239dc45187a1114920360318065245a3b523efcfe922de428c29d80631e4e20c4851437b80c60e3c1ec8e99063e00a400c86bf0d6a12a41de850f086a10c46e987df06f645bc8b6908309e222a429d90a28fbf018c1c786bf0052006425483bd0d6a3a646e98431086a143c7958f291dca13c4454853b1dd50dee1ec802900320c7c25483bd0a2e10d401283df02763faa18fc31f07b200a400c837b0a93143c28683bc895b19bc904437b86f60c7c1ec80d9018e10d423c43ed821a20321bdc31f004e0dec2a783ed243e38ac86184ad233e42c429d8fb8895b0f640328e2707d2416425684b311290fb62a783d907da389c25884ad11290fb690d806700ca009c77883df222a419c59e84bb21d2089c423431f80ce01940318027063e0fb41bd87df104a114c90d85491e463cec76e8f0f01ee0a4c25d8823167a371c77f924303b608941094549904a018c1ed84b10a923bbc44c482580c601947998f351dae14dc259854911311f7e0328f6b1c561f7c1f4905922a612cc7fc47dfa18638ac0328027233e455482d844904560a4c59e90e70a9242c429d88250fbd3dae033806507c60f7c88a9067245245721f6c31f07b20364063806500b2009c7bd83ed07ca0f8c81590371f6a410c83580ef04562cf4817847b204600fc2128439036a0f347b55037a43a0fb2815c06700ca487481b43ed80ce01941f6910d23d240ca1f6c31f1ef60f6406c80c700ca0164013923320b63ec481f83ed01de08ac149905d167a11ec815901f085a00fc0da905700de342c3765233863e48cc8f49154a4670a4c7bd822b01de06fc924523181de08ac149879525ee1bb4001806ea45312ec7fcc22b108d3dee03280631ff23cd490e8edc8f433dec3d04ff980ca018c7fc8ed723d312cc44e4ff989622272762d21d1d650dee1bd8ec51ff20fa47fb4ec587c60f7c800437b80c63b1475f431f863e48a41bd91e89ddf14e4777437b86f6383a914c6b707b2)) (q (ReplayFast.packedGroup 6 0x640cf8d11085e3ba228ec0e712e112f68e680d901ae031c34589ab1dc211fc2eb82d10a86199c6d2446d80fa020c7c343f1a676126a1f7c4930cb10e460c9818b1ee90e1e16981291b710dee1b985410f121e0a1abc0d9018e11b213fc029003210f441041f5885a11ea096c1bf110102fe133809480230fc416980670022428c84c80bf213e04b48e9827f03ea09ec84a8227018e00640548da700c618541ec80d9112a211428884791096118c85741f5a3a609fc6d380630c2a10f444a412d80ca407c0848067213200f41ec802900323de407281f506ae1bf404a809704be109440d909526e21bbc387812d092a0ef21abc1f51ef20394032901f0212019c84c803d07b24bfc388806f26e204b41179095092a204c85941f59ef20394032901f0212019c84c803d01ae03540638025031239ec0bf832106f642ac0de829f150e492438d822703aa42541ab836b059a097c13781f521350dee01280d502fe0c8406b80c706ee340c84d92e903eb019c84c81df053203941ec8029003207d43a5874f25fe1bfc03793710f4608bc84a8425070e42ca05fc2d300ca004480f810900ce42641f880d5004a069414986ed0e8e4a0c54390ab017e06241bd8f791cf6340c0bf909b0642335a1bdc2d307e2004405f818900ce42640d286f50ebe0a4c11580ef018e006425c80a6817f019480f81090252019c84c81a50dda4a0c54390ab0dde1c8438792e101de00f41ec812d092a02fc857802900320ef42128439012e3de205fc067213208ac07783d901ae031c0148019004e0fac8598813077a0f0484a84250aca076c04b81ff1ef2097c130843d014e426c12a8705068e069a008c2d307e200f41ec806700ca03b41bd87ff07220fbc05e80bf036240cc82c903f0a76069411586ed0dde1bdc939870f0e7e12f424a812d0022084a25ec02900320ef4212846887df0fc4169806700ca0fbc885905922a606941158293103e14721f7c3f105a603b401e83d900ce01941f5853b03a61cbc97f871100de0fbc3b781a5206612f4887476f80ca455c81f84bd9026042424a812c87231b9c1ec82d307e21ffc3b783eb07220fa425e80630c2a019401480191ad2416c82e868b1c261b923b7c7ff06f60fc4169806520b212f60848e0f06d631f21c8c7ff06f60fc416980ed0252019c032806302c2058c40684bd22164164845876f06d60ddc1c891868edf019482c803d00b21dbc37692830a651dbe032905900ce442c07680d7018e4dc487282cd04f6097c4d68f9e897b12fc1f882d301da01641f5876f0a621364271882d105e20dc0da84850cde074c33f872f0ff24a643dc85330979203606a8afa8a3b06c408480ed00b21bb437992830f2a1cc43de851d03a51ffe1bd83f105a603b406a80c700ce019401280190312064c0c587ff221641647cf908b0362029c0bf825f0642203496d827321ca44bc9b881db0532336a406c06520b2019c8859153101a21e23ffc0250312035416983f103021ffa410c4a9077920360128293053e0a648a68d0322411ffe0c5818901da018c30a80c700ce019402c80191b0e39ec83e9083201e02a40d8843d086610fc84488950106111484087df834a0a4c93d476f8a7620ca373ce8705a5067e06a80c7004a00640cf91e5014d0dee0da83d901b2031c1bd847e87e71d940d243efa3ea38bc11390d486f70fc416980ed007a04a4063801910421cbc97f806f06f61b9c1f78d11106a035c0638019004e32d41688205104d0fbe37392ff01da00f4031861507b2019c03283ef206637c408487ff07e644321f7c0ed00c6185409483d900ca4dc41f7816307e7150c1f943ef8032009c5858dd086f70fc416980ed007a1cbc97f806f08c204a4032806306f62c0c3ef8163097e138c41788370cde170433f88010ede0fba1bdc3f105a603b401e872f25fe1cb497083d901b2031c406837b1176025a413d1f51c5e4dc486a481b8032206a412c37d05990dee36186bd0d82018c30a80d700ce3e5c7c281a506f63e42406c0d701aa031c03380250312064c73d8f8502fe06941a183451019208629883f101da1f7c0e9480d859a3e423efc0d50312009416986e7030239ea373c189018e006421c80a88bb3064c073809687e30b4c09483f11b71152601480190a910fc62ec83d90052006426c83f123e21f7a1f8c2d300c617641f88f331dda03d40328ed7036214c402c844911aa1764369806300ca3b5c0d883f11e6614c40338f0d05a6035c06380190312064c75880a9084a38cc07a829300b2209c37347df85a6018c2ec85311dda0fc479980f50fbe338430a80c700321b14406818903263ac40548603014d2036169806307e23ccc07a80651dae06c42ec853100b223523efc06300ca3b5c0d8805911aa018c0c98eb101aa031c0318025003206240c58ee7014d1e860c9897c87e31764169812907e236e427180631e6e237c2e0885287e30b4c031806502520fc40b146eb8082039c49343f18b5a018c2308f27097e1a2c1f8876f10021a1446f45d987b20364063847f00c63ccc776843b8a7622fa1f9c5450d8a0364063843b08f50fb606c80d500ca018c01480250bba4d2c52b84bb0dd6225a1e6d1ed02890dee1be89aa863f099c04c42d3863e0f64014801905a60ef425587a101b2031c032837b07be11ec90e8fb286f7) (q (ReplayFast.packedGroup 6 0xe72411c8230d4d2df626284cf186529062f98a40941b17dc2fa8a0c94df0d0c170835f0675290e53785fb0bf2290a537ca6f0bfa2f5a520c5f70bea29024a6cb7d171624d4280894c9717140c2848ba696fb141427f850712752da64ab8509176124166ae8904906b04ac41a849e967b198c5aa4a1b943631d259dc69f05c23332595c36706712c963e88568963f1a7c6484b138cee16aa57fc42f24112bee28f8c28878b0d241e24aef8cba197c5684aed89a6132c61b48bf91c622fc28f889c95b70a9412e4ad9820201e2543c6650d9e1b1252bc4c917d1286e2608c40935f121461648dd86a22d5c90388dc935b4ce490a8b5683df07bc0f1857c932b13142688b7892e313142688b7a924f13445c54915838604740c04905a41212763fd92132676127244bc697112d23ee38c86e30ff648148db868091eb146462848e78b8e156c47348e986ce0c42473c6770b4123563038b96919b181c60b48bb8a36147c5f245a98992134c5b4442f8b521fea1f3c42f07cd05e62de8178915300841054803890a200a1e2c665078922961e78590900719bc40148a3930e04ac61048998cba198455848978e321fec5ab489580ba32fa43cc6970e321fec6cc484b82ca0ff40b0484983d20ab412e48478b56173a422c117027520de0e78b58899b133426784c116f9209e29b8826893b127441ac63905dd20ce34b866b16a920c69ab8684905f23642f988c2905b133c2608abc904f14ec6d948258d2e1a6456d481781e2205a410c44d1675206e0738ad8903306e450d40b181e602c22a2c0e70a89204e35c8d58901b03c46fb480b81ee0b1a3ffc0ed03a51f7e0788b248fbb06fc58f47db88aa2bb20b9c0f102e50c7e021831e82f706ec0bd47d38be6367a3e6c4551a191f2e2d78cee8f93010458946e185361b823e3c0f50fb91f1607987da8f7311343e947a3853a1f323d0c0610f951d9e01d87668f1319743e4433580ae0cd2013c0fb004d176602085d88f0703fc1aa428781fa0a1a299c05d0a651dbe07287a28e0b01fc0418d8b1b1202046bf8a951afa4de46c9864d0c8a1c123a5c69f030a00cc92880dd2696071408743ed80c60fb430a4721808a36ea388c0df08391c3e2c786728e0b163c2d588cc8dff0b8418746e78062007410546e5a70e00040078b008db3294c038467580924c2a339cb2b0db1186e0ef8dbe8a9313e42a446198c32321c2fc8bde8c3317d42f98bd88a93141c282893887230e4469790768a87143425744bd8cea19bc3398c968953040c2a744818cf6156c2d0442f885e1f1a23cc0ff05a910ee8f9826f0f890f9e2178f3d07ce3cfa217d21921850fce5ca8ceb172107fe01d81fe870f076c14f821286af03e457f433584de15e4199c1e304110b4e075844b0645065e27e819684ff158c01b427983d2120213ac57900ae08242eb827504f21a240cf86c5086a11da0ffc0e5101506960d281ff11f607ec48241ff83ee07e448a41a591ce23d40fe88e8817f186406f861a80b30a9c1114029852a03dc577402784e6014405340198b1e378a008c38700ca018c19a8011004e006476683d901b2031c23f83df00ca408200cc02700ca018c19a85dd0dce004416983d900ce02fc01e83df07ca3a6400c8425005201646fd903520d23da434586e50bb20fcc820405987b23a6403280630bba1afc35a8dd3086a144c21283d900ce019481a90691ed24044218881300fa17640859061085e40b2014c01907b209fc1ec80d9018e11fc1ec8e9901da0f7c03280630bba019c02c9035087e10cc44a90612082020c2268293034a1bb40da879480330f6474c80ed07ca0f7c01e806500c6177406c80c700ce00a400c8479206a41a41de83bf0d1612a42b285790dca40b4820822703b64dc437792e10e4202c40ff88191ed1035628b81aa817f018c19a8065004e3f0c21d8eda8163064c05f4027866a1b9c00882d3004e03541f283d9066606d405880bd00ca019c80b9025097a37fc80d9015045626ba199c3e5007a01941ec806700b20ccc80b902506ae12f42298f61203601f4072822b052649f21bfc6ed00dd0cce1f283d901da0ccc75e806500ce01641ab842d1eda3d8c7b384bd08a6020c3ef8f64866703b401e85310f42109490040d5804e019403183350bba0f64660837f033e0d5c06a8ea100ca018c19a802700221b9c1bf833308a63b342a1853105a60f6402080e70326152476f86ff04be2b6237fc063066a01940338ed1002216142298cc10bba1b9c06b80c710363b3c2a088251da51526031806500ce3b4402c84bd1da60a4c59192e1017e0254767825f10350dfe1ec91dc804f019419a8063004e3b6c37380111c8a0f642a48e990a62019403185dd0052006426c8ecd077a472440984251d9e0dfc44a8ed286ff018c03280671da2076c2238293044a1bfc07a837e8dff49cc70a8214804f0f6400883350a923a6403280630bba1b9c16980d700ce00a400c8027007a0f7c1f29069206a1a2c81080ed09b20f044098565205a089c0ed93710dde1c840ff825f0dca4104130825720751b5e27c84870935151602087a08a83076c6f9442f8df20e3436b4335a43a00420cfc543033d09560d880f325ed067e2a286c481ab01fc03e808101ae03540318025004e067c7518eab066a09541a6817e833f01fc04180c700c6) (ReplayFast.packedGroup 6 0x192c0934023868e021c04480cf01a2263c01140ab81f202aa19ec33d153d15762be855d077932ee27c8cba9f5b49dc3774fab8b3e19627d4c34b16052d765ae84ff0a0a2d8a7d3c67b0b4d3e4e24887d8988f157c100857c83df07bc12e44bd897a311a7c8c4d90a953dee8718f9b04ca44a2107c60d041e16e2588c2db1ef52c2634d869d16212bce7c88b0909f62bca7c8c4f70a022bc27c5c087011247ca7c3c6b703553dd60458f74890b12145ba4f7f9efe448c7c9826521b13dfe7bf826104ce3e2a7bfcf7f04c643327bdc35106593d9e306810f1ece17927bcc0c501a20b3275ac0df019a0b32107d247041e098c30441e583ca3ad25a1c03116850fb61f681a90356021c62d8117247601540878f75872a00da43cc65d10f13dce08481409ed70abc12e4f67a47a476a7b2c5e30491316e01a80310fb2495406e8c2fa696043a560cac1185e147c62d4f639e5a451c11591029133198c44c4f618566088a1b8c35106e13cf68b486cb23053cee0be81a69e6f19ec42086589ddb00f40384e0d9dda3be470690c09e6b07dc3834f3389ce05a2420c2e31081202602888089e3f05240b14eed9e3e3bb2420c2e5006d004600888409e470ad41114ea38cd63a8a5fac05f246122ee45d8bf49e3f08c41128f089e1b3cbc8a4822b220904ce28a8b2d006e04cc2574ef1814a35da777d169228e0db4853432b86a20caa5facbe70a4a2fd2776d0f31c1a3c7a372c0610dc93ba62888a868233046408d86589af335e4879822f1e3d3b9e79f87671f4d3b864358b56988f19b46234d79845a08dc7844c018cba13146bc4bcd979a300276fcabb09962a5a76bcc5109962e82635c66b0f9d2e766358c1b098a31225b7cb9d099631324cac99516de132c5f64b6b96d613442628b7496d72f942658b6a9da719ac3378c509b3f07f46cf41ff84ce07fa768c4390a9d16c62d88c929d9f16ec2de89c2935f121c4d74ecd9ba61b4c1a3835f031d3b2633d85a29d8f2ff427d8bae993b16f44dd4c6b989632742928c6a9d8b327c6378525189d3b0e33b86cf09be172c3464bcb979613e427d8bb097972ffc2828bca9d8331bc27c8c20822711cc08940a38146015406a4bd189f62f426b3cd670ad109fe2b0827e9afb03dc23347b78f0e1be224fc7b7093d1bfe1708d7d0dfd374e47a8dd29d7b316427c8c0693cf272c27d89e6972b07f45ca8a169c2b38546384dbb9b7617dc2f98a7091eb389c47a4eb98c0e29da62fc31d0d211f4634c87d0974f13fc5d34a438d361a6462f42ef8f020bba520ca4114853ad602b82049d4748248dd86cc906719744194e9d81ce4b843e44e999176308a719cc7105ae31926a1c31d0d1d324618e8692974f13dc5fe4aa1806200d42494a4d806a38ca51dcc91174d284650885fd0bea2932508cbad0bee28ea506ca0d15422842664c01f006a0ef25d3cba70a0213dc5d24ba7974e13ec5fa4c6d8c561c7a5b6c6670ab633225aecb5d0a022db2631c69918d92d56631876d05da18cc3168b5494d729ac2fa85f7147d29ae5e885fd14d52dce60d85f7149d249e34d869917f516a615e836e8677021404580c501a6350a011c08700460cea266c927099a16a45b94e338062124c7194c0985d20ce25c6c61f0b55249e6048927171930265f38c0909962db25c6cb8d098630ea5b9cbf1098e2dca548c4c915213a2e28f851b15653a1e4d285c1152d39ee32e8830954317f4550433d8a0213dc54e433b86760cf404482e89cef021c044833c9127004444942e985ce0ba401b4e6f8abe07c272cc6632415391634d869918d5318e4028c629c7b0a9412b4e338cce1a7c173855f0cb138be64d85f715092dfe26484d316fd36fe6df85f50bee2912715cdd31c4f146c70ac51f1859384e2318b9885af156430382d70ce137fe63485f714c937ee2e386929bef04dc0d54cd786be335a6f9c1f705d9378e10f85a691eb23d46384dd398b232042928c389b8f198c6e34c6d8d2e1a6c6364cbb8d3632ea6e3c7190efe0dca1ceccb706be0e726dfcbdf0bfa29f26ddcc870bf629f26dcc3950841367e5ab8d93a38e1fec31b8e609acf18b46b340a7809a029a6c5c50109ee2f1a5bcc4c909a62de257dc51b15f5362628084f71785264e0fe81fb13252f566c484fb09ee2f526c4cc5b0a022f2a6c3c67b0ac619626bfc1fd03f6266a560c5250a3630ea54fca9f09f62b026bec279067134be32986491a5d35a68f9833b055e095a6acc65d16a92f3e5e784fb18a930c6335866f186134be10f85aa98bb197462e4d11a41207cc21749f383ee27ca686c2e106ca0ce226dc4db095d1506079854099df33bc2808503127923ce28488f299df2f3c2848972922733bc54f8509122533be2808503121533ae15e91d097f32fe427d8baa9803300427d8bb299b7199434f82e10cf2196266bc3190dfd333633187188fab0b841a047cf8be61f3c6cf477b8ef61f524c5c1fd03f6262a660c4f90a0a2f0a3e8c7d11b3d325e3b68c96979b13e42828bcc997f015c1e04cbb890e1c7a652c5251865325e31682ec992313e428284ff178131f62628c3c986f18f432085a097af12ec7aa4b9583f626725c8c3cf0b6a132c90488010ee21642452c5590c0e22925c5c57d076e329252bca5718052cf634b866b16791c7e330871e873b09e437f439b8736)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x231c464887d1b060da4445835104463c2a106c4131592034400d8089005a021c170833f041a21b42c2883910b621341118ef290732b242c2801b005a083420985b301a200b4111883b107207f4779486d803600b4044808705c20cfc1068cb701a20314460886d10ba07f41118851059a3844779441388262b2425d88a090bf034c068861e8f3706340e944138826217c06980d10b5a19ec1838e1e882715fc564808b010a00bc00d80871d963a8476c84f108a606ec1c6888908261e6c3ce92c30e4a0f5c1e98dd709620f647598edd117312ac1e0488981163b640438ecb09e2021475084291db622e406980c5005e006c21283bf1d8611f242fc85f11c121ce96183d290d31e4c82b485f8cee034c06880c5010a006c044802d010e16b46c187d5063a1a3c35986b70c3e0b54144820910be3c6478e86cb10e520fe00d802d041602240438351111621a446d883e90e7006c016820b0112021c464888910b221cc46dc1fb1dc60c9c77a458b8f42162c0bd485f810a0224141885f11b609044424bbd9d563bd41338f149593238404280d1018a006c044802d0b5a360c1058efd15922e2e16a82829593021475880891e3609947bc883904663c8255bc5ff171510be2de81fb085e2d5a534c6990bea142438c4a0f8d4a27ce2de8f8493c3117420e49c79b162f4462b49a3851603ec054499399e2264c746476f8eca1dba4c9c3df1ce518de3a9856b9cc218dc2b547798cca19a43bc8aa6932303c40778e2c92cf4b1c2d1495d8212050a10bc1db044e085a496cc1103f6276a458c0710fa3264437b4779905a2ad232dc9a3159207e4507411382262aea24cc05711620f02215c99313e629a2089d0e70256429c35d86b1085623bc4b38ab709a2133c0fd892d12ba044c61d442ba1ce199421584cf189d10ae09484bf21ce1264853866708561de461f90e70932429c32d81fb138e17e43e889e094ab39544ee47798d7a1aec0d58667196a1de44c98c328ef31aec35884390aa110ae35e86bb0356023425f86b114aa154421c8667187e12fc35d86b10aa21184332842b18762ef2215c5f908561de42b74c3b9ace17e45dd4a558cce19946198c3b1ace17ec2fc8a55196a2eda874c63705d9439e3348beea1cb199c33285d69807199c024820b03c6081c35e86b90e421b6c14447bba4d61eea555c6670cd2300c4eb81fb155543364578fdea12b17ec84a50c785260852861c1b50a8936be25f88270a7236ba855c4330785428e20490a317e310e45a04ad1a5c2025a4bcc6670cca2b44095897892cf19944b34ab78cce42ac55b4abd8be61f424b3cabd0cca19a45f8812b12cd42ae095895ea14f278c3328c4f0cce16f461f50a381fa03e42044be78d761ac423a855092bb19a44ae8ab502562f9a84fc67b062d426e0fd8ee0944b19a41a68a24a133046401b509583fa359a845c253067d221e00f88869f0b07ec6b34f018c0215f270dcf851c363c027c2cf850456089c86d4f85a18e08c487c4009a216444487a80091f093d9e35786ab050a3d9a840c05b01de0a44297475986da0a543ac502da05608c48164d9f8cd617ec6cf50438a220602055c6bf0d860a22022c04501553dbe84090431edd422613380e923ed42060c98f6ea0ff020403f907e8e1f11543875075896a2032838c0e500e5415e0d980f51a653f26158825c9f7f1984283871890ef21dc8848581222521de2c285832339219e43388769eef3d6c7df818d1f913dbe7bb818b1edd410e0c890708b5f16bc8218a06a09327f44d381fd1335411e0fb81f915a116be82389fb0b5e2802823c5b70b7a3212821cc8b0b66324a2dfc5bf191540ae01f902aa07f08dc03a5037807e01c281ac03b012940ce1a581a8a05f07a42cc8222a05b4cd4160500d83664032815c23100dd40a63a5858ca04b12d426a501f871a11341e95017807601c280ac0c901ba11ea805c4d9063205a27ffd2270aa122b607a88ac9ff3156c2e3857c9feb03fc3274fef968e0f4c3f5c00f002a1faa7f4c2ab0eba475a4c2c3db1309364e2fb86129acf364c3148d669b27364c34049058256141c4824fe580ae08327f1c21f04093f1e359857c90630c640c3479f8cba1424418474f80ae3dd226fc6cf09be1a3220bc4c51f8e328a20ac58f0b0645ca125ca05049317d44e740098bc60a5c22884290012098c0038005082a09243a7879e801310a413185e3052e03dc228800901321be43a38787049605bc20b416d80b605b27f0c03d0216062c07681771f5a01c27efc44d071a0f427eec10b035e05da7edc539036a1ffa58dcb1b0a653f5e07780728db303b4299803d0db13f562238f709913145464444db8a2a04dc26d432d85b60cb2250c50709413f4e25d90fc9f9b195432383129f973c242c78f269f8f1fec99d8e369f8b0ac40f68dee81630104058480b852e202a7e1c6d31b350c7e074831e8f93039c3e44c478c02311a584c69716112bbe3318aee98b71a7c62d4fbd8cf21b3c18e8d8084eb0fdc13a4f7385464d6a7b8c05d25352c1e0d98b06960301747b8480d83623dca3dec80d07be47b43de801300062c027ddc2cb059203827dcc4fb0dc53ed639082829f6304ac99c4faf8a0a47fa393c0550779065e0cb87272671150e26c854285df0bbc1b84a9f851a0a2c164825c931f052418946498c92) (ReplayFast.packedGroup 6 0x3fc15384ed89da3d42765cd211c223d2275fc067060a19641cc8121165a124a75bc38d07a522ae1b681d6801b002c00688aa8437086c9278dce8e270db43ca872b2682075417e8b0d0e263d0c1908f451ee22b240838e609d6706c47a181b31d630c1c7a94901920201ca756c1b51e8d0f361e6878e9d57018c07f80e09d530c1c3858f429d4f3d34750c26f059d39d61908e61831205fa72ec1b3052a1e5272ac08105364a1210cc9010431380e14982991e9e380c7a64e1f88a63d5270dc213120201d2708c2271c0b3d4417e8f4a99a30e646684bbd80ce33fc67d902b00de3d2401c81e11779375e17e8f429b2706f43744d8b8f4a1f1a6bec28f05220a4c14b8f4d1e9640bc7af4d718526111c03080f708ba3d5c0418f47036a4a149618d711af30f6c3b04d719fbe12ec2588f431acf05547ad4d4387a616147ae4029805211aa0f5c1e903c20a0c7ac844700c2097c7a380f51a860d2414586bf035607ac4cfc3771ea107ae0f48f4d010207ac0ec80311ea60ce467c829b02fe2c8c4cf8f449a8707a40f08ff505053506078807299fb03dc2354cf983663d1a3f4c80b1e9603dc3c687a50fd24b0c39e845500c20f7c23580290afe34ac68a8f4d0566345c7a981bd18eb3d0c290c2fd1ea100a61ef84550f5e0f54290802898af0bdc7a84c3b90920cdc3858f4498670204906437f84321f9c939800106fd2d260798f4693e308b4112822b1eba3d2474f880b0d923d62405c58f08aa03dc3a28e9f1ea2057c7ad8f4713720f6c3edc7a9258612c41ea47619eb61d5e0af8f508e8b03dc150822b0e1f0f7c387473b835e3d1a2e1cb4b140d148e000800d13e110469248f42858b3d4c1838f428053003c14b80f7088e0184699873f00510b0e6958f4c80531f1c7a34015888e01841ee8757002a202c1168f511e960bdc7a38f5303660b0c661800f0a7600a2161c757002a202c7a88f47045a3d2c17b8f53036603dc14b82c504be111c03092c3250a02043b04015802a08b47a88f4b05ee3d1c1b68f52802b1d5c2c083dd052e03dc223806119f233f4161801507a61e44961873b0e7a1ea42e187db0c2e364c6be846b0a02488c3a28b490a464a1200ac29701ee16041ee844700c2003c00a83d50f224b0c39e87a9250a185c291846a802b003c14b80f707ba111c03080150f524a14290846a802b0054003829701ee1d5c161825f0b020f7497f93070f3201cc10a85c31d3e3d2c2b2804b08223d24130876184f23d323abc58107ba0a5c07b84470eb61d5c3b092c30f1a1cfc1ea86170a3e11aa600cf5117a3054c0ab8e9f07c63d6a5dec399006d1dce0a98f50865b1dcc196459784f620222c9c5970b2529262fd85f914912eae7b78d70959303b40e84889868a2222470cddd1aae37444708d308ef333a4460853f14aa1de2555c66709d127e60d884b5028926e6223853f07b611aa209c0810825267e96b86e0925b3a6c739858f1c01238625a811291b748843d748d780ae0f0a468c0e51a81232602886670cd22322467c055027523261ca90aa864b199c334801f064922c607883e91161230633286691192230426084c915612306464866511822aaa464c6670cca232455584c518ea07ec4fc48c98cce199433484c1099224b2463c4b30225231646285830b0a39d2462ce050b0237c2460c4c5159922866958d2105150dee281837a911b4bdc580888b80260f42114c22921c644141138f2e8453222c11782291df1222e86082351e11222619f81c5067121f66bc8f0c90ef08a41178f02819f386c43e80cf10ee386c43e80cf1ded21fe4cf898b137121f670d8233046a08a47834877845a3bca436c6791a85217e07f885d809601e242dc0351fc9216600f8855806a0f02414c5070a122eaa004c009118a16b4414885490af187c2404855801221542db88ce909b19bc600483b8d3a1a64441439187223dda41cc02f0056124a2d9c08501121acc35b828a88270a6c7b842ef8c06473a166c64b0caa1682106c2db05dd002600480d1018a238410685b3059a0b546b742cd90aa083406280d1059a08d411b805b0116021403d801b011200b404382050826434486b907921aa3df4865822305fa0bdc226838d07ca03942bf902721a60f4c0db829b0dd116ce33c85ad0d6e350a209c0d1018a006c01682cd040a033a106c5ad1b05033e1178237046a42fa004c8391076033c4708fbd0b5a083406980d10c3a00b411180850056006c0448009109a02ac28b8513040a04ec20985b310b921362ff8856801300b4068822301a6031423e88cf00122134789485787560cea428c2e11f1500260448851011621dc04280870b061604004907c90a321442c1858121dd214689a858521e121362c28f38907f022404382e1067d20ee06880c50b5a0b546c188e09073033c2d6882990be12022d9c0850112021c2d988390b0a3c6c77e88291d7d20e60428089010e3c147798eb71053099472e88288b673ac42c28ea8882702140448bbd08263a9c1308eac8827098c1328ef6819f033c2d688e1041b19e4062801b00f2139464840cf8826034406785ad041a16cc46888d710fe360c1b4888d06a2034400d802d044621441058f0b04523bea2d9c20d08262b242d68585107216cc42b80d1019e00b46c183690446216441e883f1e1520e606880cf005a)) (q (ReplayFast.packedGroup 6 0x2dc2908f4b00be14b470f852e8a5b0094015806d01c60714070845b1eb105de08e8f4503720d3c08f8107004a00ac018806d1ebe1b8407181c501c23d6422c8f551eae1b2c27881770f3a1ee40e6c6df1e9905de0e28f5908b23d5c27880b50e4a1cdc0bb852d039a3d1a370cf5f0a423d2c370858f1ea91b8608e8f4503720d3c2908f4b00be047c05b80310dbe3d340ef8d430dc23d4412f81531d3e3984619822716863d226a1c07f016e4b5c7308b228dbf09746f2825681773d6408181011e9e3a7c1f2903e816f02dc05d8efd1ebd162e36f81408177041c05d845b08ba3d647aa8f570876162c7a184bb025a1b7e8f78fde8b1702dc67f8cfb023a048418583071ea63f1476c443b87be35e474f43318fba3d0a05dc0b7051e00c405d825d1e9a0a6c77940bb80560a3c01280b7006600740188cff19f60ba405d82230b3a3eaa05dc03306420a3c0838121024a3d0c9a58f451eae188c2bf858b1ea902de1478025005601b47a582a11ebe02dc66280e0816f3d2c14c8f4d051e00c412e82a11ebe11747ab8f55071a00947018f5905323d341498f4f053e3d4c06080bb016e041c019801d00560c84174833706623d140bd8723258610ec7a481db0dbe00fc74f8ac71af2350a701c2a11ebe01b422d8e02858b06fc0e082c49df306d49334d878b9e16bc7ae4d2f85c634bc6c3421b854212ec2c7821a9cc311547aa4cdf9a2a3be229ac1b1020e000c66f8e610a693b6614d8f4c97eb06f497f805d038a39547a686ed24d6002c0098795053e0a547a58f4f1db23a7c5fa8d2a858706f402e81c519f23bec37692ff24d64a0c97d80131eaa111c3d78e550afe0b0a77dc1c51d9701c41ef8f5499f306f40038003007e4bec7a4871d1a421e4c5fac57f0f5e3d52580c44b05464a12516c05f1e9a0204376879511b733e47a94741a44e3d643b081c51e963d540ed80190e821cfc4dc8f4691370aac98f46c9844a08b47a486c91eb91f3607680708e373ab41ef81c508aa018414e80810a5e1e5469991ed0dda1e4c38d87cd0b1e3d2c6908f49007e01cc7658f430976222e445812c8f9b020414e845500c2071469987930f2a1bb41ef88da8e3701840e28d330f261e5437683df0afe236a372c29d1ec918460408261245d162658083d080db01b47aa435b8e7e1f1a0e3c73f08c9071607a8f4680db07147ac806d1e96111c1ad8f43038e3d4c7a3829f01ea184474f83df0b121b942588f5b0f9a161438d47cd8ce608bc38dc3fb1eb91c36038800707a51b960368f4b06b63d0c0e38f53053e07147ac8f4701ea184474f83df088e1b9438d858f0e1a3d7a38dc673044e08bc7a48f5111363d72386c0dd01b64a222c4c06d1e960d6c7a181c71ea60a7c0d681c31e8a01fc0e28f591e8e03d402f86111d3e0f7c22392852586037406d85888c230d6c7a1861102aa1b960e28f591e8e14ec7ad854f07b612c45bb4611838a3d64223835b1e86070c7a2807f035a01b47a5805f1e8e03d40e38f53053e4a1496180dd01b60f641fe8f5b096216261ea87cd070f15fc3108f5e86b712ec0e28f591e8e111c07a87bd1d3e1d847a381c50b11091e3b98e9e838b3bec7aa835b1ea607147a2807f1e8e03b40e38f4319be01b47a581ad01b6114c25d812d17ea091c8f68f4f05321bcc7a693711e063d221adc6e51eba01b47a581ad01ba032406d829f06b63d0c0e18f451e8e01fc07686111e9e1c6c1c3872b0e190e1e0368f4b00be06b41c3471b86d626aa308cf4701da1b947ae81ad01ba03241b686110e1b075c298853908fe10047ad461186b63d0c7a380ed03863d1403f806d1e960a7c02f81ad0e560e1e70f879486b706b41ad8bd702890d6e0368f4b053e06b406e80db0e3647b40ea9243070e089c1158f491e9e28b44d5826f06d63d1c7a6835b01da02040ef861b0c2215fc8eb8f5e870f01b47a581ad01b63a941c3870d01de3d247a68f4f1e0709bc51646e58dca22060768f468dcb387c0368f4b045e06b47aa858507ca3fbc14f8f530dca294c03a47578dda01d2372c1ad038e07147a18cdf11010afe077902a80db148415f87571e8e01b40b282f706323d4c76c8f4f06da26ea036c6e51e861dcc03646e58dca01b2708c71d0f260f52372cf471ea2057c7ad92271eaa162676d8f5880db036c74f806d1a2a3d2470882bf9e863d4417b86e480db0afc7ae8e9f00b606b42bf85991ebe3d5422a806d1e86071c0e18f531e8a3d1c15186cb00fe03b42c4406d857e3d742cc8f5f1eaa11540368e9e8dcb1b947a3406d9eaa12ec7af857f035a051438e879319e60f5c036800f00263dc477ec2a31de50afe7a882fd05ee3d0c15f8f469df7489c74f4cf389760f52372c2bf1eba3a7c0768f53269e3d7c7aa81ad0546115425d8b01112a02040078f4d07ae15fc69542bf857e4d1c7af42bf9d3e3d4c0d68cf30d961b9415f8f4e9df340ac7a446e59d3e3d4c77c82351e921b947aa4ef99ea603b40d692a103aa3dca15fc0ed06da08dc15f835a8dcb03b40d680c901b60f9425d84530dca0a5414d8f4f1e9a3bde13782d099e73a7c059829d05460a5c7a68f531e9e071c0e28f431e8a33cc7a4803f046a1fd2679c36719e53bd60048ee31de7315c7a94ee3852a0a8c7a78f5f0206116c9634edd837a395276dc0f513f226e439f871c9db3) (q (ReplayFast.packedGroup 6 0xf4c0da853b0f1e1cc40eb41eb9eaa0c847af824d1eba00247a3806300da0ad46958f231a2a3acc7a6801f1e921144070807908b60f640f58f4706423d7c22d8f590a76071422180811eaa018423592670f560a443988f4f03ae0dac75a445181023d54030824d1eba038c07f81011e9e3d6414882610466111c917443b80922cba208d3070eb61f12190c24d1eba0c842c08f5486430c841acd2271eb10c9e1528ef686431d847aa824d1eba0f740e284551e8e1f6c4dc430b8526111c1ee858519fa1ea4961930712d509367aa8ac71e9e35f43b98f4306163d647a381c50ec2003e22381b107b612d4126800f111909361ed824c8617012c45e42c388ba0aac755429b9e8e14fc6b3424d836212d42c442159e8e111c6bc853b19f900167aa8f4b000a3d2410a8f5f0e8a1d0474f4005852601840e28443019a202c7af845d1eae020c1c6843b1d5a3fbc9a08795250a161492186ed25863d741e884b11eb600145308e9e842b0a4c22e8f570876020c0e284431ae23a7c01f8ead02d9075603081c5088607840f48f491e9a0a447568610804b01b412692c680333d4400c8f4f0536020407682fd042a3d0c7ac802517ae2252012c10300da110c01292c680330a6c11e80811d6603b4033805b001a01b415c81d504623d447a4871303c2015c7ba801883ab3acc7a78b49001a01b462b8f5306da0b0c0ea8f5105fa0bfc17a8f43177a14d43f842c39ea63d340438f450faa0c9c41e41d59d662d24006832105c22c343ba81d525fe4a845de830b1e850936081821b9eb208667a8821585fa0bdc7a182c31ea500ae7a181bd0821004600881011d3e086c7a78f5d08b63d440158f4b04560a4c5a483590afe08647ad84010d16175c2bc8f4903b6085493986ed205508667ae857f0022040474f821b1e9e116c0158f4b04560a4c5a4824d043201d21accf5d1ea20fdc18e85d48057032c9a6401188b63d74036835904363d3c1498f5d08a23d447a38b4900223d6c200868b0baa15fc7aa8e1f036a00ac25d81571e8500467ae821b1e9e11445478e9f1e8e2d2412680750de61cc41fb8b4908b601b423f8843002214c407082b71ea606cc455445188b601b417c8f4b04561b2474f43599e960be615a85991b6909361f18f5484373d7422d8cff19f6040c15583f708f6084c7a8810313560df430182d0842711ec287847e823f084c08f8f4c84274a0c1838c3b1e85047e22885e30f1a047c2bf8612823f178c15992830e8e0034036822303b2093419087d91d523d1205dc3e5198502de0da8d0a80ff040c44d4025811600667ab844d1ea900360198f55001a110c3ce400d801a3d2c03f82b300323d0c0df8f55097600947a280b7020e02ec97b80811e9a0cdc42440bb806202ea03fc00d1e9600c403f8b491e9e0a9c05dc45f0afe088a03fcf531eaa041c00c8f43037e12ec05b92f700fe3d7c36588a6801b02ec7a78f5504263d7c2c7811f00323d0c0df84bb016e041c22f800d25ed047e7aa80191e86041c1528f4d023e04b2109c0bb1e9e00647a181bf1eaa12ec05b8107055614b497b807f806601fa05dc0191e8606fc7aa84bb016e041c5a48f4704263d7c97b803101023d3405d8fc884272d2400c8f43037e3d5425d80b70b1e27c401540bb804a3d147aa80191e86041c19083371ea604b41ac8b0c80ff020c7ab845d269500ae5a387eb07ad009605d821b1ebe00647a181b700fe3d5405b8107004a00ac03682ab0a5a084c07081031faa3d62109c21b1ebe00647a181b700fe3d5402e80b70886117422d8d331eae3d643c9838d097610ec1e840bb9e9e0be45a480bb1e96084c7aa80191e860094015806d0886111c0708f5902023a7c3da8f4685f32d247aa803301be1e74109421b84363d3c5a482f88437148c7aa80bb1e9600647a182a51e9a077c10d42f985f23d52291cf5508aa02ec7a5858f00323d0c0db807f016e041c7b8845f9eaa00647a18107004a00ac03680e3038a03847ac84590fba3d5a05dc0310176117c5a480591e9d117e70f8212817702ec7ae845f16923d3c563859288bf02ec7ae85991eaa3d7c17cc4550427006417c40bb82d63d5400c8f43004a00ac03685ad04260ad4296845f0886111c07087f30175117e00c816b0b5a084c15a852d05f33d0c0db807f1eaa017405b810711a5084e32482cd0b42194c093400580e6001410942af83623d1a123c22f0a461f9a08fd24f0c3500667aa811f00323d7c1558f4f056a3d2c12382b71ea62d2405b8f5102a63a7c5e8807508be3d1a123c22b048d0066157811f00323d3c1538f4b00be04747a282f900fe02dc7308b230ee6164e4408e9e855f04747a2811f00323d3c1548f53054a3d3419382a71e96077c06f80b700664b5c12685e30e6d0066702801913e23d5200cce6100be2d2417c811f023a3d1403f80b726821d7c92180191ea61f147a34019855e3d340ef80191ea90be608e873b1e8907364f48f50823f047c0bdcf5305f23d420bbc22f00e9047e08e8f45023e041c018834f02ee1b7c39281cd08ba05ea0e6c1770a5a04747a2834f0a423d2c090811f005600c467f8cfb0c4615fc2c98f551eba1b840e681b9016e00cc619879d889a1cde9a58f568dc301b4116822f1e9e3aac74f46238c4605da0bdcf5702f60c9c0e646df82ee04747a281b900fe) (ReplayFast.packedGroup 6 0xcd47a640119c0a00547aa800503d600940088104804b00547a7829303d63a7c1158f551c3e00140718c010ce500560bd80051eaa387c06680cb0a423d2c00a858f070d005600280e303d63a7c14f91f91e923d1c0d981031eb20f7c02d82471eba0cd41858f4c800b3d5470f8ead002a3d2c0028f590022009414981eb1d3e08ac5a4837e8023163c2c280111ebd001601280151e960a4c0f58e9f04562d240368745000a0f7c2238f5f00523d3404482b101c201947a181bf103e016c9974029802a3d2c0ef81eb1d3e0f7c01280151e960a4c1158b491c35006601b83a1041500560f58e9f002a0ab47a682b31ea600647a3401580ce00945a481eb1d3e016c03680151eb24a5c7ab80831eaa00a42268237046200447a48f511ebe345417b82fd052e15fc7a98f43037a4a1496187a0805300547ac802503d63a7c01483e500223d7c7568297089a020c5a481eb1d3e016c94292c300561e8463a402b852e2d240f58e9f00b62d14376857f19bd00a62268083002a3d640338025169207ac74f802900223d7c14b802b15d205b42bf803f1a2a3d22015c1eb1d3e07047a9811f0ead00a601281eb1d3e01b400480e108b63d7c2c082971d5a1f8200ac067004a07ac74f806d00523d74004823707d603847aa80151ebe11747ab82c518ea12ec2c58fdf00061e4c37b8214805300940f58e9f1eaa111c015857f0b323d7c14b8029007208c47a48f510fd20bdc30b86cb1ea500e65a481eb1d3e085401c8007007e1ebc7a487910af207843af84b9041100a622381eb1d3e0f7c5a486ed0dee49ac39f802880573d5401281eb1d3e01b468a8f490462088c0ea8db4804b3d3c0128f5d059a00ac0b883f708f6084c21b824c82e30c9c0128f5d00560b340b88f5707ee07d20b8c1eb1d3e22040418025005600447af82a11eaa11540f58e9f00b6073416a82cf054a097c46d8f4d2682178c0ef880680570b347aa802b00da3d640e28f5702e23d3404487b1258e3d2c19080651e8607ac74f82af02e60a7c15b41719eaa00ac0f58e9f1eb207147ab92cf0f22490c0b8861b1e9505c614d823d1eaa00ac0f58e9f1eb207147ab92cf0f164e6c16680251eba01b417c92c7196e3d7c043829d0bc61ee47a2817302e2220a14dc1c51eae3d547ac829b064f193c7a5429b805607ac74f92cf0f164b5c0ef829902e6060c7af88db0dca0aa497441c59eaa3d6422381eb1d3e0714166805b00da022c9638f4b05360c847a682d503060aa47af8f5311b6395498387a2864301b470787b085370b34036808b258e3d2c7aa802b05363d7c190936d1e990c8622381eb1d3e071402d8f5106ee3d4c46d830b9caa4c1c30d429b888e07ac74f83df038a00ac02d82a10536089c7a48f5106ee3d1c7a981b3064e3d345168e5525861c32166c0df09d90ade4cf8f52853707ac74f81c50e1d08660f582191d3d093667f8cfb06fa3d4210ac3df1a8100ae0158f4b0afe3d542c780bf1ebd00ae2bf80251eba0a9c6908d2b00563d644d582d106920a2c30085d11b0e1004908402b8afe34ac7a680bf1ebe3d540f5871b1d3d00960f58e9f001200ac2bf824d05363d2c0128d21042a3d2401f8f550b020f947af807308ba1bb47ab926b1fbe3d4425d8dd6853700ac2c28f5482ef085c01f890080573d440bb802b01ae329a015c1eb1d3e019c7a5822f00ca22047a9829f005505de00481eb1d3e003467f8cfb02ee08bc11a8f4b1e923d440f082ff061505de0bb85ad0536169414d8177001216b403692c708863d5416682b71eb2116477a8f5703d63a7c04183e5058a220457442b78012003467f8cfb038a0adc7a481e10cf6334214dc00903d63a7c14d8f4b004a34847a482151eaa0ade0f58e9f07ca00fc22180730dda49ac6798c74853705dc7af81eb1d3e0a842c98f5508aa0f94339421583d6164a0bbc00903d63a7c036807f05563d6407081c507d611747aa8f57259e1e4c37b8215049a2cc401f8f491a4205dc7a5424d83d63a7c11782351e9634847a4421580da002403f8f5903d63a7c22e8f571eaa4b3c3c986f707d607140bb8f4b0b3e01c40f58e9f001a33fc67d8003007e3d240f08cd1060a0cc20bbc1eb02ee3a7a0f5c1eb0afe0a6c10a84511e9d08561ac829b03d615fc7aa83211ebe09347ae800900c601b422383dd056e0ad4070845d042a3d5c3d482c3871a21ca14dc1eb06423d7c1268f5d0012018c0068cff19f603fc7a782c31e96167c14d82331e923d440f0830b85ea334214dc2c31e9609347ae80ff1e9e04047ac8f5507ba111c7a3830b1e860a6c67e87ad0ebe1f14758430b849a3d7407f8f4f02023d647aa83dd088e07ac2bf830b19fa1ea49618bd707a90c2e0808f590a763d1a161cf55049a3d740808f5907ba111c07f8f4f01c6033406581eb0afe00247a386e10526104418541eb9eaa09347ae80091e8e07ac7a585850586032c06680e301fe04043708f4f1eb20c2c149844707ba104614d8e911fdd0b0e7aa824d1eba07ac7a5858506423d7c0048f4700c601b415b82c31e9d0ade7a583211ebe09347ae800900c601b411682b701c2116c0028f58856f09347ae822d1eaa16141908f5f1e8e0ac415b8f4d1ea610448fd44519eaa0c847af824d1eba00247a3806300da0b0e03f82ab05860b547ac8f5706d6071422383dd071a)))) (q (q (ReplayFast.packedGroup 6 0x3d40d8805d0a7e003c8999189235202041b6844b24ba477a3a7d22707b246841fe91b1096a01ec80190750e3a1e4c7ef91ab009203060f0820b075636e203dd22700f605648be407b80f6045c0838823107a06c41fe83d903c2012497d92990e5e03048d2908d0a7e22b429081891f4203e405483798756082a060c10703624bec38e879301ea045c172804903c2111c060857f07aa12d474b811a818334ac83f837880f7018c0f0874f107a208c1fe922707b2012400c808701a234542bf807b234246ac226887280f7030403d808702b220f441183fd01ea210c8b940c181a234542bf8085010e20f441183fd244e0f6406088732342203c12f867490e721ac3c791ed13f21c2c849486b87aa3adc25a91ac901f02cc7d0919b211a10a40c6880f0135210e0d88447001e3dc40869092906f20dc8ab411b82362db4105483d829a05648274837a2be003c8b1482382b242a2410c48109d1207e024820a901712d42c548079fe6401c8018ffb1fce0a5400744e9809213a23fac9ab01be1eb23f9c04f04151fc628088f28fdf3ec460747eb969631fc62784c118411fa63088fad0f7506de3f481b7036206f483947e98fd206bc0dc901c8fd3403480447e78cc6141c09588228fc31d144a1850317a51f762e4848081bb032406e847e8fb7329463b47cb80c6011c84c47c5972a26a40fc81fb142d10568c2841522091ef65b485070a0a25123ddc03d01da01ba3dcc2cf22891ed602b84e88f67020414892848f5b040c23f435986b2327a3d1c673273a3f7a3d0c45d083d1e7632f8abc8f37197447d47918c5a38623c6c5c91e211dd660d85f5175d1dce2fa8aa28ec32c842fa8af68eb72bdc2fc8b188eb3311c6c74757a3fa233a3a3c0e5122d1d16280850912e91d061728d8e841b2b744c3865116b2327c5938c210256083239ecafd0caf24840958a888ca331fc41b898686e3062c1b8464b8caa192c328865703da21247e485a28e7710a44684737958231ca09cc131027200da290c1af0a41075617281d48e3706bc7f0471388a633ca007c0f5001d1c3e07a89b88dc316f484d46df8d3e3d9a365c08121011b26077903e87db1a7c1f6468b84563422339c44d1cc90e1e36983868c931b4c65841cd863a0732107d271041d188e04293508c37039480b4617807641c2309c4e117cd18460c58fdc804700bc01144bd8cfa12f22ddc1c3246d16c607e8bf084eb078c13a459386922a7a2c4c66316a915a63378b9087db1abc1f645678a223e4229ac0ef1041008e00d8022897b19ac25e452d96ea2e1c28f8b808a47014c907452181ce1e6a1bcc223051e3dc2131c26320690dd61ba83790d890ac61588c2686f7073c1bd44ed89ba317a25cc1e31f91128610f81f088c31364644445f8a221542228c65d112d10ee3018b1e8823199c71d43f38e7a184a1c3c50d1f210e06282841686ff04ac25043599926181c64c433580fa016c0728e8e8663116c23f4327844a4222190c08126210c2e02a88b885f3147c51842cd8a1a2a1a162c6610f650ade32e9358855f198c38b86a70e921db48748568855b21ac651429f8072168a14dc5150356068c1a38f9285330ff41dd426f888e1ef2126c1b103a5091e018803519922adc1e0421b8da636a210cc26f0875084e229853909620f443dd84d48413113c67141f58dc618bc2b341eb822e0602054c04d015107a65608c82800b00140f485bb0b6a32120f4c5b11915077e0ef911d21d6089c7a041df90ee3c4c11a90c883ab29bc65b835f023a34ac18b41cd89ca19e434941c582960b84474417b8c5e471a0b8c34d034d05b613c909e802300447ca8f8104c23e3208fc6b30d820e02082ce1518b1031e63c851b1929019e1a183828053019c01440bd825e32d2036c6031de100e632a8647061d00ae2198db8804b064c3ac401586960e12008c011224a099486d401184ce098c867400d8d6a3e1a005c0f5132d00161f987cb173d000e005800d1e963bcc00281031eb200347a5801500223d0c0f58e9f0006030405e80e319f201bc3768bf50fdd00367a880111e8607ac74f800501c600947a4803f00060a7c7a982991e9a0054006806d0fea3d1419b87d8804b000c14f8f5305263d3c1bb82991d4d005600181eb1d3e00547a58293053e0a641138f4f1ea63d347a48f5106ee3a8200ac003000a03140f58e9f00da315c7a982951dc6086c7a7400b9e9e000c14a8f5305260052001ce1f0016000c00acc571e95000e00180111e86001407181eb1d3e3d1c0d89248800700447a1800501c6033406580c503d63a7c02d822b0dc2089c7a78f5d1e92040c7ac8f47036200543ca86ed004a000c7b84025800a038c0f58ecb1d3d002e0088f431ea606f400280e3018e07ac74f800d004a3d2c01580810106002c7a68f5703d21d3c7a481051eb2040c01c4105801a02047a681e901063d5c00280c70e9e3d2400580111e8606f407181eb1d3e086401ccf4f25f6294c815402b80223d0c0de800501c607ac74f805b0f2a4a143959299005600447a181bd000a038c0f58e9f00b600340368f5902063d1c7a7870b06da2c1c7a28e75159100ae0f5800508c20864082402983c23342012c0111e863d4c0de800501c607ac74f805b1d4a47e4117822b1e923d747a781031eb200543ca8f710dda000c76540158102) (ReplayFast.packedGroup 6 0x14245d741458092078403183ff034613a42ce8aab028a0ace15986ad07da1d2a0a2c063009207841ff800f0012068c27483a1075627844208d8f0afe050c1fe922707b20d540b2811b251611242078379072210a423387a925864a6475b81451ad50e466d68d6d1cfe3b6c73543799a0234146928edb1a350d560f083ff09d20d5402481a3040a08842bd815905ee37bc2778288827b04f497d4355a44e01240f0806307fa0ffc00780090cf6068c27483a1040a0d240e686b70d860d342ce8aab0d5e1f2c2a883ad07560acc1a28b0905020b0a17fc4c5099e2772161c94d0fd608341c88ed31ab208664c185f5128501ee0a1922700f63eca0a2c70b0e9a05120d1c1e10902082a040c081010644e20c8c447089611148ce418b831642f485b90ad214242c4811844b01063adc07b80611b25062e0c5844b0322418c82a905b01063adc03088688323112c07a805d036206448aa91992262345c2f183f2832306c402e80f5032245448c6912d05861eca0c8c05d0322203c89c419180ba03d40408ef8831703d48cb906d227e469c8d781b300ba020422386e91d6d050e1ff800f001207840248063041605246c7407b83c20ffc0948019028601ec913804906f240448209053036e408417f810b03160db4079804504ee074481d872d24ee05d203dd227060e01ea0a1c3ff001e002491383d903c2012403180ff1a420d54209857f0416120412f83a10756363c4f0814920c241647b4844d1d6e1e2c97087c92041030605a804903c200641bc83fd244e0f64084820b09020e844f081b7217242bc40590b4816b01240f0801906f201dc2bf83fd244e0f640db80950a66068c69c80c10322086405a81d10cea050c40688ef1f3a453c38a82bd1d39086608483d903c20d54105825f0742120458e89e11f3e202c7d140c1a44e006469c804905fe404482c8f6920a60864085806101ce030481d8819089a4182299c049244e0ff400c8077012a07841bc804506ae0a040d386b50a22145434687ea816b02d40799153096a384483a41438212012491383fd003201dc04a81b70afe0f641b6867522a6050c3a7858b22b102560db919120ce42440c580951f4a104c8ae836d01e607440c8c72f253214ca04ac18b03c2039c0208191102202541b6825f06aa457233ac675096a0db48a942ff83c240448208f69204206bc0c8836d20a601ee17b904a80330f64913800f00f600647d98ff707fa400425a82ff1a92012455581e100c6082c2ba82b285ff07847b08f231fe240140de858102471154708814480f70784031800f001201241058d8f024604942ba807b00320ff49138aab05fd19d682984b5230d0bfe6d8816505fe196203dc6750032003c00483fd0092018c03d834f0e232aac0f0820b02ca15d41d587411b1e0bfc09286590b3f36e4087407b8032489c03d851d04be414c8a78b1d04f63e7203dc01907fa489c1ec807b0e9e147482991872322462c08481b1101501ee913807b2326147617b884a80f7489c15c800f00120ff40f08063052e13a42408d8f1a563d84083807a828741048ae915322c241d425a814289d72d3464e8b5880f7414c8a79187232644ac8c881b101e6115404084b525ed0066007800903c201240318018801f489c007807b09d641a200cc11d003113ae913815322f9104e13d83548323062c02084eb0a3901ee02481e1041620840f08f230b3a15fc2cf8711100e0f6403d800f0826111c0248aab00c60eac4118089152a0acc75f8fb720ca41148098eb701ee1e2c97081911eda09dc02241918082064467348239042208c0698b1690470e8441081e11e4616743888807001e104c0248aab00c6363c41183070242043c79b48239e4616742bf844700c20f646ba9065208a40f415980831d6e03dc1489013258606ec9424821900e003c1fe804903c2018c4108d2b0446034410581cd075a363c0a4906b20ca41bc81e85e31739203e04188691d6d201e3a78806883b0e5420e4807872a078402488210446037c105841d875610723a7c7a1075613a2388c07b1a422084277c04903c2082c1d082a708f20c64425814923d6187a209d05d02a645ca0a1c4551c21003e03d83fd244e0f6402481e1001e400c8d891a1096a2574105871d07420eac3c98fdf23561e8424087110445003e1fe83d903c20124031800f00b234ac1118f611e46034406f820b07420eac6c7841d020e050c8d491572266462422580f7037a104a0a1c4ef02864bec25a81bd232913be223805d0e3a4a643c9874f096a3f7c89d915b09de463a3a7c05d22c644f48ca84ef81ee3b72007c00f07fa0f642bf84ef088e1d3c38e879307aa12d485d474f9042167403d83fd00922aac0f080630e16082c3a7895d096a3a5c15990928e9f353c1598fc089df003c85942b38742021c6c781251e6d003e03d83fd07b206c43a7800f1a5615fc15985330e3a4a643c9872f09de4694456818903263e8413b931489df15fc38942b3a00e3fec22389f9027b12d4708400f87fa04f403d800f056613bc0b242b387b2489c1fe874f001e34542bf80f5036204f403d804902ca0bdc40381090a661c743c980c1056644cc8c4919b088a104a159c44710d5003e91383fd0e9e03d40d8807b00920a3c15a82b3054e20dc40380c1001e04248d691a5227a46542268412801f)) (q (ReplayFast.packedGroup 6 0x242d6857d0d560ee41d38de31031027e04f88070af60fca04fc80707e617fc2f8809f0cfa199c2d6885701be0334168885d1a3e0be401a83a7072e2cec12b84cd09ce2c241f38f7f145e2d7424242f9900e0fcc2ff85ad10ae033468f885d01be0b44355809f0ab619ec33e80090b4e087c13c8893099a139c7bf83e714660be451c48938ab60ee440c4857900e16b4240c55b0cf6169c1108856834719ec0d18e0887e7201c2d68f1106d3156c02b867b1126081204fc8070cfa16b444b83f3244e12042d6855b1e02080c62388970cce002406e84770f5a11fc21c843507660e9401b80cb0cf6027c36a843b06d230bc08c84e71e3d027e0a480cb013e0c6412c811902c10fce2d68807112e0fcc240c3ab08fa3314240489788b612021f9c5ad08ee17fc788855b00ae08141f98cc50661225609c85429127068c2d344858e3e32ec242488d9ab218ac336871f183121de00484e890e7223443984c910ed223626784c5186a16dc4ee48818abe088c01c4877980a16dc4eb487397d616dc4e9486f8186391a1b1c31906c6052c186486b825e3c7a434c00f1c11214e60584c917e5210e53584cf14210fc665187fb07e222ea060c5dd018218520f2c65503ca15f2420c51f13bd20f65f484f9185120de282893e858b04ac162482f8a122ea23edc34b1bed05963ed8c54808f05940b3804715b1208e5bc8b88904301440d5416d85c20d7c5378cb7122a05b2107d1cb041d2066334844b0b390dfe1bf89a09023274c26489d686cf0d941b380e08a27043c257c2f7071d0ed628983b5095e0e8c09c43b5876a112a3f9c2850fe60a22407c9c1098a26fa405ca690722252a403c7cb0b7a1f564f189ed0a4a2822233c4670aa1019e1af8066853f19ec15482ab053d1e06172898e8efb1c1c3c0877c8f9730fc646852518c11ec627086488eb3087c7d3474f86a23a8a388c36301c11c2e388870b125d127e5b285091261121e27c8487093e4ce2296c52d0a3614945bb474d869a1d06052851703511cb626c8162802b1b4c00a471d8da60e220b1c5111606069c39085bb02c51c560f6825a8e27245418b471189fa14245b0470b89f624aa374c7d9206510ae1a6842a8a5714ac142468d8ca616aa0dbc66f056d02b607d80ac80cb01940db413980ca04e233ac0650eb1196e0328740848f0194123427f80ca09fa2dfc06519a101fe032807e8b3b019479b458b80ca3282299c0651811148e0328fba8a3b01947ba413380ca04ca277c06510810ba603282e889db019455b44e980ca363a259c0650f61038603280e088cf01948df403780ca00da225c0651659110e80a8d9a878b180c1e2442b8c060294145441386920e22207c5d50af90fce10f8ec8879b45c4881858f23050b0e369834b07110ace1128cce81b3111c1e840d78c022892032c2c31126036406b88bf09c2188446588e3113a019430388d880cb019415984b10966417a161c8930cf60b0c2e48e0a85870b0c18e885310de20bc46189f311bd0e4634d8fb886f30d34052860305190d5e1a686011dd10d560da81d28587224c91284e1117d0ace03291a7097641b213dc2311e1d083666b8af8837f19e427641b78cd2046425385228347157c0f0857c832310ac32d418b8bc6450a0c3c1711c9d05d60ba8f9901ee3e3a0bac0e901d645120b8c1711d9e2e4c2e089fa82e32e7c2df8a06827b0f041de85ff1e21003e024800f00f204f40668b16828b1ea42354143840a097c58e413d8092003c03c81e10196345466981a2824712d409140c1837e12ec1e68712816b131461140ab950a0af45ad4095868a0ce2040c2bd150501ee1aa895480ef25d4713898880c703d477c40598a2205c200cc6ab152a0a22007c1e100c60ffc0078009003207349138f2300b216bc6c780491ec2088c06f8d2b075a0eac2bd841d051e050c03b83fd00f60204055809515ce1faa04ad0b9012a4002055c15915ce1fac8bd40818faa0ffc0e6922707fa0f640408159025e061c573820d0fd6062c77785b71375020691383fd0faa041c1ff81cd07b20124425820518c60c640408357051202ac35b85510585020612f8191036e06240b885110fd602d4040818b00c216048b29197217a03dc1b6928c80f7045c388401982860ffc007800907fa0f640f0804900c607340d184e907420eac1d68d8f13c20814060827b04ee0d5c097801900f61474388407b825e06240838049034608842bf807b02e214440db861f088602d403082b30e461cbc0a28379027a4274856817520ed0de680d901901ee1eca159d2c32532407c1ea92fb0962418a05ac1b7016a0514397872b25324bec8289039201e04440ba414581ea14ec0e940b58fd642c200cc1e100c60ffc007800909d2363c1d580c106ae04bc1fe8143003201ee17b81648033078403183ff001e00242748d8f00920e841d580c106ae04bc0a1801900f60624913867b0346081413b810713c215fc1ec81b725f61c5438e92770f26051480f90af016a3fda0a2d08f231605d489b40c183c2018c1ff800f001213a46c781070092068c1d083ab13c2167433d857f02860ff491383d9155605141c8815905ee0acc03d81b701820de48004391828a07841ff800f001213a402481a30742167433d814307fa489c5558e4b0f9605921bccff71ffa113409e43558a92) (q (ReplayFast.packedGroup 6 0x13e448649758a0e13f455448ed91e213e44764923924613f459a4951826e25421b8cb1106e24ce20fac6810ff64d0c3a981f492db02240428d5292d71c8414642e78a0e0b9a405c5f5101525a660984c51885257632d84cb16cd132626484d309962eda264cb5f09922d8a4accbef09962dc2492cf291e62178c78b479f8bea1e7a485c721158e0a320f5c90b09f6244209cc137068a3e2c0f5813885cf13e449241eb85ce094c8f9888903d5254e35b856692a314441a681ab014232d46d18460929f16a453e494b857a29624a3c5d52301251620085d692870a2c56d828c927f140c73d493d931621fc0fc8a0a927317dc5154837906e24e222fc4d908bd0a7e153829e8c97190c325426381ca098a0bdc62702f5091e0168246926703d4499426f81da09ba276c3a509d90066357801887db1ab41f6432785260c9a2f4c6990bd107d632f81f48d43016c93e417b8d4205ea123c01f048d03ce0798e5c801706d40054177844e05da49dc0ef205924ce223898492571a746b045339cee14ca48fc4fd1539245e2ff857c9203271c3e988fb9b122f3a47bc055078523ce32c8399094e1c9a475c94909fa2f92474c699124e131462648e391c625b427d894091c713f42848bc68b6f1a7434c85b71a52247c0498af491bf14447d481172065236e35f86ab0cb204648e048d989ae117a469c23d067d232e35986b7050911be27c846e88bf04dc369845f244e402a3f3c4e1117d1dce3f385090ee5230e12981f0917f1b4c2a848bd9c6e259244bc4fd174920de27b893a9053225c4148836917722ec4a98505128122ee2838509175922e62848976890326bc24048ad981e131461f44cf9596133c557465b8cb62eea455c8af203d229e0b4811502cd059657d8164913b05f401b485390a6133c63e488d99822ea427d8bf6905f2234417489b96fa295a417c82f129d225e4148950912b22544ac8505128d2256283850917651fc63f889cb0a0623aa446c5070a0a24f2439c88d0a0e21ca449c34d1e75204633e84cc901f203c4a184fb12dd203e28484fd1791201e206824101263e223f3c96909f624f23b9c4fd17851cf636b8ac28b8318c424d45b78d3a1a6450e4411869a10422dacd2b0b69144e39e82f080f7152403d448582420c42029c77315ad013e027805303550e0664785f517b90be61d3889283471444369920282370b8416b40c18c02369204fc8070236027c1d680c0813f201c08d809f034615ec17c41a3801216b41d383b903460da622588948237046c2db8369192a16dc622852518c90da640383690bfe046c2bd88070b82027c2d6885716e22dec5d0838116cd0da6403811b0b820da454b8aaf15be2aec1d5838115450da6769809f06d2138424285130f032fbc611852517f9144e00488070b5a156c7888057074219ec434809f09c20eac0f98667098a2eec62885050d2e144c32dc5f51891144e6b087e7160a259434f859d10d6124a242c009100e16b42ad8f1100ae0e8433d88690756199c32e92090d064d0c2ce8483090a2ebc3ba839117f9121690487fb2676120636b849b08df14145e443698236201c2d6855b1e223b4c2e08b7116f62e841b484c5082e24142378505126604a465a8b6688df34442be411b8236030440383ab140a092444b8484855b0b8c32d411b8a26201c2bd8009055a201c1d0851300ae13bc2d6809f08de311c33a84e10cf621a402b8f1f02361aa4356854a88df144c1b48806855b201c4088513100e156c33d8667001216b4156846f195a47f470482f705ea043c014446f8b5a201c2898369188e0ab402b8009074a13bc01b880f0b5a201c623846f196a3a1c4ec890511ed11be08d815902ba1a0a1b4c5ad06d10ab628988070b5a015c3338369188e11bc65583bd1676203c0f982ac88df002402b8807074a13bc33d803702921e04007809f0b5a0584287805702361aa4240846f0a99144e40385ad013e144c42bc4e110ad225e4ec84c513c522364e2850911d921ce28288ea890b12144d248579e221afc359854a902317fc2f88e87101e1212289c513101f203c26889d88a27201c2d68f110bfe17c47438485939e28244ec85051679027e04f880701820eb404f84851022201c04f80c1075621cc2428a050d32092428948118b6e325460b841718890ab64d28a09055a26c23c1c0cb168116d611182a70509144e419888c890b12142db8c1709fe31e2242c9f709fe27621f8c0cb01be11f2060c0c1138616dc5cb40c18b8216d4500409f900e027c1d68807013e2d2c00483b107420eac2ad867b0cce16b406083fd10d238242be8f01043e08843c185f10d56095c022859d1efe28ec63184830e3e293a17fc2ff1021030640380c10b5a19ec70440c1900e027c1d5855b0cce0ec400483a1043e28ec01b814907b215fc2d680c10b3a120c2428f0103e60fc451d8c630a26162438f8aae8a27326c2fa8be2890b201c04f83b1043e0814403809f0ab616b41d58a3b0afa17c463183f39da6356204fc8070ab619ec00485ad013e311c78083f3074e0ecc2d38893001e108428943f38cfa139c266809f100e16b42ad8f010406311c33d866700120fcc1d28e09001e1a0c4db8ebf05ea059a1f9c67d09ce133440385ad0ab6027c7808203188e19ec33380090b4e00dc007868302323c7a17cc55b0cf6) (ReplayFast.packedGroup 6 0x540b682cb10ba33248fe81d50696027c34f82e106be29bc0b5831516da120c51d86850ff64cec3e1849b18362ebc2798bfc862b180466485b50baa0976780831900710756300825f0696199c369851103461d142f283ed084e00ac304810f0c76472c0ee925503920c1c2c686c70bba0c54372416d9ba60054056893f1f8502b600a80ad02da0b2c5a0885d03aa07b63008349051602242ad867b0cce0ee41d382f309de164c4248db9239607b4252837483ab05b43008349015a00541658b4105160b2433d8cc923fa09745378319038a06020b6c0ad02da36fc04f8b0913ce0e1c056816d161236fc04f83bc815b005433e80ad062e18041a482cb059217545a083b91e02311c145864704ba02240ea858a862f00540568387013e36fc3f08713196e29bc71e827900620d8c0c0420d922a0c32056c0150cfa02b4300834905921c742ea828b11423c040f786550c8e0d7c537820d062d0dfe5848dbf0dfd02b66df801506fe02b404f867d0baa16dc1dec07b1cf50dfe00a8cb7199238f217dc60d0bca18ec2ef86050c7e020c4ca84450a810b0e33d8cc9077a0e5c59d81f190923f242d54015802a096c6e94015802a156c33381f10c020d24142828d1ade2d0402882c3074e0bcc424867b198a16aa179c69f04a62062161ccc9077a1e0c1cb8b3a83e3005404f816d161207c46df89e683e30e1c00a816d1b7e027c58489c10eae00540b683190da6062c41886c303e2489c2a641f182c20c1c04f837e828f0b8c25040db8cf609e40a3868d0e29005633e80db081e0d2c00a8601050a140418c85d510923c046238f6b00710056207867d01b6374c1a585150da60b0c6b2801505e60d7c17d82f7247a17543a286ab0cce0ee42b981f0881f19f4207860106920a142a486e8881f036c1c384bd0cfa36fc18c809f081e2c244cb47458cce15f432686c48e3b1754028855c8a93152432385d51e011c4e58486ff897a317206dc3190cfa036c273809f128d103e1a1835f0dfe047c323840e8dd3175462387828a9332dc129860106860d7c17085b50e25104e28888df0dd1036e06d825b8696062a06dc6d301b60c6420940db81b61b040c5c3190e39036e8fe8cc9013e199c33e8db901b62c242a48cc90cce47f406d825b1b1a17542ae801100960c644188f61017e26740c58a8081b70b841a1821b14de036c82145498cd636643fd933b0a911a763a289e086fb132c61e437586ea0df418745b38eae05a21bfce0d10e61a1434e87fb26760dfa280c60106961454333869f0a0114ce2e488568a0328942d983a707721404129828506ea14ca449ce1318f5140628a8133006e12ac449424b938e092c15b44f793ee140427b8a3c8e7b1fec99d873c93f328345618391154527de52f8391147d27d663886d71845157e300855f0b1602842c949f18bea326a39ec73d155d27b6095849d9aba127433f479b82561e6a4f4c3ff07f6229e0b488a7119d279e3f08e7a936b43847968231228d1a762288e7b0d3a26d24f0c91f09961c2a497c92f0996256a4efd3430ff619741c88a691706132c615498d931a134c54844c9899217f44ef476f8ede1d1a169c721158e0a0a150c2a105a52716361828c931b2ad42658a9286ff1a944c68e3706fe23ba4c6c98d0bfa27124efca6d09a628d24e1c3fb09cd17062e08718843b34ac10e852a8e271c4c6f247838b261e0c12e474f8e9e2ce22a4c5491386284436b8a3d0bea298a4eec4d10dad275e4eb8a1e93a308bc87b40818102281a0f8c1f10cb103460448085018a03445c541f183e2112a4cdc3f1135523e647c89d10126266a040c08116b1271e4e389e693af17f457b49cb939627ea4e9ca1b1821272e2fc89ce93930eb42ea49c789ee14044e448ed91da13f428389d48a87112c2a146538a860eb4329840e938728442fe85f70dae2f1a281c9870a0631fa405ca511762024c4ab45498cba317433f88bb0a921fec9a1880a842b00fc10a43ef87320fba4e0c94d1cf526e652489b892e331342628c1e92b325c44ac40b5816a31424dfcbf909f214145e247378c521cda3a7cc23119a1d3c57e4935926a141c27c896e91ff23fc28384fd1495240e57b850515f923fe47f84f9120526ee5d38ebc93732f6c2fe8a7481b7036c12b8b2a8bf717ec54149af8986255a4d4c4f90a0e256a466cc23119a306a4d0c9a119151c5e38b871f0e92365a4d1c0cb019a18824d0c5f917c1248e4d1828485cf0b9c491499f8d9e1a4239bc65f164917ee2fd8c8a83d32b040f487370a32314a0c5c18b1b09265e3f08c5c932b06bc0d8858d254e17724c7c033078121064208f0891ab23545cc498b8a1a3692492c9250b0616148ba4925a1fa16048834841a1fa0f7c880427b84f6388c77f822b21b109ee87b827b21890b1e4fa8841140509968608f8304ca43b20c5c18b045624920c5d11f0316452a037c2c7266a01ba4c2c995189630742618b9a92eb38dc52c41d781da075a49fc103146d235646a8ba088c7118c5f0493597fa13f44aa446f88de3b1a48fcbb509fa24da44bccaf0a9d20de3a286a5099220dc49f84fd1781202e4058897126924762ac8607096216420f5c1eb0a12247a47ec8fd0a1213ec48148fd91fa13f451e491b9236142427d891c92372bc427e891a922319bc61884fd09f624da486c9751222))))) (q (q (q (ReplayFast.packedGroup 6 0x2904013c88d08a1008e22889f31225005633e8015001a008c2ad86010f1a0344022809d1b723c042bf8027069a242c03d84770daa035c087838f0c760bdc06182fa80f704dc3964027802a003401180450ab60ee41d38c630c021e3404f80ad106e009c0c5825d08a1009e00a800d00460344022809d013e199c2ad83b9074e318c3008db90f1a3c0433d8477106e39ec12d80270d5e0be42ce8147043e128c138807b10ba09ec12489cc804f034433d857f1216248c424811f004e2d0417d80da823f2124068867b12860a3412782d52396036e662868d0b3902b6068850d09b20da40a3824f015a036c14686b70a95036e2d8854e815b12a416a409d8ab60e9c1dc869f05e602b2022c0db001a156c01186010f1a005404f8667013a0d344ac8044813b332433d894300a20b0c4918285013a0b540c182210b55011634287fb2676011435287751c6e047a06dc00d004618043c691fd0d3e0b8433d855b016b199c1f74023816a0eb400a867d016a027c32e8dbf00460b1406d820d0292062c0f6898d0f7e2bcc5ab88dd2686090427b4149897e052409b85670d6e058a106c4f51ba6052409b8347062e12fc0a48347026505264f08911041a1a0206dc65d0dc60adc22892050c5a19bc4f28a5d1be62afa011c09f001a156c05a8dbf02922c2473d84f50d0a1fec90993430cce0ee41d3802309b2036c3548fff0d05036e26c80db028e206406280d308f6153a0a4c09f001a156c05a8dbf0cf61a7c1708b6d18c639ec34f8667077223cc251880f068e374c099c897160504be28284d1026502d600683150a66374a03dccc50d19008e32e8e7b15e60cf427b8f35138d00366e9807b0cfa008c1d6813708c213641dc800d112e1804329400d8a220a6c00690150aa1008e011807b068602d41a68d3d097e0ec4097858b10d60fe42a7412f80f60d0c01184bf0a2204ba05ac023013e02d2097c54f0a960fdc7e340b5897a1a043fd8dbf08de02d2093c21d0b69008e04f8023002a1d3c34287fb26761202011c34300f6005404f8023061a0d1c28881270c020b841d884e90b1608744614127868e0b840be812f0292470c093434380f6144433e8315069a180418b85d50ab90c5e09a8820862b027c4ac830d98c636fc2378e7a85932bdc27d8b0e858b1a5c34c8b6e841b19749a189df072224ba03dc07b075a083210cc80f056d083603d820d0592027c25e8219058a1a644f082b6843312f434088010ee21fec32e830d0d3229a415b82191dad0c365b78451093e1424265896285930eb412ec25d12b90b165dc84cb16c909762fa865b09962e6212dc5f513e2196c28f8c7a841b01ec1d6820d17c6096c407883284b708341c08bdf0ab2181c32d856916cd083604f86850ff619741068c9b14d22622106c4bd013e1a144008771041a20cc284821993061c2c4b288a512fd08362fa865b0a4a31a20f6caed1045075634b8699189904ce32e81330ff619fc3138c6c82674cec2e0411f83da17d454d89ed126d01ee04f865d097a1a043fd88010ee201ec08f8775041a02d445d8829123a225208fc07b097a027c34087fb098a07bc05a85050a0e24da03dc1d5013e249c099807b023d075604f84bd0d021fec03d933b03a908364a48ba314d22fb20f6cad713da258a0eac6d71c6e2acc4f6895a82671a940ea411f856e19bc3368ab912c21e6c5f540b58cba1c6422888e8808f037c90b4015808e00543d88dd2808f011c00a80b5075a25343c685f1023e0d7c584855b0b923c041f9809f026502d600a83ad023e12f4023894d06be027c05a894d03d9047e00a83ad008e2d2c08f4133929a214c4218450823f0c6400a8219041a156c2e4878d0266047c3ee829f1652187a106c219008e253418c8015013e20c4106837f05922204099420d863232dc5378d2b04190866023894d002a027c10c85c90f1a3a542f88e7a8433011c00a894d013e19744188219161212f433f87fb03aa1c6210cc3190686214465b8d2b06c60c340a4821904a613a210cc2a5165238f4755801f027605a2023c015075a011c04f807b016b07bc22880b483df1dd4262865a808f00541d6801509c2011a099c3fb1e01011e0998601002a1e3404f804706be2c240f7866d07020ef20f7c07b03db2c2462e81d58eea014c18b816d82560862099c01509c2005404f804706be2c246df807b10f23174315866d0a66306456a82c51301011e00a86d306320e0c36188bf07f2229a022cb090779005600a84bf0cfa011c0b6834b0c920114266850107720e9c0ea808504e604cc01881ee808b005425f816d0c920114408416d808e005433e816d0c020d241658b4110ba096c26681ed03aa22842ea835f04b9096e00a84bf008e05b4165885d06320e1c2d9416d802a05b40c584c9013e096a0b6c16d008e14343698015097e24fc2a8416d92b20052022c319026e05b4022816884b71a74228418b96fe0df45c74047808e0e1c6e94047802a19f4023825b0999011e33e8015099a005425f86d30632062c3618551008e0524467922702d107be2af80371e02051c2ea41d58c020b2c42e82c9051607b42ea81ee802b00546e9416d8a2a1f6a056c14705f100561c3867d002a05b40568cc9062a0b2c42e91fd03aa027c1ba83191e650dd65848a3b025239ec18bc775093a014a18ac67d015a) (ReplayFast.packedGroup 6 0x40478481cb023a3f620e5c6ef25c2064c05887c904c6430412f82b121d9047687e86ed04ba054481840c5866e43b2032c10321e60a5c0808f0900b603f47c1803b00fa425c0718deb1bda43f422a823f22060f8c3e686ed0dde1bd4079879525c21d7c87d81af036241ec8188065218204fc13381cb1c1a0b02032c10102d204740628303061216fc1cc81e723ce0194550423fa1fa115408190f3052e0404784805b01fa3e0c01d807d212e038c1fa823f16464b8412c86a104e7015c01d868b0af2083c42d825f01321f242128fd90956150212cc07d1e1200ec70686a0847f06d484b420f877e0c2c21285d91fb1077e22380f108ca1ea496192ff0e1907766a78d4d0d8906ee9158b430925034e15e81f70d4a1fec40287512426034c136413d84be15e409e417b988e173466440f781ee0aac0bd40f786f212e46c840d39be60bc416f87850b52223c0d986eb09fe151205ec1df1fd2033a051c8a315b9022e1db860101160e941d580a308721c8431f858709920f7430a40a38d5e028c03c885f0196096414440a38c9a19142c380a3085a4d2c30a863f08ba0f742d088d50d8d028e08784af041d022e2bc869f01162124036874b0e0a1abc212860104be0eac48590290bca181402f80a3051a16e48e58043085a4ddc31f86c703760a82051c69f1092181402f8425005610e4139863b0c7e183422280f7052618541c682090376183a045c6af0c02097c2bc828b084600ac21c8ac7021e472c304863b0bca08fc045834f060e07240ee83931cce17742f1829d00ba0c82045c9950bbd01b665a834d0e82045c04380a3196a0d343a08117010e022c65a834d0e82045c043806d06f20edc1d2803704a60bac3ec40a38856022e1d2834080db01b42bc808a80db022c03685170cce02941a6842b06f20a940bd8cb50e82045c05183ab074a0fb401b83c51a5e1752045c0bd00db022c06280d31aca01b41d5847e8a9303b443d45418af20eea0c3c5d7030d14b601d80e504121edc04b451585362852286c2071bbe08162869048809f013c102450d8a1a411c6bf8a148a1b27f48238a728a030e9400a44f78d9e360226bc6771bf513262648ba0899b08f42f744c9970a14945bd44b38402080c19e431b8d4e325c15b40678da20c6c03344a997423ef429643758cee0dd2252d33b2426141c41a44a38cf6199c34f82f905c226da09ec67b0ab60e941d983b70b4e3f8c09e44a1922e00521b1c36316990d061018201006d0c9e174834083b7076c1938225218d087e10f887f151a07dc513449f85160a341528478893b1adc35982cf05d612cc14544858b8e3c02240c05700a2250a231cf2908a713c477240d1813e03421cdc6d30cce0e6a213c13712a62c0a207c0e90f650fce1f285c484bb4a0c93584bb08a6222a019c03304b90ee64f1894b167d0ebe06f875c874f00744c7439b8bfe47121c3c679133d085e10b80e515a21ce21c0c45b0c4100361d9800c86ff114c87e437d813e1e221bac5c70d1d0d8e4fd82bd14e1036e12980da817b0e9405e836286d334ac7b0833886c7311c01b820309d90d7e1dc844a8687121432c433d874e0da218ac3b3002907362e681cc861f24e45a9430d8cc2198c55742fb874a0edc27742f38a3a1102162c5af0b9e436a161c2cf058504ce1d4895302650b0e0b885d721b50a6e528812b121109ee1d48bd484b7197c12d41f983f24a044cc41f983f207f44d242718736108212ec8b3077d028e1a580a284b71c5c31786310ef615b2127cacd105a2ac2125c9870a122f82124cc7f08c62e7a120c9531a79087e2b2893c843b3dac424830e841b006c01783c08297052c0b3413389ae04dc1d7813283eb039c4be41ed8eca185a0c5cf2f0ede3e6a0bdd34700fe4e04036417999da1d9c6914035806a22a20b1ca0f11d9052607780750526205208fc015023e2f640a3c11f002a22e40b1809f029206dc0a34163823e00545214147813e0524228811f002a310a08fc147013e005430c811f1222058c27e87cf128105963378aba82c7027c61887cf11c5051e2fc816313e6051c28484fb11e1058e0f581478bf2027c08fc65d03ea18a43138d54813b027456740db8ac6051a056c3ff10d102762fc8aa2804f42544cc4023813e009c011809d008a27cc50440458bf22f8a013c023002a3232011c023013a005430c81650cd61a5c013855702f2092a013cb570ff61d4c0568a048047008c0228015004e23644a84027804e2d5c3fd8753013a036c4e781fb1e4a2f7a06dc027002a18645ab93430ff61a5c04e80db0cba27cc1c889d4804f005430c802681b7141408f402381b600540b1861908a2008c3f841638cd61a5c00a8cef056e052600a8618823f17e466640db813a00540a4838702c6047c06d86e115ed058e5ab87fb242620bc228875b0fde25da06dc9cb01b5052636980d6823f17e406dc9f310e6114204ec09d15bd035e18c8066813b005433e8cb3013a31ac56b40c38bae393a04ec015159d011600a8045013a030c4dc809f212a27cc4ce40d182f61cdc15b40c395be02760228015013a290404f8d9f13322d5c3fd8753015b07ec2b7409d808a2694509809f16ae01ee3fd87531af5011600a8c8d013e19ac34b8015008a01ec520845f11f60ada03dc015013e19ac34b8a410ee60ada022c09f002a)) (q (ReplayFast.packedGroup 6 0x12c426a4013a1fa001c881804d0016111c1ed807d0f521e9497f806321fe025c7c1861b1e1205348189097096a06c40094097886602a203ed0fd000e440c387909680c7001c88183db2586079a003c00b000201340ad8f090a6237b487e806300fa4404420844701e212ac04b842503be11942bf87a925fe001c30d90371f064304053843f0a1e15e41408a870ba5025e078804d000214c40058b410e4e3e0c1ca861b21fe1bdc21481c680fb018c87e8001009a056c84b84ab02a2138c81884bb012e1d5a031c4e10001013603e8f83212e066c83d81af034201340c4800100c6026c098d2271e11026e87e85311bd637b407681d30e5e1cc497f809b218240dc15f83e321e6440c143819e813720242cb827721e643b41bf86ca80c701f47c19097033641ec0d78189000214c488080f503a61ccc39f90fd088e018c420846a80c7440487e8447212e0004298818901ea056c88183db00c501f600081890a6201f4784909701362104086c0e50c361bcc079c73106a9026e04d907b033a425c03e8f0901ca00040c48531001637ac6f680f3220612ac1fa819f086e06d41dd81d321fa15942bb857b0e5e11ec882809f04521e6422d892507e503ce0c490fd07c6186c073c6f30e623f6a04dd097011a0004288853102d614840d4872f0d6e4a642a58151206243f4086812c80fb425c04d9101000201f40ad9103031214c487e83db088e018e03181b1049a12d4009872a8137002c0ad83f9029a051203ec0e7212d01d6267824e800300040058075085a04c203ac09b0002425c87e83f91e120fd488183d921fe01d42d88f83096201f203ac1890962083c7ed4013a4d64a0c1e88013028100060c691032202026c000818900ea40c40a68f09212e0f647ed835b0e6501d600081892202026c1ec90fd01e6425a000d0972202026c000903107b243f412e8d8a800344040c691030a6e026c1ec814d1e121f1c0da80f50f521eac00092ff0e62186c03a903703ae3e0c15d90c125b643ca0c6d0fd212e0544818815b1e12440425d826e800f441478492c325fe186c03880751f06001c43e82290f5e24941558b3681e703d429d825d0e56093204dc00b00aa43f404d9103096203ca04dd0fd031a084c21690ff071a10e47c18437086a109404d81512062056c78484e7041201546f58ded09762dec1f291050d121b1409d8189033a14b483d42138136056c42084a909cd06360ad809b09ce11dc42084a8812f3c2421c8f83085a43fc03e83e5220a11341c6809711220f5a04bcf0901ca00ec21280550f164b8404b8189031a211483d420f8dba3f7a104c09b074e045481890fd00aa37ac6f682092206139c0ad8f09041e04642b8910507ca12a2107c687220a0f9425d8b7a8413002c25a80f396f60f8c079414590ba059a04dd0fd0956440c04d910107b613240a283d90956440c04d9101092a002c1d484a707fe3c2487e82091f06136c05442098962186c37987350a6e13520a2c13707b212ac881809b2202125400590fd0812111c1d48b41029a3e0c84b903101d614fc8128797028903e622485371161026e04d800b01f204c622c847c81f303e41ec90fd0956440c24a90ff071a084c84b40f9813611da079c0791e11026e04d90fc8163099c3b7409ba12e12ac8818495085a43fc1c6809b029a3c241f18212813710b487f844d087211b47c1909700c212ac8818425092a40c425a809b07c2441484b90310362039c0058131026e059c37d8ac7218243cc021831f04ce1bf437c8323253203cc1488dcf21f60964876409b871a084a03ed0cd0c3501961f584c880c70534818400b80160194880853b212d002e87e80f91f06425c03e806100ca44040588063042a019488084490162002c78480ff21e60a5414890fb21da083c3d487a725864e6c970809b21fe0e342148fdf041212ec83d9031066e16ea04dc0e30196098c18f90c103c6309c7e4825f066e08fc04d4263884a1e8210ad107042a43cc07f8f09212e02c403291010f8e1ea497f861a842b01f40308065220202c414b8063212d03e687e826321fe020c84b80fb21e601840329101016203e4876829100c503e607d80f900ca44040658273042a09dc61342159e12383410a90c084e7019488084490162038c3e84263819a376a005c0652202112405880e30fa2002a11fc18d20f5002e058861a8003016c3d487a525fe002c0008070841f02c40328cfd220102c603291010162440c0e5c3db21f902c61ec80652202210487e83dd0162441208ec155206102c602580f91f06425c07f90f3023a43fc1ca815b02aa3f648188b1b041e02c42bc90c0823b03e47c18065220210a484b80ff21e6038c08e90c1063e1c0439f853b23c504762bc85d70133137424c406581c637ac6f6810301fa04048798f83212e3c2403e803b00b6019415f80710e8e43041ec81b5047e1a2c7b190fd04e609d497090ed08360a4487f844d16450196032910702023c2484b80fd1f06040c87980e30dda1bbc97f92e1023a06d411f910303963f641ec8f0900b600ec03e90fd06fe0f94255805501e6103c88290fb21da0264860831f027e10940c4818d23fa0966681907a813315042bc84250666097c04c423f87c643f208ec41b21fe43f408e91030dda49ac0f3c4b11fbd047684b8065220e040c87980fd1f06) (q (ReplayFast.packedGroup 6 0xea41d984c9099630a20d7c1b7035e2dac23783ab107a13145fb41af89f613e45d781b7035e25620dbcdd30cfa06dc4c281c309f213ec5d6847315cd070e61584c517f506de04f81b709f230c43e741b7838e2fba0b1c1b70386058c48641c3836e070c33784cb0396029c47183a91261072e26584fd038e238c1d48b82838f19bc05341c3838613f461641c3836e243c50788ee836f06dc0dc81c312b6257c27d83b3123d070e0dc850909fa2ed41d98c28837326a447541b7898a06dc27e8bfd09fa203c1d98c60836f255440783b312ed06be1d588ac83530bac03f41a5a37a3caa0d0c5f50d3213ec20685eb1d06319a0cfc3a5006900ce3788033030106760fd87d483371d4c0fd856a833338343ea41978a2210420cac4e524210636056878c82df19a44c541658ac61d620a7c55b0909051e04e8adc828b014444b41418d82236a099c3ff121504c61ff82d2825b1444013842709b2254c1d98317112d047632e831a82370d1c7c5889d1ad1045e38381f3062902462fa85ec811f10342fa816f032e0cb499c81b30ed21d8c3b587770f824bcc39484f3065e066431a848b091a090c1228091011e179c22b9264822b140c3288e4516b2371c56e40ab81562822088c425028d0436287843a82170d1408d40f980ae15f207ac5090bfa1b8a079c925082903ae3e289ff14ea07dc56940d9840a3722065c1a50322073c10f40c58a0e27b2060c09f0d0102de1d580148167199c060409d9576027455784c50e7a12b204ecadf013a3a2c565409d813a2b3c76980a995ae029e04f87ce813b02741d68ede813b2b0c0538aa30d3613ec56f866b015202746ac40a995be328c9a180a7002a197443884b313f1029e56f809f0cd62b5c1d987cf159d025e2878a8681073cc4115914a81033f2c798407d8bb601ee1a8837c80e3027c0db40638aaa1f5c3b682ed0c660aba013c063009a081c167802706c629c45a689fb159e07dc6e28a711b7630fc630866f0d020adc27d80d2804f018c02681f9004e284c03886370ff501c6340866f14b1009e0268063004e01c403d81650d0101c602680632129009e01389a480c7027c026ca83059e02041038205058601346598dc50bf62bbc275806300e201f44c3824b0a0e0ea4610407d82663b02031ca070d4e09ac675892b0f0a1d543b6823d069e2c9c447826d05e20b840c98339068e261a026c2cf040e02041028dc505860b142fd8063191601345418081059e434429883d915ba2d645038e5b193e1d0c3bf877d047608e444785a9164e08441a781b305c2427c0a78fcf032a025a031c20701020814161807100c6322a038c27b1375018e1678207010208146e285fb009b0abc56e403d83723952015c009010a022469b801110c5004e88b91b30b1e4682005d1190b0a468a003c0cb0556259a000d09700023f6400581b5007a440402680f50a763e0c0158425168206240e9872f253243f40038012805701c4818807d000f00f488090fd000e21041ed8062800f00ac87f838d25fe4b0c01e910101ea00047ec80d9000e3bb4784407d807a440429d80f5005643fc3d491e280e300047ec8109007a440429d80f5005643fc22784690f524a64054406382aa440a01ec1b500023f6403e807120623f4c406929923da1cbc379803d051e02cc0e8836b244e3c2403187ba807b01c48188fd300023f64084803d07b200ac87f844f036a020c97b825501da43cc42f8f0880e301f401590ff089e06d404192271e12016c038907b038616ec05388f50a91029e043800b051e038422d910705460a7406290fa80e33c2407680011fb2016c03e802b21fe113c0da808309e21fa43088725022214bc395828f03a20dac031c2bb135643ca01ec07d014e440c075907b010e018c0e1803d02aa3c2201ec02b21fe113c0da80011fb2002c02d803d01da01c437686f324d61e1c05b8731051e074c070845b220e43f41c68fdf203e1464305841880c7029c88183f500c62dea075c0a7220600ac87f80011fb2042c278871b0c223c24391929902aa40c4054c12d21f9029e03e81b500023f6429c8131012f00f43e693010ffd01f6000807d1fb101360008fd90326025a015c0011fb200ac7c1804d012e064c84b404d809a440c87e84b1014e02a47c18433083644040e5853716f60ffc88287a1124a16942a78c34814f102c05340a9a12e00047ec81930836025a053d10321fe00047ec8f09007a106c07c910081370eec4438542812f026c420809b1e12440404b909681374404005809b00ae01e487e83fd014d026e046800b2182026c12f826504ce33dc879409ba20200047ec80410136012c005807907fa425c881853f036a206a04dc09b1e1221043b3409b84be0234005809b19ee0992053d103212e03ac29f870f01e61eaa04dcf09218243cc70681fe809b10b40269096812f00047ec81930a760432031cfd32061013622c800b009a3c24201847a809b00047ec80ed009a1bcc398806300fb06240c985b11f05018e22c800b08fa14c41aa404d81da00047ec803d08b2002c03883d908f5004e81881090259001e25884bb023a440a000c013220243f40039103244e3c241f18007002644049138f09009a16c47c190fd00aa440c30d86ed0de64a0c39a8001092a04ec08a8117206241ec25a8dce8003001c88180010a62) (ReplayFast.packedGroup 6 0x25ba05cc1b9093602e44a440c18402036a05cc0c517dd02b633d801905c2199c34f816500b226da00cc071013a074c3fd921301821c1c0e880ad017200640c6806d03aa13e452741d5815a02e40368a64831b02e404e81d30ff6484c0608707015a01b400c933b03a225d452740c1817202b40368a1f0182074404e40c1813a02b405c8019031a2bf40e987fb24260bc409489bb0a2e01b42ff866701820d2c027839b0632372a0c6c01915fa074c3fd9213013a4cec17686390935052650f85f7164102e604e81d30ff6484c05c801503e61c1c57b40b9813a074c3fd9213002a07cc383801900b24cec57e8b051f5e1322056c019013a074c3fd9213017200540f980ac8173006402c895903a61fec04e8019017220143c28d2d242605240c681d515fa27640fb8a4f01162ce41b88c228117143c04580b283ab052400c81cf9d32301a0c6c01912aa052604f809d018a074c3fd933b0dae25ba05cc019013a074c3fd9213015b1c1c2894019813a0c5400c80b90766074c3fd921303e61c1c04f89d7015902e604e81d30ff6484c18a81f30e0e006405c809f076620ec4418875105601c43cf40b9862a080400c81f3013a0be434a808b03a61fec909870712361d8405bc09f0239006602c80b7062a080404e81d30ff6484c0f987070cf620049aa809f110a0be405c8019057208ec3ea4019869a18042ad814924e20a2400c810f26f216aa0a4c7210af2161a05bc3b300e202740e987fb24260c540f9870713ae0b242c440ad923604da02cc3ad00b202b405b802b075602740a4869f05c206ec5b6414983a61fec90981f306321c1c50c8ae315c22b9417685fd0c66213202cc059013902b604e80ad00b30eb40a489bb09c21a9433d8601031a097c0e987fb242602dc0f982f102520bb416c86330e0e17241ec809f00e20164042883f10ce3b9a02cc5c9013e19ec300818d0b0e2db41d683ab0cea049402c83bc8293027405b83ad03a61fec90981f305da18e431983ab2676197438c807109361dd2056c3ad013a01c41b580b71686356c2e483ab03a61fec90981f305da0b7416c83d90cce19ec04f8dbf059e04dc4dd84e11d2e458c05680291e7e446c0ff8148834f074c3fd809f0cba1c64228869b18e1059610183b700290506352837306de09b40d981f481831c1c17881290a0a030465a890281831c1c4d882ed0c5a03043838aeb0e0e034c50f404f8696068c0d38c5b009d04de08e86270c664baa08cc4d3180d005e0e78016820f073c2a440f1839e1a82057c1cf1601028e0e79264811f073c12a40878412393201ec57921bd00ae1d0802b00120ec4277867b0cce156c2e48165007a02b41c78b6d10ee048408c884a807b073c01580090f1a1aac1d086670ab60ec42ce84ef0d82172478083ad043e027c1d5867b02ca3e9c2748279024a04640a08271179635a405781d5007a21845238a7f12121454533808f144100f60518fd103ee04da015c5c90756156c333867b1ca2021c0b28fa7007a087c3c683b1075a3c041d086c104f200ac27484ef0b3a049408c81411ad23fb4057827103aa3dec14d403d8b92156c7d391730fba0eac1ec857f001e3cbc01e845b083e45e480f87930dee03c4042861b1f3503c62e4917307b215fc3ee803d08b60eac20f9179203e1e3c8f683b10742156c0b28e510cce13a4083859c807b156c2e48fa7001e45cc3ee803d0811021e3ee855b016e17247d3917300e2460401ec5c9001e3cbc1fa917d007a45e422e841c807b03c422385c900c20f642bf901f0f1e4b0c8f6823f05c20ab43258301010e44a48b5803d210d08fe1d685c91ca2156c333867b16da0fbc083c107024204948278709210d08e647688ff0b520b9a0cac5cf032a1742114c08b0b3d087e1ba86b31ff1085606982b68427027c108cac314ca4254630420f868e3ba2104c1131a7d07fe0ff822b046e446a0ffc9d122c507be1ed84c883cf06dc40f41df8cf232420edc6d30886104a0ebc0a51f51024e5528919012628520eacad7154a24645628a8b100e28520e7c8e5039e22d20e9c09f00e21a120e8c1f70fa9073e292889e8397138c90841c78b1e076a0e1c3610e2106de8ec828c835f00dc174908a82c72c2430c816280f30e3c511807882c72b2c58a933905b61da472c87491201051636c8d72826f27bc4ed89b3090e269a054c7fd0711026e0fb81fb14e101c6054809b013e01c40ea8137062a07cc1d9865b08a2047455f4137826e31242f98c3e826f026c04f8451189a1e746214071813604dc6318070826f132c05484c907520eb430c40a9826e131460d80a9026e1314493809b0be601c2054c137098a249c054809b181a051403841378152026c04f8c49026e11440a2c5f3115904de3ce8968815304dc054809c826f25641d581ee815325646e9809b013e02a404d809f08a225c2054c699056e047425e81f30a65029e17881468137027c0db84fb013604dc053866f0f9e02a450789cc814f2ee4053866b177d04de0d784bf1ba6058c7688426813706bc04d83a9076613242658c3e813706bc0b18dd309ea12fc0e1842712a609042308137062e112c04d8315040205120e1c1af075a06dc27d8bd8836f06dc04f8c310f9e02a450789ea836f06bc25f8dd302c606dc213824108c2123c2488c61062a0d040a241b7835e)))) (q (q (ReplayFast.packedGroup 6 0x204c69b400780ea0c646d080870d7a1ac41c183071ac606c400383d90cce06542bf85991ca6390409183fb1c99021e0438075000e199c0ca4087800e18f43218115015e101c1898e4d1c8205342588086815f04542bf807507b202bc06480cd01c604dc0008cd902ee3722057c103022a036c05780750d62001c2d686670c8218f433482d10b5603640b480d7025227a46d08e491c9a03dc29f816282071af403a86b1022a0e0c00386670c8218f433281030802211c2a38166822b0c6403a41119136274a06dc0750d7a1ac4154818e815f1aec35884e10296119a03ac6bb0d620bac03a82a7015e138423340af800e01d415389ab0cca0f6433384790b9e0b54285859901c6036c0ab80ae81b719943338027054e142c23c8669009a036c4e18e5f05ee393206dc25f025a07cc33282b90cce0d3c06d811113420452096c6650cd2109409641118cca19a4088812d9386348c4688cec81b71aec35e80db035502be6ca8dc9199637646838de105fa0bdc02d861b1aae373497f81b1015d03663328669138501d603a8665000e199c2e783af0c8218f45c64075855618f432080070cce1994423404d8cce199433480750b8623040fd889b1881001e1ec812d000e033407f810301f6184c20484bf01b2370402641658b4e16ba06cc669137603ec08180ff019a03243338665059604dc2fd8205026a332c6838ca91ba2376461085af0c36111c2bf86ed24d60f4c1ea84890e3d001e0038145000e04b435d86670cca16bc61b80d908b61f9c0f4415780ae2aaa06cc007025a0362003c007025b0f6435d86bd0d621ae404f8e4f02ca057c09640d98d7a1ac418c80d90596070c1c141458632393a096c15d02ae36dc678814503b9013635d86670cca1ae422089a10cd21994333804d04be04b46598c210cca199c33489bb0faa322c3f581fb04b504b66788e8d1d021cec6934007875e0bac33386410c7a199407080070b5e04b20b2c071029f027c749413d83fa25e209bc6671a8e148c10340d98cce199410380d8826b199c332850c825b199405f83591d35048633285ae823319940ce814681b704d41538ff503121aec33386b10cca19a412f89ab0a162aac06d815d0aa204640bc812100ea1d9c6838daf11822952090c667198e1de4665411987b243941f340db8c7a190c1888cd91c92344c0a8876707d23932062c4dd03bd02e634f820f1ba502d63698229032d024616790d080a7134408c402b813e01c406240218ff6074a009c0530e0e1d82005cc93049211dc2ea80130016160c2c0910a803b00743fd81d3103a0b841a2869f0c0237a419f834f047a0084015809109ea26ec54387bc805737a4170801d0ff6074c34f860100562db2010c01d00421a7c1708b6d1bd21fec0e98601005700ac2e38c208057156c33d802a80430b8419f823d1bd20d3c00e87fb03a6207434f8021137602463ba88cd18461b3433886250c5217a460a402186ae23346498671184900761a282e10c02024400e82030042222419f828b01420602010c23d0122080c00a8021084202e434f812d017e233405a8357176230740d08bfe816b1dd449381368123048441f80db0b16154c17089270fc61a7c096817d067e08f405a83571376024433187750e31024654c8ad701222aa2096c927068a1a7c300813d0eea04dc54384f5025904f65d88c1d113229a44ab4137937604b61868718824302e417083450241036e05c82e1068a036c090c1d30ff246e432e892702421dd43f18719137e0b5c5e64121983e2fb42928bfa81b7036c33c8bb1183a226449385f517961c6206dc0b90fc61f0c17080db0cc604b45d88c1d0d3204845ff412d868a1a7c30089270eea1c6427a8a87137504862fa87ec81b7199c34f865909062a645568ad70ab22aa4279809102d6234a05cc2e10d3e18045b680ad01722ac42e38cab154e3b0c5fe8519180d02e6056855b0cf60d14170869f0c02199c33180b90406053c3c687751762307447980510d3229a438c8957160626ea05cc69f05c22db42ad867b0fc6484c3008667136e0fbc3c6812503e643a417080ad0d3e2db42ad867b0c0237a419f823d016a171c015ccab00560bdc2d340b5976230740488bfe80b30f8c26440198cf6199c2ad80190d3e0b8432c80b504be02e40b2867b003202d412f80db017201c434f86670ab60b8432c80590a020edc090825f09060b840e988050f0a1fec99d8839092604948f98327068e0d3c11c849b0f01048600c80b504be02e433d8a4d0d3e199c2ad82e10cb20164280849302420b8413c825706ca427a02cc059027a02d205cc3b3003219ec18a81f3016a097c06d809d013e02e40968dd2817302e440781368173097c6df40b580321a7c333855b0cf60b8432c80b5017220fc0c6c0c106bd02e600c867b016a0c540f9809d013e036c05c8dd3025a36fc0c6412d8cfa04b20c6c8fd026d02e61d980b581720634287867b00321a7c333855b05c219640dc8347238602d20dcc09d015a01c404f81b9015a293a0dcc0c5120d0636056867b00321a7c333855b05c219640b2c1bb002902e633d8019015a01c417081d30ff61a7c333855b0cb2120c05c40db86320e7205cc9bb2676126c52740ad8cf6156c00c8071013a02b403682e10d3e199c32c848303a61fec99d809f017227d42928bfd018a) (q (ReplayFast.packedGroup 6 0x940138ccb045636f2013c231056500960028cd51b86089c6f340238036001433386650b9e16bc6788e351c0208ac3ea401b800a199c35e86650d72006c2e785af1a5633c471a8023004a377c14282311331009600286670d7a1ae40f080688047199c12f8207000a38d46ef82611c2d006e333866500e6081c00d8ccb028e026c3ea401b8036009c03980250012008a013c0090cce19941ec85d71325008e3328667004e081c2bf80750b323a3473981351bbe111c0118231007e03ac21287df0a3e205a03ac4c90cca199c01382070c8218f42d083fb0faa08c46ee86bb0cca19a43f387ea80e7006c333866500e633c42eb815707f6332c676811900e2322a039c02500e61f5411881571ba101ce012801b0afe002400286bd0d7201cc2cc8e8d1326055c1468ddf119200fc06b80751d0101ce012857f0012199c320863d0cca16842eb83d9000a1af435c8157051a23240398dd91cf200fc45580d680e701cc6f08e85007e035c03ac8af259d01ce14b87d5046237546e4817305ee0bf46e681bd1aad009600d857f0012001471a8e2d19aa16647128e3900e6343c70e82f705fa38846af82a3037a05cc0124073800a055c33386bd0d62199435c808d051a02a4013401b82ae001400d8cd51b8608d43ea4025919238a200dc0070faa08cc0ab8cca8013036400d800900e6009473e4073800a38c46ee86bd0d72232421680e9051a348c08f8102804b03640048ced000a38c400d8ddd007e39c401285350afe02c2004c00501b60024039809301da3672039c01b00e600942d6808701b2428c00480db07b202bc01f80d700ea1bcc39881891fb6369a057c18907b2365407386c880e701cc00480db0036009404380e3012602bc6e88d07007601d2057c6b9000a1af414686670cd212dc1ec8665007e035c37792e100ea3464133813f0312233c08f85151a8901d6333866500ea14d2049c01b004a001433386651c4a370c11a803f00ea2cc2039c0870cca19a423987ea8013036c04383d9003600140048425085a10e46ea8e2901ca3472004c0db003600940438073015e0f6406c80090b5a00143338669012603f485188c900a206247348dd51c520f0c01f80d707161bb4379926b0e6202ec742845b08fa038429881ad0ffe36aa049c6670cd212dc06d801b004a021c1ec80050d7a199435c828d01ee233c08f81151b86343c69d880b012604f428a41158036047c35c80050d7a0a343338665022a08146834115804a08dc00d811f0cca23e2081c66504ce2a0a07bc0e3000a06240748dd51c5234741198a290eca04fa074c6bb0cce1af4334839511ee06aa06dc01b0d76199c35e866901b633941ca88c9085a23dc0d580f6815f16b4320863d056a168405740db81d2021c06c80db0d761ac408180fd0a9611f2081c0e9010e338400d8ccb000a33541ec80250cce199465c80f7031204fc37e92c300ea407a07bcccb000a335465c82670d721af414686670cd212dc33288cf023e145465e40e9810e33841c680db0036332c0028cd500e60f640128425087232e418f86fd2586330c80f8cf50afe0ad430e4087810e009206cc0250cce19941fa8170816302bc0124073804a16b433380438c8218f43328164804b010c1fa80430cca0094238807300e207a2039c0e90085009602180e90162010c00d802507ee01ca06bc2311fad01ce1ec80051c6a377c739823101de00fc03986ed24d6407c20d8e80804b010c06c801b1bbe15fc012804d08e60c947b0884f01ad03662bf80d881b711c46e940b181b6010e00d86670cca010c2eb8ddf000a38d411886670cd20eec21c84250162349a021c6670cca175c6784025804a010c678840121c9010e01283f5008643940028e351cc60a5433386bd0d6219941c28db7004e0db412f893a8087009400d86670cca25146ef40258036010c01283f71bbd0096021802501b70fdc678402580860f6400286670d7a1ac4332803f004a389472b823101de01cc37a875f070a036c6d3402580860fdc0128e6281e308c43ea40e987ee3a4a021c01b0cce199426480f10086175c7494043800a199c33480f719aa3374670829500c20eec2168439084a339465c844d008603a413383230366331a07bc4c9000a199c33483e31c4a0eec21c8231084a02c468c40f1999637441f18ddc81cb08c40f6831e81c7001407780e51a1d036e1cf825f004d036633386650b9d0096678803f000a38d411882950d76199c35e86b10cd21ae46db81b301b2113474088c9072a10b469388f7004a077206cccf1000a38d407780f081af231449640cd800a08bc1168cd48193161464940af8cce048203ac57f0b5d01a63f982068037015c00286670d7a19a435c8207006a2c2c1e18439036d001e11b87d4800b02bc00386670cca175c003800500d2006c67886db0e4205140d48074800b01a400386670cca03242e9800510be33c2064c0c9186d01a600384c90cce199403480cd1cda0fac2eb8e72819b01a400384c90cce19941ef83e50bae3a32034c069000e132435d86670d7a1ac433286690d7243941dd8439084a03340578e731c9e0f8c74984e70a6205746db90c303b903366938d1907ca32e2064c00721c902be00380878cce19940b840758d76199c33486b919e20eec1d3824700960bca003c0070037006c044802d010a) (ReplayFast.packedGroup 6 0x36fc0f98ee10012021c1c88a44810f00246df809f16ae4d0c33586970cba0adc1c880d305923b34599405b80b6041a03ec04f0f9501e603e832a80eb16d4000404f80ea0272011c4f90011007627c81a6800b00743d8845f000a0eea00ec7b10a221804059806d00ae076c05a80a1063201e2006c5250011002e043834505c2002c00683d90046301c00e8c170ab20734610809f03a619b43fd88010ff2308c46687e30ee246e43c4851f05ae164428d834f0bea1e8c2668094803b20fc170869f16da03041d584e9024a0072011c00b00463084056800b182e0d141708c2103a61fec3fc8c230fc646e416b83ab0ee90036043800b099202340278c170ab23ef461088cd0019013e300883f068a1a7c0568c21012e013a046c00b039d00362b48bee8017002c1018077011a20fc19e8dd28017026c1d68077196e34ac300869f02de019c1d9800d017e002a04dc601107e01dc046835f068a0b843ea836901360a3405280a9075a1c82054c9c9019d02961d68cdb0e4215c4067409b813606fc3678dd28137180403b809304a211e4170808d068a0da41d987d5002a0eb42ea83590179024e1a28d0d0a550236300834505c20232043c34505c2321c60d860100ee021c046c20104a639bc65b8126810f0ecc03b8601068a1a7c04383ad059a323c62484c9079e2f7c23b8893063a45ba043cc49107e326400a8203067a31ec28c800880ef20fc170869f031a2db203ac1d30ff6027c0cd87d4806716542cd803280e71afc4e2404f8c02156c2e38c4701f2128a001c003009d01be001834280d3000c0d140578006086a02ac0031a5d00a6001802880a7000c59d404d80062c7a021c003073100d600186c48067000c32c402d853e26aa013c79115fd001600186d30692180c00281d705de02943a6805518b6082c4a140258cf21a3a004cdd31f7a31a4638802718de0024012806d002a07cc1a681d30ff246e43fd87e324262b0c5e487070bea0bb458782d905ae0064632402798de074c3fd8753013e31a43e98c60804b2b0c53281d118de31a46ff81d30ff246e43fd87e324260024176870705b22c3c1a38e3318de027c00c8210801300246378fbd0209002656181d3004a25bc00487fa804b009c0e9809f0ff6009408f81f30c6e07ac54e85f901a10096082802509b222dc1da40258066009c171802d0aca041426c8025042500ce587802703a61fec5619213033a1c1a013cac312de31841d98027020a047c1018201116e0cf2013c3b3023e07cc0e987fb2686484c17686330cba299407a8bc8804b0ed4018801f074604e412981af11120ea401940238b9a19e426f4009894a2ff2002c10d0007000c25f80090d761ac433286691ffe1faa001c6670cca008c001800502e23a4a002d0e5000700241ff80230cca3a4c33385af000600147188e930012190431e85a3001e377411987d48047008c0018c370012199c332815f0b5e393a011c009080e4392001c00900060ffc012800900461ae435e815902be054c35d86b103ba3a4c4638d72804b16b400480250cce003c0214025804600240af8035009a0094001800907fe3a4a012c0250046001433285ad00a638c46ee805704660bdc18c80271379014e01a804d8252008c00486bb0d623ffc026815311c100d601180530069015e6fe8e930c8218f43328e710b4e032201ac00902be00d2029c4bf0046002435d86b102b234c47ff804c8007002400286bd0d72014c4b5800280a7300c004400380121c84004802302b2057c26480250d761af433286690356014c00180571b2a341c6ee8193135e044a02bc0250cce19941024003800a34c469d82670005014e26486650cd2294428a8d4b0986296a013c0051cbe38c41b68db2804b008c0048027004a057c33480090cce19940ac8d4b05fe044402984ce806b05646a54025804a002435d86bd025206ac39080230012057c0138035001210140394025804e008c004802500ae01a4202840300de01ce04f8e931ce612c4089406f8d76199c35e86b10cca19a435c8d4b03ba04442de85c280d3008c004815f004a009c01a4053885e214a01ac0351b5e014a02bc1590011014e33491b4806b00241ff814e804b009c33480230cce13240298025006a3a244138c0715960e9c4678d4b025601da01ac15f001100960128008804f008c00486bb0d62057c2a540238046009c72780051c3a002433386410c7a19942d787d50b4e08cc0078dc8804f0ffc00440238046002401280090d76199c33486b900960eec1e083950e421102012c1010661008e0118e49004a132401383dd1c81009e01286670cca030a012c00907fa008c35d86b10aa1008e00483f90cce19940c3401b81de01ba004c7d5004e008c2bf801b0012001433386bd0cca1ae40128207051201a402b8ce9199e033467885d707b233c433380350cd20fec46488d719c233b46728425203e4b0c3d48933198d015e35c80050d7a199c10387f3003e0a2401a86e70cca264411b822b1bf238042eb83d90afe199c33488c911ae37c46fa80a5259e04ec3c980571a6901a601386b9000a1af4333801b004a081c3f9801f051200d437380230afe002433286691c5a33546f38991019a38d42eb83d91c4a232446b8e29014a4b3c09d87931a76015e37b8eec804f009c0f180571615009e00d87d5004b))) (q (ReplayFast.packedGroup 6 0x45144d185d122fe00f42bc8267038e0004695813101563ae453e4025803202ac04840218032081c07580ab059e436200ec02118a1006e28f8c788033000c0e58dd28027007c1dc4011804245ba004c7f303c2232a002c3bb0c06083433b8859074e004c00d8691097e00641a683490932233c00480511f7a26ec00885ab0caa3f3401c821d15f20d3c1418bab057224a41b7877f2676001200cc3bb0c06006200dc3a70776180c00986b70033007400440138cee1a3c2d086b7003a09fa008c8490776180c11084990022360c01286b70a5500461d388490776126421588cf1376180c42c85ad001201442c9828305d605fc5d5805d0f3a260a004c3c1072e0eec301867910b2158402981f100220e9c28e84990856061446781310012166400c83c5063a006c3448035002609f40cc401b8d2233140c188ca8033006436f40098cf22c4c00482f705ea043c02140098012180c23180130872006c03440158776180c436831d093210941d386790d5a1b0c28b8009086a10c4008843d00e604cc01383af0029009e1dd860300ce164c00e8854802b233c2bf936d00aa250c17081c5008606042498bab00d2118c019802b00023e5c00a90dc803700ac84184f122d9004e7de83950882037433c831d071e010c2b0802f063a05841828b1300fe0662003c31d071e3ef433c8d83018a21b435986b5000e45cc01b8477084a0cec21c801b0fea452401690e3004e0bec2ba80bf002603cc43e82c6802700a453c8012805b3e6c01d8f2e80370c740038f2f22e600dc7de847708723e6c21280c51b06006c01390e3005a452401dc23104ce062a013c19f197d006e33c88e700b63822003c31d000e00dc793831d00ca45ba003cfbd018a26ec18e8d8308ee10940138e3f1c863c9c21c842d1f2e45b401d844f000e037c22d91751356450411b829700d61dbc00d81c1036a09a43fb406b846e0a5c19a40078f5a001c8a040279f7a21b423b8425063a1acc0ef80c5004e10e42168eaf1e5201ac0378c45018e12ec3398ed506ba05443808ebb0bb23baa037c5810b0a3cc400082b5070101ae23b842d1e52037433c806b0ab600241d384530fb202e40c0406b8b4e168402dc22123a900de02d8027006e3caa02dc05b1e5d01a68bb84f1210901764af89730a3e25ea02dc02b22f9015e1e484c8809f0f2c2644047878e132201bc3dd099100ae1ef84c8804f0f94264402387c21322010c3cf0991007e26384c8803b007c240401983920aac9c0810f0d3e187c023837710dd005e02e8016802b00fc10b401385ca01ba008c6c3087a1264145400380063b12006c7210db6079a005ca77057a2d3a002c8bd12a9000e6e9807d00160eac005807d076e004c006800500fa027c33e80190baa00540018089010a356c6b28d510022219200ac00d00fa002c2ff867d003217540f283a5017e01c400983b3000a38bc04f80311686046c2508b090c9a01a473d82cf0156459c01188cc800719f43ea809f00fa0014006801903a620040a3800b0baa0e94402878526aa1fec90987510bfe143c25e80bf0992004c0c48e2f084a14c4276803703e6078417882ed025218cc00182cf01560adc8ab90f90476459c2c7806b14f605045a84013801601f41d98005001a38bc3ea865d0026074c3fd92130e3218cc34c8a811be62092009c0210d4638bc4c48fbf18450036005800500fa01b41d980710cfa308c4c48905028d002e03e801503e6001433e8be3028e00244f88c6309f602da002c09f0d2e19ac002800b001a36fc10c400d80fa0eac03e80090016001404f8b570ff64cec26483b313ba027c5b9893508a1002e002809f16ae1fec909807d0c02002c045801503e6004c34f805702de13d400e800d08a1007604f877508a1004e03e800b011600540f98005013e2d5c3fd92130d2e004c00a81f3013a203c08e400b800a002c04e801d0d4a009c015865710062c12015c09f16ae1fec69692131f620b6c4c180791251009e03e809d000a027c5ab88050f0a1fec6969213004e00ac03e804f0ec1007603e809d000a002c04f8b57100a1e143fd8d2d242619ac34b82b7003a009c284802b15ee013e1d98afc8057045c1b88b38804f248408b8954803b19ac34b809f056e2d5c3fd8d2d0cba3efc4c18929124226b4588807b11ba125c2f08328801701f4002809f16ae1fe48dc87fb0fc61a5c0278027001600747df8983021625fa00ec07d009e002c04e80050d4a00ac20b8964801b19f4053816d028d001603e804f003a016c00284c900ee002c013800d013e2d5c3fc91b90ff61f8c0978bdf02162f7203bc07d002a07cc04f809d1dc22d5c3fd92130cd61a5c00982c9056d009e03b80ac800b0074006807d003a00540f9809f00b602747708ae708ea11c4300834d000a25b41d6851116ae1fec038808705c20d9c0138095025209dc0d5408792062cf2006c00d0cb5016e043801d80fa0eac03e818900da027400483b30bfe1094288809f16ae1fec99d866b0d2e14c43ea809b011a015c04b80a1003a2dcc10a8b38803b027c5ab88050f0a20049aa801d061e17dc2948527129e0af4447835300b608ea050c00900da149452c409789921f540fb80968137132404f8b570ff64cec90987d51e6a025e4ee8a4e811b052400e8afc810f01f404e809f16ae4d0c3ea865d002a) (q (ReplayFast.packedGroup 5 0x20c64a80810b1e381a00ac0130021003e10380eb0049003629e8002801334ac68a80231196003a003c0150051000e00380030032002400292270faa3d8c3da89b48013005c00786b70d6600a400a80030012451c390800d21c20a340fc80348033001c0148015002e003c0198031000a002407f86db0e420062004c02b22e1001e0038c4500363252003c0bf230645c41e680071e7a181c183904d09763122003c0372302002400386b30039001e003801d8046003a004c0130039001e35b8d2b0042001c6908008806f16b4008402b83de00ac79640118046004200cc019093900d600c8362806700641d7400389ae000a018c0190fe900be1c38002805b00644cd40298e06000a013c4e30005008e33c8002802f19dc00140158b96000a009c5cd000500463498002801f1a44001400b863a000a002c003000a13948bd800b096245ba005c0031f7a31447138c38800f00640934005800a002c8b780070af200da003c013000e45bc000805f02aa056c390801120963fac7cc8175214a4514084804103620a4c00a800f008e015c04740158026055482590a502b63fac3908f99000a01240ec8142801f028c02780168017000c00280990025001e0018005002613740058003001e001c2e384988017000c00780070af21742002c7d50016451400881a5000a0002008c019059e097c39080271f31001600180190026001410f800b228a0ebc8b7806123ae45fc22a82cf0c020bac86f84dd1fea0a9c69586231e5614ac111912701263e6401f90a5069a00c4664829d02fe10943f290848017000c00c80150faa001410f80230022002a00ac7d521be2aec0fb8a59002a008e00187d5000a087c86f82b9044a08c40008f2b1a563ed200ac0190006001400990df0faa2aec0fb8a590c02138c61c821f188a2cfc26e84bf228a0dec1d791d712ca45fc1a6806d22de163c0bd8074800b1f5400c90df000a005479582310f71005600180190026138c26e815b0e424294065829901aa012c1d388590d8214746bb4005a1be004c12f8005228a00547cc802900463caa014c2310051005639080f11e55001600c80051f321c8407d87d5034a193c00040058006097c86f801309ba009c7958029046a06948be80010d1217442cc83bb002a180c02680048053000c00984dd077610943b740278026008e0aa815b20963fac58e90a48027000c00c80230cee135c34886b30d6e009c390800d093e000c00c802309ae009c33b86910d661adc00690df09ee45ec167819100264512006c00d040d009e8bd8f2b00b245ba011d17b22de0164795872122f6008c02c8f2b1f32217400c917d158e) (ReplayFast.packedGroup 2 0x58dd3004e00bc7158011000a001c64a8005005e004c2d680030faa2b7c6468c8118a207ec2608c2307520004022800d00c500160028003805e000a002c02f1902007c62840018faa0014016847707e2001c1c08015001e00240008011080a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37746 : (runProg 6 (evenMask 217) (s37746,get4 s37746 0) p37746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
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
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h47 h56 h64 h76 h80 h84 h90 h91 h98 h99 h107 h109 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u111 := (R u47 Z2401 47)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s37746 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,Z7163,(R u1 Z4 1)⟩,⟨Z897,(R (R (R Z5184 u56 56) u84 84) u120 120),Z897,Z897⟩,⟨Z1861,(R (R Z5767 u109 109) u127 127),Z1861,Z1861⟩,⟨(R u126 Z2816 126),Z6442,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4407 u117 117),(R Z7346 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1119,(R (R Z5309 u117 117) u127 127),Z1119,Z1119⟩,⟨(R Z2082 u120 120),(R (R (R Z5851 u56 56) u120 120) u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6666,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4928 u107 107),(R Z7592 u28 28),(R u71 Z367 71)⟩,⟨(R u91 Z1378 91),(R Z5552 u107 107),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u62 Z2362 62),Z6036,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3380,Z6804,Z3380,Z3380⟩⟩,⟨⟨(R Z647 u109 109),(R Z5050 u127 127),(R Z7764 u28 28),(R Z647 u109 109)⟩,⟨Z1654,(R Z5680 u109 109),Z1654,Z1654⟩,⟨Z2619,Z6252,Z2619,Z2619⟩,⟨Z3616,Z6957,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3931,(R Z7197 u80 80),(R u65 Z23 65)⟩,⟨(R u91 Z961 91),Z5233,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5786 u56 56) u120 120),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6498,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z290,(R (R (R Z4612 u56 56) u107 107) u120 120),(R Z7440 u80 80),Z290⟩,⟨(R u7 Z1148 7),(R (R Z5369 u90 90) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2162 u34 34),Z5874,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u62 Z3181 62),Z6714,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4976 u56 56) u120 120),(R Z7636 u99 99),(R u65 Z428 65)⟩,⟨Z1447,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1447,Z1447⟩,⟨(R u47 Z2408 47),Z6084,(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨Z3443,(R Z6832 u99 99),Z3443,Z3443⟩⟩,⟨⟨Z695,(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z7825 u99 99),Z695⟩,⟨(R u98 Z1741 98),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R Z2660 u99 99),(R (R Z6310 u28 28) u80 80),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3670,(R Z7020 u99 99),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4142 u84 84),Z7243,(R u1 Z40 1)⟩,⟨Z1032,Z5262,Z1032,Z1032⟩,⟨Z1974,(R Z5805 u107 107),Z1974,Z1974⟩,⟨(R u121 Z2951 121),(R (R Z6542 u28 28) u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4676,(R Z7491 u28 28),(R u7 Z316 7)⟩,⟨Z1203,(R (R Z5390 u90 90) u109 109),Z1203,Z1203⟩,⟨Z2243,Z5962,Z2243,Z2243⟩,⟨(R u126 Z3208 126),Z6742,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z515 u12 12),(R Z5008 u117 117),(R (R Z7690 u28 28) u99 99),(R Z515 u12 12)⟩,⟨Z1499,(R Z5623 u107 107),Z1499,Z1499⟩,⟨(R Z2480 u64 64),(R Z6132 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3506,Z6883,Z3506,Z3506⟩⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R (R Z5129 u84 84) u107 107),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨(R u98 Z1762 98),(R Z5725 u109 109),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2686,Z6356,Z2686,Z2686⟩,⟨Z3733,Z7066,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4245,Z7278,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,(R Z5287 u109 109),Z1077,Z1077⟩,⟨Z2030,(R (R (R Z5825 u56 56) u109 109) u120 120),Z2030,Z2030⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6588,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4724 u56 56) u120 120),(R Z7527 u28 28),(R u71 Z333 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5510,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u76 Z2286 76),(R Z6002 u99 99),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3322,(R Z6764 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5024 u107 107),Z7726,(R (R u76 Z593 76) u80 80)⟩,⟨(R u91 Z1584 91),(R Z5655 u109 109),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2547 121),Z6192,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3551,(R Z6902 u80 80),Z3551,Z3551⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1826,(R (R Z5750 u56 56) u120 120),Z1826,Z1826⟩,⟨Z2732,Z6398,Z2732,Z2732⟩,⟨Z3801,(R Z7121 u99 99),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3868,(R Z7173 u80 80),(R u1 Z11 1)⟩,⟨(R Z913 u84 84),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1869 u99 99),Z5772,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2837,Z6452,Z2837,Z2837⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4420 u127 127),(R Z7377 u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1126,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1126,Z1126⟩,⟨(R u57 Z2097 57),(R (R Z5859 u117 117) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3114,Z6674,Z3114,Z3114⟩⟩,⟨⟨(R u1 Z389 1),Z4935,(R Z7612 u99 99),(R u1 Z389 1)⟩,⟨(R u91 Z1386 91),(R Z5559 u109 109),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u62 Z2368 62),Z6048,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3386,(R Z6808 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z652,(R (R (R Z5055 u56 56) u120 120) u127 127),(R Z7780 u99 99),Z652⟩,⟨(R Z1658 u80 80),(R Z5689 u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2626,(R Z6268 u99 99),Z2626,Z2626⟩,⟨Z3642,Z6976,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4056,(R Z7205 u28 28),(R u65 Z27 65)⟩,⟨Z974,(R Z5243 u117 117),Z974,Z974⟩,⟨Z1928,(R (R Z5790 u107 107) u109 109),Z1928,Z1928⟩,⟨(R u57 Z2939 57),Z6510,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z295,(R Z4622 u109 109),(R (R Z7451 u28 28) u80 80),Z295⟩,⟨(R u71 Z1163 71),(R (R Z5374 u90 90) u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u98 Z2173 98),Z5899,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R u126 Z3195 126),Z6718,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z440,(R (R Z4988 u56 56) u120 120),(R Z7650 u28 28),Z440⟩,⟨Z1464,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1464,Z1464⟩,⟨(R u47 Z2417 47),Z6095,(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3456,(R Z6842 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z702 u80 80),(R (R (R Z5087 u84 84) u90 90) u127 127),(R Z7832 u99 99),(R Z702 u80 80)⟩,⟨(R u98 Z1749 98),Z5711,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R Z2664 u99 99),(R (R Z6324 u80 80) u99 99),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3691,(R Z7038 u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4158 u84 84) u109 109),(R Z7251 u28 28),(R u65 Z64 65)⟩,⟨Z1046,(R Z5267 u127 127),Z1046,Z1046⟩,⟨(R u47 (R u7 Z1986 7) 47),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨(R u121 Z2956 121),(R Z6550 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4692 u127 127),Z7500,(R u71 Z320 71)⟩,⟨Z1210,(R Z5397 u90 90),Z1210,Z1210⟩,⟨Z2248,(R Z5972 u80 80),Z2248,Z2248⟩,⟨(R u47 Z3230 47),Z6747,(R u47 Z3230 47),(R u47 Z3230 47)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R Z5012 u107 107),(R Z7695 u28 28),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u126 Z1541 126),(R Z5634 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2502 u80 80) u111 111),Z6152,(R (R Z2502 u80 80) u111 111),(R (R Z2502 u80 80) u111 111)⟩,⟨Z3519,Z6887,Z3519,Z3519⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R (R Z5140 u84 84) u109 109),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1767,(R (R (R Z5729 u56 56) u109 109) u120 120),Z1767,Z1767⟩,⟨Z2695,(R Z6362 u28 28),Z2695,Z2695⟩,⟨Z3756,(R Z7078 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z141,(R Z4264 u90 90),Z7285,Z141⟩,⟨Z1092,Z5292,Z1092,Z1092⟩,⟨(R Z2054 u56 56),(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6630 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4905 u84 84) u90 90),Z7557,(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),(R Z5517 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 Z2297 47),Z6010,(R u47 Z2297 47),(R u47 Z2297 47)⟩,⟨Z3328,Z6773,Z3328,Z3328⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5030 u109 109),(R Z7737 u28 28),(R (R u76 Z598 76) u80 80)⟩,⟨(R Z1603 u127 127),(R Z5663 u107 107),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2582,(R Z6206 u99 99),Z2582,Z2582⟩,⟨Z3568,Z6912,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5167 u84 84) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1836,(R Z5755 u107 107),Z1836,Z1836⟩,⟨Z2741,Z6408,Z2741,Z2741⟩,⟨Z3821,(R (R Z7130 u28 28) u99 99),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3876,Z7183,(R u1 Z15 1)⟩,⟨Z917,(R (R Z5204 u90 90) u117 117),Z917,Z917⟩,⟨Z1888,Z5777,Z1888,Z1888⟩,⟨Z2842,Z6472,Z2842,Z2842⟩⟩,⟨⟨Z265,(R Z4467 u127 127),Z7388,Z265⟩,⟨(R u7 Z1132 7),(R (R Z5354 u90 90) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),(R (R Z5865 u117 117) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3120,Z6688,Z3120,Z3120⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4944 u90 90) u109 109),(R Z7617 u99 99),(R u1 Z404 1)⟩,⟨(R u91 Z1390 91),(R (R Z5565 u109 109) u127 127),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u126 Z2390 126),Z6060,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3415,Z6816,Z3415,Z3415⟩⟩,⟨⟨Z657,(R (R Z5065 u84 84) u109 109),Z7787,Z657⟩,⟨(R u1 Z1677 1),Z5693,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2634,Z6288,Z2634,Z2634⟩,⟨Z3649,(R Z6985 u99 99),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4092 u109 109),(R Z7217 u28 28),(R u65 Z31 65)⟩,⟨Z982,(R Z5249 u107 107),Z982,Z982⟩,⟨(R u98 Z1955 98),(R (R (R Z5795 u107 107) u109 109) u127 127),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u57 Z2943 57),Z6518,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4633 u109 109) u117 117),(R (R Z7470 u80 80) u99 99),(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),(R Z5380 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u47 Z2194 47),(R Z5926 u99 99),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u126 Z3200 126),(R Z6724 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4998 u117 117),(R Z7669 u99 99),(R u76 Z470 76)⟩,⟨Z1475,Z5596,Z1475,Z1475⟩,⟨Z2454,Z6114,Z2454,Z2454⟩,⟨Z3472,(R Z6847 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5112 u56 56) u84 84) u120 120),Z7844,(R u7 Z710 7)⟩,⟨(R u98 Z1754 98),Z5715,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2669,(R Z6332 u80 80),Z2669,Z2669⟩,⟨Z3708,(R Z7046 u99 99),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4172 u84 84),(R Z7258 u99 99),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1051,Z5275,Z1051,Z1051⟩,⟨(R u7 Z1993 7),(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2960 121),(R Z6564 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4704,(R Z7512 u28 28),(R u71 Z325 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5406 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2256,Z5980,Z2256,Z2256⟩,⟨(R u126 Z3303 126),Z6751,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z576 76),Z5016,Z7701,(R u76 Z576 76)⟩,⟨Z1557,(R Z5646 u127 127),Z1557,Z1557⟩,⟨(R Z2506 u80 80),Z6168,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3528,(R Z6891 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R Z779 u12 12),(R Z5146 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1787,(R Z5734 u117 117),Z1787,Z1787⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6374 u99 99),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3778,(R Z7085 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4304 u56 56) u90 90) u120 120),(R (R Z7297 u28 28) u80 80),(R Z163 u12 12)⟩,⟨Z1104,(R (R Z5300 u56 56) u120 120),Z1104,Z1104⟩,⟨Z2061,(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),Z2061,Z2061⟩,⟨(R u57 Z3029 57),(R Z6638 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4913 u84 84) u109 109),Z7577,(R u7 Z341 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5534 u109 109),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u47 Z2310 47),Z6022,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3353,(R Z6789 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z615,(R (R Z5035 u109 109) u127 127),(R (R Z7750 u28 28) u99 99),Z615⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5669 u56 56) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u98 Z2589 98),Z6220,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3591,(R Z6925 u99 99),Z3591,Z3591⟩⟩,⟨⟨Z859,(R (R (R Z5171 u84 84) u109 109) u127 127),Z859,Z859⟩,⟨Z1843,(R Z5759 u107 107),Z1843,Z1843⟩,⟨Z2772,(R Z6422 u99 99),Z2772,Z2772⟩,⟨Z3833,Z7140,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R Z7190 u80 80),(R u65 Z19 65)⟩,⟨(R Z942 u27 27),Z5222,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1897,(R Z5782 u127 127),Z1897,Z1897⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6488,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z270,(R Z4594 u107 107),(R (R Z7416 u80 80) u99 99),Z270⟩,⟨(R u7 Z1141 7),(R Z5363 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2149,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2149,Z2149⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6700,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4950 u90 90),Z7626,(R u65 Z421 65)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R (R Z5574 u56 56) u120 120),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R u47 Z2402 47),(R Z6074 u99 99),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3427,Z6820,Z3427,Z3427⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z5070 u56 56) u84 84) u120 120),(R Z7819 u99 99),(R Z677 u30 30)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2646,(R Z6300 u80 80),Z2646,Z2646⟩,⟨Z3663,(R Z6996 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z35,(R Z4124 u84 84),(R Z7231 u99 99),Z35⟩,⟨(R Z992 u28 28),(R Z5257 u127 127),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u98 Z1963 98),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u57 Z2947 57),Z6530,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4644 u109 109),(R Z7479 u80 80),(R u7 Z311 7)⟩,⟨Z1182,(R (R Z5385 u90 90) u107 107),Z1182,Z1182⟩,⟨(R u47 Z2206 47),Z5954,(R u47 Z2206 47),(R u47 Z2206 47)⟩,⟨(R u126 Z3204 126),Z6737,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z481 76),(R Z5004 u109 109),Z7674,(R u76 Z481 76)⟩,⟨Z1495,(R (R Z5614 u56 56) u120 120),Z1495,Z1495⟩,⟨(R u47 Z2461 47),Z6124,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3500,(R Z6868 u99 99),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z719 7),(R Z5121 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u98 Z1758 98),(R (R Z5721 u107 107) u117 117),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2676,(R Z6344 u80 80),Z2676,Z2676⟩,⟨Z3716,(R Z7058 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4188 u84 84) u127 127),(R Z7273 u99 99),Z88⟩,⟨(R Z1073 u117 117),(R (R (R Z5282 u56 56) u107 107) u120 120),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2007 71),(R (R (R Z5820 u56 56) u109 109) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2964 121),(R Z6576 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4710 u56 56) u117 117) u120 120),Z7518,(R u71 Z329 71)⟩,⟨Z1235,(R (R Z5413 u90 90) u117 117),Z1235,Z1235⟩,⟨(R u76 Z2281 76),(R Z5990 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3318,Z6758,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z586 76),(R Z5020 u127 127),Z7718,(R u76 Z586 76)⟩,⟨Z1577,(R (R Z5650 u56 56) u120 120),Z1577,Z1577⟩,⟨(R u57 Z2518 57),Z6180,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3546,Z6896,Z3546,Z3546⟩⟩,⟨⟨Z811,(R (R (R Z5154 u56 56) u84 84) u120 120),Z811,Z811⟩,⟨Z1818,(R (R Z5740 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2722,Z6382,Z2722,Z2722⟩,⟨Z3784,(R Z7097 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4392 u109 109),Z7309,(R Z190 u84 84)⟩,⟨Z1109,Z5305,Z1109,Z1109⟩,⟨Z2078,(R (R Z5844 u56 56) u120 120),Z2078,Z2078⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6654,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4919 u84 84),Z7586,(R u71 Z361 71)⟩,⟨(R u91 Z1373 91),(R Z5541 u127 127),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u62 Z2354 62),Z6029,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3372,(R Z6796 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z623,Z5045,(R Z7757 u28 28),Z623⟩,⟨Z1641,(R (R Z5676 u107 107) u117 117),Z1641,Z1641⟩,⟨(R u98 Z2602 98),(R Z6236 u80 80),(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3611,(R (R Z6939 u80 80) u99 99),Z3611,Z3611⟩⟩,⟨⟨Z877,(R Z5176 u84 84),Z877,Z877⟩,⟨(R u98 Z1857 98),(R Z5763 u109 109),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u62 Z2789 62),Z6430,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3858,(R Z7154 u99 99),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,Z7165,(R u1 Z5 1)⟩,⟨Z909,(R (R Z5186 u84 84) u127 127),Z909,Z909⟩,⟨Z1862,Z5768,Z1862,Z1862⟩,⟨(R u126 Z2818 126),Z6444,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4408 u117 117),(R (R Z7355 u28 28) u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1123,(R (R Z5310 u56 56) u120 120),Z1123,Z1123⟩,⟨Z2083,(R Z5852 u127 127),Z2083,Z2083⟩,⟨(R (R Z3094 u28 28) u64 64),Z6669,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4929 u109 109),(R Z7593 u28 28),(R u71 Z370 71)⟩,⟨(R u91 Z1379 91),(R (R Z5555 u107 107) u117 117),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u62 Z2364 62),Z6040,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3382,Z6805,Z3382,Z3382⟩⟩,⟨⟨(R Z649 u109 109),(R (R (R Z5051 u56 56) u117 117) u120 120),(R Z7765 u28 28),(R Z649 u109 109)⟩,⟨(R Z1655 u80 80),(R (R Z5683 u109 109) u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2620,(R Z6256 u28 28),Z2620,Z2620⟩,⟨Z3618,(R Z6961 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3939 u107 107),(R Z7198 u80 80),(R u65 Z24 65)⟩,⟨(R Z966 u84 84),(R Z5238 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R (R Z5787 u56 56) u120 120) u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6500,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z291,(R Z4614 u107 107),(R (R (R Z7446 u28 28) u80 80) u99 99),Z291⟩,⟨(R u7 Z1149 7),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u98 Z2164 98),Z5886,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u62 Z3182 62),Z6715,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4981,Z7639,(R u65 Z430 65)⟩,⟨Z1458,(R Z5582 u117 117),Z1458,Z1458⟩,⟨(R u47 Z2411 47),Z6086,(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3445,Z6835,Z3445,Z3445⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z5081 u84 84) u90 90),(R Z7826 u99 99),(R Z699 u80 80)⟩,⟨(R u98 Z1743 98),(R Z5708 u107 107),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2661,(R (R Z6312 u28 28) u80 80),Z2661,Z2661⟩,⟨Z3677,Z7022,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4144 u84 84),Z7244,(R u1 Z41 1)⟩,⟨Z1038,(R Z5264 u117 117),Z1038,Z1038⟩,⟨Z1977,(R (R Z5806 u107 107) u127 127),Z1977,Z1977⟩,⟨(R u121 Z2953 121),(R (R Z6543 u28 28) u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4682 u56 56) u120 120),(R Z7494 u99 99),(R u7 Z317 7)⟩,⟨(R Z1205 u56 56),(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2244,Z5964,Z2244,Z2244⟩,⟨(R u126 Z3209 126),Z6743,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R (R Z5009 u56 56) u120 120),(R Z7691 u28 28),(R (R Z517 u12 12) u27 27)⟩,⟨(R u126 Z1530 126),(R Z5625 u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2491,Z6136,Z2491,Z2491⟩,⟨Z3509,Z6884,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 Z1763 98),(R Z5726 u109 109),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R Z2689 u56 56),Z6358,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3735,(R (R Z7072 u28 28) u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4248,Z7279,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,(R (R Z5288 u109 109) u117 117),Z1079,Z1079⟩,⟨Z2041,(R (R Z5828 u109 109) u117 117),Z2041,Z2041⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6594,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z334,(R (R (R Z4726 u56 56) u120 120) u127 127),(R Z7529 u28 28),Z334⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5511,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u76 Z2287 76),(R Z6004 u99 99),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3323,Z6765,Z3323,Z3323⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5025 u107 107) u117 117),Z7728,(R (R u76 Z594 76) u80 80)⟩,⟨(R u91 Z1585 91),Z5656,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2548 121),(R Z6194 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3563,Z6904,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1827,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1827,Z1827⟩,⟨Z2735,Z6400,Z2735,Z2735⟩,⟨Z3803,Z7122,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3873,(R Z7178 u28 28),(R u1 Z12 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5195 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1871,(R Z5773 u127 127),Z1871,Z1871⟩,⟨Z2838,(R Z6456 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4448,(R Z7378 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1127,(R Z5338 u90 90),Z1127,Z1127⟩,⟨(R u57 Z2100 57),(R (R Z5860 u56 56) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3117,Z6676,Z3117,Z3117⟩⟩,⟨⟨(R u1 Z392 1),(R Z4941 u90 90),(R Z7613 u99 99),(R u1 Z392 1)⟩,⟨(R u91 Z1387 91),(R Z5561 u109 109),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2370,Z6052,Z2370,Z2370⟩,⟨Z3388,Z6809,Z3388,Z3388⟩⟩,⟨⟨Z653,(R Z5060 u84 84),Z7782,Z653⟩,⟨Z1659,(R (R Z5690 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2630,Z6272,Z2630,Z2630⟩,⟨Z3644,Z6978,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4068,(R Z7208 u99 99),(R u65 Z28 65)⟩,⟨Z976,(R (R Z5244 u56 56) u120 120),Z976,Z976⟩,⟨(R Z1950 u34 34),(R (R (R Z5792 u107 107) u109 109) u117 117),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u57 Z2940 57),Z6512,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z296,(R Z4624 u109 109),(R (R Z7454 u80 80) u99 99),Z296⟩,⟨(R u71 Z1165 71),(R Z5375 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u98 Z2177 98),Z5902,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u126 Z3197 126),Z6719,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z459,Z4991,Z7655,Z459⟩,⟨(R Z1469 u30 30),(R Z5589 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u47 Z2423 47),Z6100,(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3469,(R Z6843 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z5107 u84 84) u109 109),Z7835,(R Z704 u80 80)⟩,⟨(R u98 Z1750 98),Z5712,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R Z2665 u99 99),(R Z6326 u80 80),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3692,Z7039,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4162 u84 84),(R Z7252 u28 28),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1047,(R Z5269 u109 109),Z1047,Z1047⟩,⟨(R u7 Z1987 7),(R (R Z5812 u107 107) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),(R Z6552 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4698 u56 56) u120 120),Z7501,(R u71 Z321 71)⟩,⟨Z1222,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1222,Z1222⟩,⟨Z2250,Z5974,Z2250,Z2250⟩,⟨(R u47 Z3231 47),Z6748,(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z5013 u109 109),(R Z7696 u28 28),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u126 Z1542 126),Z5636,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2503 u80 80) u111 111),Z6154,(R (R Z2503 u80 80) u111 111),(R (R Z2503 u80 80) u111 111)⟩,⟨Z3521,Z6888,Z3521,Z3521⟩⟩,⟨⟨Z761,(R Z5141 u84 84),Z761,Z761⟩,⟨Z1770,(R Z5730 u109 109),Z1770,Z1770⟩,⟨Z2700,(R Z6364 u28 28),Z2700,Z2700⟩,⟨Z3762,(R Z7080 u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z157,(R Z4292 u90 90),Z7288,Z157⟩,⟨(R Z1098 u30 30),(R Z5294 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2055 u56 56),(R (R Z5833 u109 109) u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3019 57),(R Z6632 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4910 u84 84),Z7566,(R u7 Z338 7)⟩,⟨Z1296,(R (R Z5518 u56 56) u120 120),Z1296,Z1296⟩,⟨(R u47 Z2299 47),Z6012,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3341,(R (R Z6783 u28 28) u80 80),Z3341,Z3341⟩⟩,⟨⟨Z599,(R Z5031 u109 109),(R Z7739 u28 28),Z599⟩,⟨Z1606,(R Z5664 u109 109),Z1606,Z1606⟩,⟨(R Z2584 u34 34),(R Z6208 u99 99),(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3569,Z6913,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1837,(R Z5756 u107 107),Z1837,Z1837⟩,⟨Z2743,(R Z6410 u28 28),Z2743,Z2743⟩,⟨Z3823,(R Z7132 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3877,Z7186,(R u1 Z16 1)⟩,⟨(R Z938 u27 27),(R (R (R Z5205 u56 56) u90 90) u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1893,(R Z5778 u127 127),Z1893,Z1893⟩,⟨(R Z2848 u56 56),Z6476,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z267,(R (R Z4502 u56 56) u120 120),Z7393,Z267⟩,⟨(R u7 Z1135 7),(R Z5356 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R Z5866 u56 56) u120 120),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3121,Z6694,Z3121,Z3121⟩⟩,⟨⟨(R u1 Z405 1),(R Z4945 u90 90),Z7622,(R u1 Z405 1)⟩,⟨(R u91 Z1391 91),(R Z5568 u117 117),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u126 Z2391 126),(R Z6062 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3422,Z6817,Z3422,Z3422⟩⟩,⟨⟨Z663,(R Z5066 u84 84),Z7790,Z663⟩,⟨(R u1 Z1678 1),(R (R Z5695 u56 56) u120 120),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2640,Z6292,Z2640,Z2640⟩,⟨Z3651,Z6988,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4094,(R Z7220 u99 99),(R u65 Z32 65)⟩,⟨Z983,Z5251,Z983,Z983⟩,⟨(R u98 Z1957 98),(R Z5796 u107 107),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u57 Z2944 57),Z6520,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4636 u109 109) u117 117),(R (R Z7472 u80 80) u99 99),(R u7 Z305 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u47 Z2196 47),Z5930,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u126 Z3201 126),Z6731,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z473,(R (R Z4999 u56 56) u120 120),(R Z7671 u99 99),Z473⟩,⟨Z1476,(R (R Z5605 u56 56) u120 120),Z1476,Z1476⟩,⟨(R u47 Z2456 47),Z6116,(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨Z3475,(R Z6864 u99 99),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z713 7),(R Z5113 u84 84),Z7848,(R u7 Z713 7)⟩,⟨(R u98 Z1755 98),(R Z5716 u127 127),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2670,(R Z6334 u80 80),Z2670,Z2670⟩,⟨Z3710,Z7048,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4178 u56 56) u84 84) u120 120),Z7260,(R u65 Z69 65)⟩,⟨Z1054,(R (R Z5277 u107 107) u109 109),Z1054,Z1054⟩,⟨(R u47 (R u7 Z1995 7) 47),(R (R Z5816 u107 107) u127 127),(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨(R u121 Z2961 121),(R Z6566 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4706 u127 127),Z7513,(R u71 Z326 71)⟩,⟨(R Z1232 u120 120),(R (R Z5407 u90 90) u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2259,Z5984,Z2259,Z2259⟩,⟨(R u126 Z3306 126),Z6753,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z580 76),(R Z5017 u117 117),(R Z7713 u99 99),(R u76 Z580 76)⟩,⟨Z1562,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1562,Z1562⟩,⟨Z2507,Z6172,Z2507,Z2507⟩,⟨Z3531,Z6892,Z3531,Z3531⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5148 u84 84) u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1788,(R (R Z5735 u56 56) u120 120),Z1788,Z1788⟩,⟨(R Z2716 u84 84),(R Z6376 u99 99),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3780,(R Z7088 u99 99),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4312 u90 90) u127 127),(R Z7298 u80 80),Z164⟩,⟨Z1105,Z5301,Z1105,Z1105⟩,⟨Z2067,(R (R Z5837 u109 109) u127 127),Z2067,Z2067⟩,⟨(R u57 Z3030 57),(R Z6646 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4914 u84 84),(R Z7578 u28 28),(R u7 Z342 7)⟩,⟨(R u91 Z1368 91),Z5535,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2320,Z6024,Z2320,Z2320⟩,⟨Z3355,Z6793,Z3355,Z3355⟩⟩,⟨⟨Z618,Z5036,(R (R Z7752 u28 28) u99 99),Z618⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5670,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u98 Z2592 98),Z6226,(R u98 Z2592 98),(R u98 Z2592 98)⟩,⟨Z3593,Z6927,Z3593,Z3593⟩⟩,⟨⟨Z864,(R Z5172 u84 84),Z864,Z864⟩,⟨(R Z1844 u34 34),(R (R Z5760 u107 107) u127 127),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u62 Z2777 62),(R Z6424 u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3835,Z7143,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R Z7191 u80 80),(R u65 Z20 65)⟩,⟨(R Z943 u27 27),(R Z5227 u109 109),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1919 u109 109),(R (R (R Z5783 u56 56) u117 117) u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6492,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z271,(R Z4595 u107 107),(R (R Z7427 u80 80) u99 99),Z271⟩,⟨(R u7 Z1143 7),(R (R Z5364 u90 90) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2157 u34 34),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6710,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4968,Z7628,(R u65 Z422 65)⟩,⟨(R u91 Z1427 91),(R Z5577 u117 117),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u47 Z2404 47),(R Z6076 u99 99),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3428,(R Z6822 u99 99),Z3428,Z3428⟩⟩,⟨⟨Z683,(R Z5071 u84 84),(R Z7821 u99 99),Z683⟩,⟨(R u65 Z1703 65),(R Z5703 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2648,(R Z6304 u80 80),Z2648,Z2648⟩,⟨Z3665,(R Z6999 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4128 u84 84) u90 90),Z7233,(R u1 Z36 1)⟩,⟨(R Z996 u28 28),Z5258,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1966,(R Z5800 u107 107),Z1966,Z1966⟩,⟨(R u57 Z2948 57),Z6532,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4646 u109 109) u127 127),(R Z7484 u80 80),(R u7 Z312 7)⟩,⟨Z1187,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z1187,Z1187⟩,⟨(R u47 Z2207 47),Z5956,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u126 Z3205 126),(R Z6738 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z491 u90 90),Z5005,Z7676,(R Z491 u90 90)⟩,⟨Z1496,(R Z5618 u107 107),Z1496,Z1496⟩,⟨(R u47 Z2463 47),Z6126,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3501,Z6874,Z3501,Z3501⟩⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨(R u98 Z1759 98),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2680,(R Z6348 u80 80),Z2680,Z2680⟩,⟨Z3725,(R Z7061 u99 99),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4232,(R Z7274 u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1074 u117 117),(R Z5283 u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2013 71),(R Z5821 u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2965,Z6580,Z2965,Z2965⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4712 u56 56) u117 117) u120 120),Z7520,(R u71 Z330 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2283 76),(R Z5992 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3319,Z6759,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5021 u107 107) u109 109),Z7721,(R u76 Z587 76)⟩,⟨(R Z1578 u27 27),(R (R (R Z5651 u56 56) u120 120) u127 127),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u121 Z2535 121),Z6184,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3547,Z6897,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z814 1),(R Z5155 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1823,(R Z5742 u127 127),Z1823,Z1823⟩,⟨Z2723,Z6384,Z2723,Z2723⟩,⟨Z3789,(R Z7100 u99 99),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z194,Z4393,(R Z7322 u28 28),Z194⟩,⟨Z1114,(R Z5306 u127 127),Z1114,Z1114⟩,⟨(R Z2079 u120 120),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6656,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4921 u90 90),(R Z7588 u28 28),(R u71 Z363 71)⟩,⟨(R u91 Z1374 91),(R Z5547 u117 117),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u62 Z2356 62),Z6030,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3373,Z6797,Z3373,Z3373⟩⟩,⟨⟨Z625,(R Z5046 u127 127),(R Z7759 u28 28),Z625⟩,⟨Z1643,(R (R (R Z5677 u56 56) u107 107) u120 120),Z1643,Z1643⟩,⟨(R u98 Z2605 98),Z6240,(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3613,(R Z6942 u80 80),Z3613,Z3613⟩⟩,⟨⟨Z879,(R (R (R Z5180 u56 56) u84 84) u120 120),Z879,Z879⟩,⟨(R u98 Z1858 98),(R (R Z5764 u109 109) u117 117),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u62 Z2790 62),Z6432,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3859,(R Z7156 u99 99),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,Z7166,(R u1 Z6 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1863,Z5769,Z1863,Z1863⟩,⟨Z2825,Z6446,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4412 u56 56) u120 120),(R Z7357 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1124,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1124,Z1124⟩,⟨(R u57 Z2086 57),(R (R Z5854 u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6670,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z386 u80 80),Z4931,(R Z7595 u28 28),(R Z386 u80 80)⟩,⟨(R u91 Z1381 91),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u62 Z2365 62),(R Z6044 u80 80),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3384,Z6806,Z3384,Z3384⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z5053 u117 117) u127 127),(R Z7768 u28 28),(R Z650 u109 109)⟩,⟨(R Z1656 u80 80),(R (R (R Z5684 u56 56) u109 109) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2623,Z6260,Z2623,Z2623⟩,⟨Z3619,(R Z6964 u99 99),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3947,(R Z7200 u80 80),(R u65 Z25 65)⟩,⟨Z971,(R Z5239 u109 109),Z971,Z971⟩,⟨Z1924,(R Z5788 u127 127),Z1924,Z1924⟩,⟨(R u57 Z2933 57),(R Z6506 u99 99),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z293,(R (R Z4618 u107 107) u127 127),(R (R Z7448 u28 28) u80 80),Z293⟩,⟨(R u71 Z1158 71),(R Z5371 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u98 Z2167 98),Z5890,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u62 Z3191 62),(R Z6716 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4983 u109 109),Z7641,(R u65 Z431 65)⟩,⟨Z1459,(R (R Z5583 u117 117) u127 127),Z1459,Z1459⟩,⟨(R u47 Z2413 47),Z6088,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3446,Z6837,Z3446,Z3446⟩⟩,⟨⟨(R Z700 u80 80),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R Z7828 u99 99),(R Z700 u80 80)⟩,⟨(R u98 Z1744 98),(R Z5709 u109 109),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R Z2662 u99 99),(R Z6316 u80 80),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3689,Z7027,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4146 u84 84),Z7246,(R u65 Z62 65)⟩,⟨Z1041,(R (R Z5265 u56 56) u120 120),Z1041,Z1041⟩,⟨(R u7 Z1981 7),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2954 121),(R (R Z6544 u28 28) u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4684 u56 56) u120 120),Z7497,(R u71 Z318 71)⟩,⟨(R Z1206 u56 56),(R (R Z5395 u90 90) u109 109),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2245,Z5968,Z2245,Z2245⟩,⟨(R u126 Z3210 126),Z6744,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z5010,(R Z7692 u28 28),(R (R Z518 u12 12) u27 27)⟩,⟨(R u126 Z1535 126),(R (R Z5628 u109 109) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2497,(R Z6142 u99 99),Z2497,Z2497⟩,⟨Z3512,Z6885,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z745 71),(R Z5138 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 Z1764 98),(R Z5727 u109 109),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨Z2690,Z6359,Z2690,Z2690⟩,⟨Z3742,(R (R Z7075 u80 80) u99 99),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4252 u127 127),Z7281,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R (R (R Z5289 u56 56) u109 109) u120 120),Z1082,Z1082⟩,⟨Z2052,(R (R (R Z5829 u56 56) u109 109) u120 120),Z2052,Z2052⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6596,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4727 u56 56) u120 120) u127 127),(R Z7547 u99 99),(R u7 Z335 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5512 u107 107),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u76 Z2288 76),Z6006,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3324,(R Z6769 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R (R Z5026 u56 56) u107 107) u120 120),Z7729,(R (R u76 Z595 76) u80 80)⟩,⟨(R u91 Z1590 91),(R Z5659 u117 117),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2560,(R Z6196 u28 28),Z2560,Z2560⟩,⟨Z3564,Z6906,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1828,(R (R Z5753 u107 107) u109 109),Z1828,Z1828⟩,⟨Z2738,Z6404,Z2738,Z2738⟩,⟨Z3806,Z7123,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3874,Z7179,(R u1 Z13 1)⟩,⟨(R Z915 u90 90),(R Z5197 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1879,(R Z5775 u117 117),Z1879,Z1879⟩,⟨Z2839,Z6460,Z2839,Z2839⟩⟩,⟨⟨Z247,Z4452,(R Z7381 u99 99),Z247⟩,⟨Z1128,(R Z5346 u90 90),Z1128,Z1128⟩,⟨(R u57 Z2102 57),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3118,Z6682,Z3118,Z3118⟩⟩,⟨⟨(R u1 Z398 1),(R Z4942 u90 90),(R Z7614 u99 99),(R u1 Z398 1)⟩,⟨(R u91 Z1388 91),(R (R Z5562 u109 109) u117 117),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u126 Z2386 126),Z6056,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3390,(R Z6811 u99 99),Z3390,Z3390⟩⟩,⟨⟨Z654,(R Z5063 u84 84),Z7783,Z654⟩,⟨(R u1 Z1672 1),Z5691,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2631,Z6276,Z2631,Z2631⟩,⟨Z3645,Z6980,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4082,Z7210,(R u65 Z29 65)⟩,⟨Z977,(R Z5246 u127 127),Z977,Z977⟩,⟨(R u98 Z1951 98),(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u57 Z2941 57),Z6514,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z297,(R Z4631 u109 109),(R Z7457 u80 80),Z297⟩,⟨(R u71 Z1167 71),(R Z5377 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u98 Z2180 98),Z5906,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u126 Z3198 126),Z6720,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4993 u107 107),Z7656,(R Z462 u12 12)⟩,⟨(R Z1470 u30 30),Z5591,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u47 Z2425 47),Z6108,(R u47 Z2425 47),(R u47 Z2425 47)⟩,⟨Z3470,(R Z6844 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z705,(R Z5110 u84 84),Z7838,Z705⟩,⟨(R u98 Z1752 98),(R Z5713 u117 117),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2666,(R Z6328 u80 80),Z2666,Z2666⟩,⟨Z3694,Z7040,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4168 u84 84),(R Z7253 u28 28),(R u65 Z66 65)⟩,⟨Z1049,(R Z5273 u117 117),Z1049,Z1049⟩,⟨(R u7 Z1990 7),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2958 121),(R Z6554 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4699 u56 56) u120 120),Z7508,(R u71 Z322 71)⟩,⟨(R Z1229 u84 84),(R Z5401 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2253,Z5976,Z2253,Z2253⟩,⟨(R Z3233 u64 64),(R Z6749 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u76 Z574 76),Z5014,(R Z7698 u99 99),(R u76 Z574 76)⟩,⟨(R u126 Z1546 126),(R (R Z5640 u56 56) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2504 u80 80) u111 111),Z6162,(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩,⟨Z3522,Z6889,Z3522,Z3522⟩⟩,⟨⟨Z773,(R (R Z5144 u84 84) u117 117),Z773,Z773⟩,⟨Z1771,(R (R Z5731 u109 109) u127 127),Z1771,Z1771⟩,⟨Z2706,Z6366,Z2706,Z2706⟩,⟨Z3763,Z7082,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z160,(R Z4296 u90 90),Z7289,Z160⟩,⟨(R Z1102 u30 30),(R (R Z5295 u56 56) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2056 u56 56),(R (R (R Z5834 u109 109) u117 117) u127 127),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3020 57),(R Z6634 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4911 u84 84),(R Z7568 u28 28),(R u7 Z339 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5524 u109 109),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u47 Z2306 47),Z6014,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3351,(R (R Z6786 u80 80) u99 99),Z3351,Z3351⟩⟩,⟨⟨Z605,(R (R Z5032 u109 109) u117 117),(R (R Z7748 u28 28) u99 99),Z605⟩,⟨Z1614,Z5665,Z1614,Z1614⟩,⟨(R Z2585 u34 34),Z6212,(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3570,Z6915,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1838,(R (R Z5757 u107 107) u117 117),Z1838,Z1838⟩,⟨Z2744,(R Z6412 u28 28),Z2744,Z2744⟩,⟨Z3824,(R Z7135 u28 28),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3878,(R Z7188 u80 80),(R u1 Z17 1)⟩,⟨Z940,(R Z5206 u90 90),Z940,Z940⟩,⟨Z1894,(R Z5779 u117 117),Z1894,Z1894⟩,⟨(R Z2849 u56 56),Z6480,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z268,(R Z4554 u107 107),(R (R Z7404 u80 80) u99 99),Z268⟩,⟨(R u7 Z1137 7),(R (R Z5359 u90 90) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2136,Z2136⟩,⟨Z3124,Z6695,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z415 65),(R Z4946 u90 90),Z7623,(R u65 Z415 65)⟩,⟨(R u91 Z1392 91),(R (R Z5569 u56 56) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u126 Z2393 126),(R Z6064 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3424,Z6818,Z3424,Z3424⟩⟩,⟨⟨Z665,(R Z5068 u84 84),Z7792,Z665⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5696,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2643,(R Z6294 u80 80),Z2643,Z2643⟩,⟨Z3656,Z6990,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4110 u56 56) u120 120),Z7222,(R u65 Z33 65)⟩,⟨Z986,(R (R Z5255 u56 56) u120 120),Z986,Z986⟩,⟨(R u98 Z1961 98),(R Z5797 u107 107),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u57 Z2945 57),Z6526,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4639 u56 56) u109 109) u120 120),(R Z7474 u80 80),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),(R (R Z5383 u90 90) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2198,Z5934,Z2198,Z2198⟩,⟨(R u126 Z3202 126),(R Z6733 u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z477 76),Z5002,(R Z7672 u99 99),(R u76 Z477 76)⟩,⟨Z1481,(R Z5609 u109 109),Z1481,Z1481⟩,⟨(R u47 Z2458 47),Z6118,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3489,(R Z6865 u99 99),Z3489,Z3489⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R (R Z5114 u84 84) u127 127),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨(R u98 Z1756 98),(R (R Z5717 u107 107) u109 109),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2674,(R Z6336 u80 80),Z2674,Z2674⟩,⟨Z3713,Z7049,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R (R Z4180 u56 56) u84 84) u120 120),Z7261,(R u98 (R u65 Z70 65) 98)⟩,⟨Z1070,(R Z5278 u107 107),Z1070,Z1070⟩,⟨(R u7 Z1996 7),(R Z5817 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),(R Z6568 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4707 u127 127),(R Z7515 u99 99),(R u71 Z327 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5411 u90 90) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2264 u12 12),Z5986,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6754 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5018 u56 56) u120 120),(R Z7714 u99 99),(R u76 Z581 76)⟩,⟨Z1568,(R Z5648 u117 117),Z1568,Z1568⟩,⟨(R u57 Z2509 57),(R Z6176 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3534,(R Z6894 u99 99),Z3534,Z3534⟩⟩,⟨⟨Z782,(R (R Z5149 u84 84) u109 109),Z782,Z782⟩,⟨Z1790,Z5736,Z1790,Z1790⟩,⟨(R (R Z2717 u84 84) u120 120),Z6378,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3782,Z7090,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4380,(R (R Z7300 u80 80) u99 99),(R Z166 u12 12)⟩,⟨Z1107,(R Z5302 u127 127),Z1107,Z1107⟩,⟨Z2074,Z5841,Z2074,Z2074⟩,⟨(R u57 Z3032 57),(R Z6650 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4915 u84 84),(R Z7581 u99 99),(R u7 Z343 7)⟩,⟨(R u91 Z1369 91),(R Z5538 u117 117),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2348,Z6026,Z2348,Z2348⟩,⟨Z3357,Z6794,Z3357,Z3357⟩⟩,⟨⟨Z620,(R (R Z5039 u56 56) u120 120),(R (R Z7753 u28 28) u99 99),Z620⟩,⟨Z1634,(R (R Z5672 u107 107) u109 109),Z1634,Z1634⟩,⟨(R u98 Z2596 98),Z6228,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3609,Z6928,Z3609,Z3609⟩⟩,⟨⟨Z866,(R Z5173 u84 84),Z866,Z866⟩,⟨(R u98 Z1855 98),(R Z5761 u109 109),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u62 Z2780 62),Z6426,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3839,(R Z7152 u99 99),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R Z7193 u80 80),(R u65 Z21 65)⟩,⟨(R u91 Z954 91),(R Z5231 u117 117),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1920 u117 117),(R Z5784 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6494 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z287,(R (R (R Z4610 u56 56) u107 107) u120 120),(R Z7430 u80 80),Z287⟩,⟨(R u7 Z1145 7),(R (R Z5365 u90 90) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2159,(R (R Z5871 u117 117) u127 127),Z2159,Z2159⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6712,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4971 u109 109),Z7632,(R u65 Z424 65)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R (R Z5578 u56 56) u120 120),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R u47 Z2406 47),Z6078,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3430,Z6828,Z3430,Z3430⟩⟩,⟨⟨Z684,(R (R Z5072 u84 84) u127 127),(R Z7822 u99 99),Z684⟩,⟨(R u65 Z1704 65),(R (R Z5704 u117 117) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,(R Z6306 u80 80),Z2652,Z2652⟩,⟨Z3666,Z7004,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4136 u84 84),Z7236,(R u1 Z37 1)⟩,⟨Z1023,(R Z5260 u109 109),Z1023,Z1023⟩,⟨(R u98 Z1968 98),(R (R Z5801 u107 107) u127 127),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u121 Z2949 121),(R Z6536 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4648 u109 109) u127 127),(R Z7485 u80 80),(R u7 Z314 7)⟩,⟨Z1193,(R (R Z5388 u90 90) u107 107),Z1193,Z1193⟩,⟨Z2213,Z5958,Z2213,Z2213⟩,⟨(R u126 Z3206 126),Z6739,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z493,Z5006,Z7683,Z493⟩,⟨Z1497,(R (R Z5621 u107 107) u117 117),Z1497,Z1497⟩,⟨Z2465,Z6128,Z2465,Z2465⟩,⟨Z3503,Z6876,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z722 7),(R Z5125 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 Z1760 98),(R Z5723 u107 107),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2681,Z6350,Z2681,Z2681⟩,⟨Z3727,Z7063,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4236,(R Z7276 u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1075 u117 117),(R (R Z5284 u107 107) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2019 71),(R (R Z5822 u109 109) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6584,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4718 u117 117) u127 127),(R (R Z7524 u28 28) u99 99),(R u71 Z331 71)⟩,⟨(R u57 Z1244 57),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u76 Z2284 76),Z5994,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3320,Z6760,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z588 76),(R Z5022 u107 107),Z7723,(R u76 Z588 76)⟩,⟨(R Z1579 u27 27),Z5653,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u121 Z2541 121),Z6188,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3548,Z6899,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5158 u84 84) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1824,(R (R Z5744 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2729,Z6386,Z2729,Z2729⟩,⟨Z3795,Z7102,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4400,(R Z7325 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1116,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1116,Z1116⟩,⟨(R Z2080 u120 120),(R (R Z5849 u117 117) u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3071,Z6658,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z364 71),Z4926,(R (R Z7590 u28 28) u99 99),(R u71 Z364 71)⟩,⟨(R u91 Z1375 91),(R (R Z5548 u56 56) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u62 Z2358 62),Z6031,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3375,(R Z6799 u99 99),Z3375,Z3375⟩⟩,⟨⟨Z631,(R Z5047 u117 117),(R Z7761 u28 28),Z631⟩,⟨Z1650,(R Z5678 u107 107),Z1650,Z1650⟩,⟨Z2608,Z6244,Z2608,Z2608⟩,⟨Z3614,Z6948,Z3614,Z3614⟩⟩,⟨⟨Z882,(R Z5181 u84 84),Z882,Z882⟩,⟨(R u98 Z1859 98),(R (R (R Z5765 u56 56) u109 109) u120 120),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u62 Z2792 62),Z6434,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3860,Z7158,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,Z7168,(R u1 Z7 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5190 u56 56) u84 84) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1864,(R (R Z5771 u56 56) u120 120),Z1864,Z1864⟩,⟨Z2836,Z6448,Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4418 u127 127),(R Z7360 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1125,(R (R Z5336 u90 90) u117 117),Z1125,Z1125⟩,⟨(R u57 Z2089 57),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3105,Z6672,Z3105,Z3105⟩⟩,⟨⟨Z387,(R (R Z4934 u56 56) u120 120),(R Z7596 u28 28),Z387⟩,⟨(R u91 Z1384 91),(R (R Z5558 u107 107) u127 127),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u62 Z2367 62),Z6046,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3385,Z6807,Z3385,Z3385⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z5054 u56 56) u120 120),(R Z7777 u99 99),(R Z651 u109 109)⟩,⟨(R Z1657 u80 80),(R (R Z5686 u109 109) u127 127),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2625,(R Z6266 u99 99),Z2625,Z2625⟩,⟨Z3620,Z6965,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3963 u56 56) u120 120),Z7204,(R u65 Z26 65)⟩,⟨Z973,Z5241,Z973,Z973⟩,⟨Z1926,(R (R Z5789 u107 107) u109 109),Z1926,Z1926⟩,⟨(R u57 Z2938 57),(R Z6508 u99 99),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z294,(R (R Z4619 u107 107) u127 127),(R (R Z7449 u28 28) u80 80),Z294⟩,⟨(R u71 Z1161 71),(R (R Z5373 u90 90) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u98 Z2171 98),Z5898,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6717,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z436,(R Z4987 u117 117),(R Z7647 u28 28),Z436⟩,⟨Z1461,(R (R Z5584 u56 56) u120 120),Z1461,Z1461⟩,⟨(R u47 Z2415 47),Z6094,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3454,(R (R Z6841 u28 28) u99 99),Z3454,Z3454⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z5086 u84 84) u90 90),(R Z7829 u99 99),(R Z701 u80 80)⟩,⟨(R u98 Z1746 98),Z5710,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R Z2663 u99 99),(R (R Z6322 u80 80) u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3690,Z7032,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4154 u84 84) u107 107),(R (R Z7250 u28 28) u99 99),(R u65 Z63 65)⟩,⟨Z1044,Z5266,Z1044,Z1044⟩,⟨(R u7 Z1984 7),(R (R Z5810 u107 107) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),(R Z6548 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4688,Z7499,(R u71 Z319 71)⟩,⟨(R Z1207 u56 56),(R (R (R Z5396 u90 90) u109 109) u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2247,(R Z5970 u80 80),Z2247,Z2247⟩,⟨(R u47 Z3228 47),Z6746,(R u47 Z3228 47),(R u47 Z3228 47)⟩⟩,⟨⟨(R Z519 u27 27),(R Z5011 u127 127),(R Z7693 u28 28),(R Z519 u27 27)⟩,⟨(R u126 Z1536 126),(R (R Z5631 u109 109) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2501 u111 111),Z6148,(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3517,(R Z6886 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5139 u84 84) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1766,(R (R Z5728 u109 109) u117 117),Z1766,Z1766⟩,⟨Z2694,Z6360,Z2694,Z2694⟩,⟨Z3754,(R Z7077 u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4260 u90 90),Z7283,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,(R Z5290 u109 109),Z1088,Z1088⟩,⟨(R Z2053 u56 56),(R (R Z5831 u109 109) u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6600,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4904 u84 84),(R Z7548 u99 99),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),(R Z5513 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2289 u107 107),Z6008,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3326,(R Z6772 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5027 u107 107),Z7732,(R (R u76 Z597 76) u80 80)⟩,⟨(R u91 Z1591 91),(R (R Z5660 u56 56) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2581 u34 34),Z6200,(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3566,Z6911,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5165 u84 84) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1835,(R Z5754 u107 107),Z1835,Z1835⟩,⟨Z2740,Z6406,Z2740,Z2740⟩,⟨Z3818,Z7126,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3875,(R Z7181 u99 99),(R u1 Z14 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5201 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1885,(R (R Z5776 u56 56) u120 120),Z1885,Z1885⟩,⟨Z2840,(R Z6468 u99 99),Z2840,Z2840⟩⟩,⟨⟨Z262,(R Z4455 u117 117),Z7383,Z262⟩,⟨Z1129,(R (R Z5348 u90 90) u117 117),Z1129,Z1129⟩,⟨(R u121 Z2117 121),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3119,Z6684,Z3119,Z3119⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4943 u90 90) u107 107),(R Z7616 u99 99),(R u1 Z401 1)⟩,⟨(R u91 Z1389 91),(R (R (R Z5563 u56 56) u109 109) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u126 Z2388 126),Z6058,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3413,Z6814,Z3413,Z3413⟩⟩,⟨⟨Z656,(R (R Z5064 u84 84) u107 107),Z7785,Z656⟩,⟨(R u1 Z1674 1),(R Z5692 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2632,Z6280,Z2632,Z2632⟩,⟨Z3647,(R Z6982 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4086 u107 107),Z7211,(R u65 Z30 65)⟩,⟨Z980,Z5248,Z980,Z980⟩,⟨Z1954,(R (R Z5794 u107 107) u109 109),Z1954,Z1954⟩,⟨(R u57 Z2942 57),Z6516,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z298,(R Z4632 u109 109),(R (R Z7469 u80 80) u99 99),Z298⟩,⟨(R u71 Z1169 71),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2185,Z5918,Z2185,Z2185⟩,⟨(R u126 Z3199 126),(R Z6721 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4994 u109 109),(R Z7668 u99 99),(R u76 Z467 76)⟩,⟨(R Z1472 u30 30),(R Z5594 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u47 Z2427 47),(R Z6112 u80 80),(R u47 Z2427 47),(R u47 Z2427 47)⟩,⟨Z3471,(R Z6846 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5111 u84 84) u117 117),Z7839,(R u7 Z707 7)⟩,⟨(R u98 Z1753 98),(R (R Z5714 u56 56) u120 120),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2668,(R Z6330 u80 80),Z2668,Z2668⟩,⟨Z3696,Z7042,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4171 u84 84),(R Z7255 u28 28),(R u65 Z67 65)⟩,⟨Z1050,(R (R Z5274 u56 56) u120 120),Z1050,Z1050⟩,⟨(R u47 (R u7 Z1992 7) 47),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨(R u121 Z2959 121),(R Z6562 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4700 u56 56) u120 120),Z7510,(R u71 Z324 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5405 u56 56) u90 90) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2254,Z5978,Z2254,Z2254⟩,⟨(R u126 Z3302 126),Z6750,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z575 76),Z5015,Z7700,(R u76 Z575 76)⟩,⟨Z1553,(R (R Z5644 u56 56) u120 120),Z1553,Z1553⟩,⟨(R (R Z2505 u80 80) u111 111),Z6164,(R (R Z2505 u80 80) u111 111),(R (R Z2505 u80 80) u111 111)⟩,⟨Z3524,Z6890,Z3524,Z3524⟩⟩,⟨⟨Z774,(R (R (R Z5145 u56 56) u84 84) u120 120),Z774,Z774⟩,⟨Z1773,Z5732,Z1773,Z1773⟩,⟨(R (R Z2714 u84 84) u120 120),Z6368,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3776,Z7084,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4302 u56 56) u90 90) u120 120),Z7292,(R Z162 u12 12)⟩,⟨Z1103,(R Z5299 u117 117),Z1103,Z1103⟩,⟨Z2058,(R (R (R Z5835 u56 56) u109 109) u120 120),Z2058,Z2058⟩,⟨(R u57 Z3021 57),(R Z6636 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4912 u84 84) u107 107),(R Z7571 u99 99),(R u7 Z340 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5528 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u47 Z2308 47),Z6016,(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3352,(R Z6788 u80 80),Z3352,Z3352⟩⟩,⟨⟨Z609,(R (R (R Z5033 u56 56) u109 109) u120 120),(R (R Z7749 u28 28) u99 99),Z609⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5668 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2586 u34 34),Z6216,(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3589,(R Z6922 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5170 u84 84) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1839 u34 34),(R (R (R Z5758 u56 56) u107 107) u120 120),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2745,Z6416,Z2745,Z2745⟩,⟨Z3830,(R Z7138 u99 99),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R Z7189 u80 80),(R u1 Z18 1)⟩,⟨(R Z941 u27 27),(R (R Z5207 u90 90) u127 127),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1895,(R (R Z5780 u56 56) u120 120),Z1895,Z1895⟩,⟨(R Z2850 u56 56),Z6486,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z269,(R (R Z4590 u107 107) u109 109),(R (R Z7413 u28 28) u80 80),Z269⟩,⟨(R u7 Z1139 7),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2143,(R Z5868 u127 127),Z2143,Z2143⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6696,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4948 u90 90) u117 117),Z7625,(R u65 Z418 65)⟩,⟨(R u91 Z1393 91),(R Z5571 u127 127),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u126 Z2394 126),Z6068,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3425,(R Z6819 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z5069 u84 84) u117 117),Z7793,(R Z675 u30 30)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5699 u56 56) u120 120),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2644,(R Z6296 u80 80),Z2644,Z2644⟩,⟨Z3661,(R (R Z6994 u28 28) u99 99),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4114,Z7223,(R u65 Z34 65)⟩,⟨Z989,Z5256,Z989,Z989⟩,⟨(R u98 Z1962 98),(R (R Z5798 u107 107) u117 117),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u57 Z2946 57),Z6528,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4640 u56 56) u109 109) u120 120),(R Z7475 u80 80),(R u7 Z309 7)⟩,⟨(R u71 Z1175 71),(R (R Z5384 u90 90) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u47 Z2200 47),Z5950,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R u126 Z3203 126),Z6735,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z5003 u107 107),Z7673,(R u76 Z479 76)⟩,⟨Z1487,(R Z5613 u117 117),Z1487,Z1487⟩,⟨(R u47 Z2459 47),Z6120,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3498,(R Z6867 u99 99),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5119 u84 84) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 Z1757 98),(R Z5718 u107 107),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2675,(R Z6342 u80 80),Z2675,Z2675⟩,⟨Z3715,Z7051,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4184 u84 84),(R Z7272 u99 99),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1072 u117 117),(R Z5280 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u47 (R u7 Z1997 7) 47),(R (R Z5819 u109 109) u117 117),(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨(R u121 Z2963 121),(R Z6574 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4708 u127 127),Z7516,(R u71 Z328 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2279,Z5988,Z2279,Z2279⟩,⟨Z3317,(R Z6757 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z582 76),Z5019,(R Z7716 u99 99),(R u76 Z582 76)⟩,⟨(R Z1574 u27 27),(R (R Z5649 u117 117) u127 127),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u57 Z2512 57),Z6178,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3545,Z6895,Z3545,Z3545⟩⟩,⟨⟨(R Z783 u12 12),(R Z5150 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1791,(R Z5739 u117 117),Z1791,Z1791⟩,⟨(R (R Z2718 u84 84) u120 120),Z6380,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3783,Z7096,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4384,(R Z7303 u80 80),(R u76 Z185 76)⟩,⟨Z1108,(R (R Z5304 u56 56) u120 120),Z1108,Z1108⟩,⟨(R Z2077 u120 120),(R Z5842 u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3046 121),(R Z6652 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4918 u56 56) u84 84) u120 120),Z7584,(R u7 Z344 7)⟩,⟨(R u91 Z1372 91),(R (R Z5539 u56 56) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u62 Z2351 62),Z6028,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3359,Z6795,Z3359,Z3359⟩⟩,⟨⟨Z621,(R (R Z5044 u56 56) u120 120),(R Z7754 u28 28),Z621⟩,⟨Z1637,(R Z5673 u107 107),Z1637,Z1637⟩,⟨(R u98 Z2598 98),Z6232,(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3610,(R (R Z6936 u28 28) u80 80),Z3610,Z3610⟩⟩,⟨⟨Z875,(R (R (R Z5175 u56 56) u84 84) u120 120),Z875,Z875⟩,⟨(R u98 Z1856 98),(R Z5762 u109 109),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u62 Z2781 62),Z6428,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3854,(R Z7153 u99 99),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3903 u84 84),(R (R Z7195 u80 80) u99 99),(R u65 Z22 65)⟩,⟨(R u91 Z958 91),(R (R Z5232 u56 56) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5785 u117 117) u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6496 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z289,(R (R (R Z4611 u56 56) u107 107) u120 120),(R (R Z7437 u80 80) u99 99),Z289⟩,⟨(R u7 Z1146 7),(R Z5366 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2161 u34 34),(R (R (R Z5872 u56 56) u120 120) u127 127),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6713,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4975 u117 117),(R Z7633 u28 28),(R u65 Z427 65)⟩,⟨(R u76 Z1439 76),(R Z5580 u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u47 Z2407 47),Z6080,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3441,(R Z6829 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z686,(R (R Z5075 u84 84) u90 90),(R Z7823 u99 99),Z686⟩,⟨(R u98 Z1739 98),(R (R Z5705 u56 56) u120 120),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2657,(R Z6308 u80 80),Z2657,Z2657⟩,⟨Z3668,(R Z7017 u99 99),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4140 u84 84),(R Z7241 u99 99),(R u1 Z38 1)⟩,⟨Z1027,Z5261,Z1027,Z1027⟩,⟨(R u98 Z1969 98),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u121 Z2950 121),(R (R Z6541 u28 28) u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4662 u56 56) u120 120),Z7490,(R u7 Z315 7)⟩,⟨Z1199,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1199,Z1199⟩,⟨Z2242,Z5960,Z2242,Z2242⟩,⟨(R u126 Z3207 126),(R Z6741 u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z5007,Z7684,(R (R Z514 u12 12) u27 27)⟩,⟨Z1498,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1498,Z1498⟩,⟨Z2472,(R Z6130 u28 28),Z2472,Z2472⟩,⟨Z3505,Z6879,Z3505,Z3505⟩⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R Z5128 u84 84),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨(R u98 Z1761 98),(R (R Z5724 u107 107) u127 127),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2682,Z6352,Z2682,Z2682⟩,⟨Z3729,Z7064,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4244 u56 56) u120 120),(R Z7277 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,(R Z5285 u109 109),Z1076,Z1076⟩,⟨(R (R Z2024 u99 99) u111 111),(R (R Z5824 u109 109) u117 117),(R (R Z2024 u99 99) u111 111),(R (R Z2024 u99 99) u111 111)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6586,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4722 u56 56) u120 120),(R Z7526 u28 28),(R u71 Z332 71)⟩,⟨(R u57 Z1245 57),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2285,Z5996,Z2285,Z2285⟩,⟨Z3321,Z6762,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z592 76),(R Z5023 u107 107),Z7725,(R u76 Z592 76)⟩,⟨(R u91 Z1580 91),(R Z5654 u107 107),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2542 121),Z6190,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3550,Z6900,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5160 u84 84) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1825,Z1825⟩,⟨Z2731,Z6394,Z2731,Z2731⟩,⟨Z3799,Z7105,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4404,Z7341,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1118,(R Z5308 u117 117),Z1118,Z1118⟩,⟨(R Z2081 u120 120),(R (R Z5850 u56 56) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3092 u64 64),Z6660,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4927,(R Z7591 u28 28),(R u71 Z366 71)⟩,⟨(R u91 Z1376 91),(R (R Z5551 u107 107) u109 109),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u62 Z2360 62),Z6032,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3378,Z6802,Z3378,Z3378⟩⟩,⟨⟨Z646,(R (R Z5048 u56 56) u120 120),(R Z7762 u28 28),Z646⟩,⟨(R Z1653 u80 80),(R (R Z5679 u107 107) u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2613,Z6248,Z2613,Z2613⟩,⟨Z3615,Z6955,Z3615,Z3615⟩⟩,⟨⟨Z887,(R (R Z5182 u84 84) u127 127),Z887,Z887⟩,⟨(R u98 Z1860 98),(R Z5766 u109 109),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u126 Z2815 126),Z6436,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3861,Z7161,Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37746 ok37746)
