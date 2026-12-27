import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s37994 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 7969930279830390702118) (lf 90117)) (node (lf 57727112241189) (lf 7822194192156302082076) (lf 57727112241189) (lf 57727112241189)) (node (lf 12396576851988690042896) (lf 15435874356) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 61030076833839) (lf 6272613637970259607564) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 774704907479523460) (lf 112159246352424) (lf 8560181067388035842110) (lf 774704907479523460)) (node (lf 12819226791) (lf 8634085118581622439964) (lf 12819226791) (lf 12819226791)) (node (lf 103971162662587912732344344) (lf 8265096220299510841420) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136905775456473) (lf 7674566191972782178324) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 116558702747794) (lf 136348502523990) (lf 116558702747794) (lf 116558702747794)) (node (lf 1581121) (lf 136347495612456) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600452128) (lf 1053962166686400598) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3293453) (lf 6494001593950499291158) (lf 3293453) (lf 3293453))) (node (node (lf 35736342732817) (lf 105558888153112) (lf 35736342732817) (lf 35736342732817)) (node (lf 5973352521) (lf 8412724198492798189612) (lf 5973352521) (lf 5973352521)) (node (lf 131407143297191) (lf 666609718919331852) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440961) (lf 8781541979780278698016) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335431) (lf 3375485) (lf 1044936280029069354) (lf 1335431)) (node (lf 11745452195) (lf 10469408796) (lf 11745452195) (lf 11745452195)) (node (lf 14698586323) (lf 12885606464) (lf 14698586323) (lf 14698586323)) (node (lf 1144045712428351662) (lf 8781397853597086302220) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1433745) (lf 954857684640038923) (lf 8781650087062056714310) (lf 1433745)) (node (lf 97318457409680) (lf 918828887084204072) (lf 97318457409680) (lf 97318457409680)) (node (lf 14967070931) (lf 9371927886321861476428) (lf 14967070931) (lf 14967070931)) (node (lf 1007709) (lf 828759098391920660) (lf 1007709) (lf 1007709))) (node (node (lf 5972893719) (lf 1144039658134208523) (lf 5972893719) (lf 5972893719)) (node (lf 1153027620231119024) (lf 1144050653250650152) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1153045214564843680) (lf 1144042956669141078) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3326231) (lf 999900282413105174) (lf 3326231) (lf 3326231))) (node (node (lf 1008911880453079196) (lf 1026937269984591896) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 981897982156300482) (lf 1026926274868150324) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 66527500738601) (lf 1103500666028621846) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457357) (lf 8560054952304818077732) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074183301) (lf 9060401163) (lf 8560181059691454447664) (lf 11074183301)) (node (lf 97318390292621) (lf 918820091662532636) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564368533) (lf 1026932871938015304) (lf 14564368533) (lf 14564368533)) (node (lf 2007267) (lf 972878683977744396) (lf 2007267) (lf 2007267))) (node (node (lf 663569) (lf 105562176553024) (lf 663569) (lf 663569)) (node (lf 12819161239) (lf 426024) (lf 12819161239) (lf 12819161239)) (node (lf 69825498701915) (lf 139651667968076) (lf 69825498701915) (lf 69825498701915)) (node (lf 140203773386943) (lf 7969885233938512265236) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 18143888187405) (lf 10469212184) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369609411) (lf 954857684640268332) (lf 15369609411) (lf 15369609411)) (node (lf 1876069) (lf 9150639022727563657306) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 6125057710773940551712) (lf 3211559) (lf 3211559))) (node (node (lf 1017906985415508131) (lf 1026943867054456856) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 130306155323533) (lf 13690830900) (lf 130306155323533) (lf 130306155323533)) (node (lf 109412288176133265261609034) (lf 134703463465030) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3277145) (lf 8560145024297365651492) (lf 3277145) (lf 3277145)))) (node (node (node (lf 352267) (lf 136348502523928) (lf 999907981276201030) (lf 352267)) (node (lf 3288719399) (lf 9150539909450900865052) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348809) (lf 1144034160575987784) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147479) (lf 8560262104693537964044) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220755) (lf 1026932871938015243) (lf 1220755) (lf 1220755)) (node (lf 1432213955031851054) (lf 1035940071326973992) (lf 1432213955031851054) (lf 1432213955031851054)) (node (lf 140202833862815) (lf 8412724220483030745172) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227907) (lf 828750302432985110) (lf 3227907) (lf 3227907))) (node (node (lf 6375596055) (lf 954857684640038936) (lf 6375596055) (lf 6375596055)) (node (lf 56630687883331) (lf 8486457131592242069548) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029808365639) (lf 126459138850916) (lf 61029808365639) (lf 61029808365639)) (node (lf 3211569) (lf 7453250305681208459296) (lf 3211569) (lf 3211569))) (node (node (lf 1026915284114751620) (lf 774704900767809564) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966989007) (lf 704564) (lf 14966989007) (lf 14966989007)) (node (lf 1941613) (lf 6493920523659648335884) (lf 1941613) (lf 1941613)) (node (lf 3424613) (lf 7969786164642314584102) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 155659) (lf 3359091) (lf 8191327237512327004198) (lf 155659)) (node (lf 3288670245) (lf 8412490002516081475612) (lf 3288670245) (lf 3288670245)) (node (lf 123709085556881) (lf 1144042956669141044) (lf 123709085556881) (lf 123709085556881)) (node (lf 13503584176538181550126) (lf 6125057699778824273932) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 918828892453707908) (lf 119852807553035) (lf 7674755370644922777670) (lf 918828892453707908)) (node (lf 35737416622125) (lf 8486529180390187106332) (lf 35737416622125) (lf 35737416622125)) (node (lf 136354476007636) (lf 116561923440716) (lf 136354476007636) (lf 136354476007636)) (node (lf 141303956185273) (lf 6125057704176870785044) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1237015) (lf 1053962166686400523) (lf 1237015) (lf 1237015)) (node (lf 1441187619047604256) (lf 1026943867054456872) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 141302345490649) (lf 1026943867054456918) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244303) (lf 7969741119849947774998) (lf 3244303) (lf 3244303))) (node (node (lf 87045020344130017658339344) (lf 12885426200) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1663051) (lf 8634103141776224976940) (lf 1663051) (lf 1663051)) (node (lf 8781695141208057757862) (lf 1103478675661520916) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162439) (lf 8560262115688654241824) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 3473789) (lf 909828291610361904) (lf 1597603)) (node (lf 1417261) (lf 8412580074508629049372) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 8634085138372831739968) (lf 14698569875) (lf 14698569875)) (node (lf 1007735) (lf 7453250294686092181516) (lf 1007735) (lf 1007735))) (node (node (lf 1695879) (lf 1008900880973791243) (lf 8191327260602071187536) (lf 1695879)) (node (lf 3557187619) (lf 1026915279751708712) (lf 3557187619) (lf 3557187619)) (node (lf 6510321755) (lf 9150593979034708475980) (lf 6510321755) (lf 6510321755)) (node (lf 2105581) (lf 7969786154746709934100) (lf 2105581) (lf 2105581))) (node (node (lf 5972959257) (lf 16644104312) (lf 5972959257) (lf 5972959257)) (node (lf 1597507) (lf 954857684640104492) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 8412724223781565628506) (lf 7181475939) (lf 7181475939)) (node (lf 3440925) (lf 7453376400973216923670) (lf 3440925) (lf 3440925))) (node (node (lf 1335331) (lf 1144030862041055256) (lf 1335331) (lf 1335331)) (node (lf 1053962173398212802) (lf 119852807815220) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 108807751456828358694338600) (lf 1103509462792863776) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3244369) (lf 7453277329477995986980) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1368199) (lf 94567060045848) (lf 8191327243009885143088) (lf 1368199)) (node (lf 130303739125901) (lf 8486421093999130017820) (lf 130303739125901) (lf 130303739125901)) (node (lf 48934106488855) (lf 1026937269984591944) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859795) (lf 7453376395475658784780) (lf 1859795) (lf 1859795))) (node (node (lf 10805715085) (lf 116557292929096) (lf 10805715085) (lf 10805715085)) (node (lf 135252682408102) (lf 1026926274868150312) (lf 135252682408102) (lf 135252682408102)) (node (lf 69825498701903) (lf 1035944469373567060) (lf 69825498701903) (lf 69825498701903)) (node (lf 1153061708313116862) (lf 7969903248337021779988) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1279072873654419468) (lf 3489988632) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 15369609349) (lf 7822338316140471222316) (lf 15369609349) (lf 15369609349)) (node (lf 13134604257418382426148) (lf 9372063002007264231514) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3326247) (lf 7969732118148251156512) (lf 3326247) (lf 3326247))) (node (node (lf 55528357437477) (lf 1117015860944044056) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436465227) (lf 981901273039798324) (lf 5436465227) (lf 5436465227)) (node (lf 109412288176132714901618730) (lf 1103500669249847366) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3473755) (lf 8560181053094384680996) (lf 3473755) (lf 3473755)))) (node (node (node (lf 80999653353768227677749252) (lf 85770967089180) (lf 972888582535184458) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 1035913683047989276) (lf 4228243499) (lf 4228243499)) (node (lf 48934106505241) (lf 1144037459110920264) (lf 48934106505241) (lf 48934106505241)) (node (lf 17114800375) (lf 6124994653782087483412) (lf 17114800375) (lf 17114800375))) (node (node (lf 1728659) (lf 1144026463994478603) (lf 1728659) (lf 1728659)) (node (lf 12953575599) (lf 116554004594728) (lf 12953575599) (lf 12953575599)) (node (lf 1144037465621479582) (lf 9371954912317672259668) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3350935) (lf 7969714098252183502870) (lf 3350935) (lf 3350935))) (node (node (lf 12819112095) (lf 11543085080) (lf 12819112095) (lf 12819112095)) (node (lf 12027736550504854511682) (lf 9371900847131911159852) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 131407277777123) (lf 139653278580836) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391797) (lf 8560081971703559094304) (lf 3391797) (lf 3391797))) (node (node (lf 1324083581899038754) (lf 918820090991149084) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 16040714443) (lf 1053962166686400564) (lf 16040714443) (lf 16040714443)) (node (lf 7315693645) (lf 7453151215494289850380) (lf 7315693645) (lf 7315693645)) (node (lf 3359079) (lf 909828290939273254) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548883) (lf 3408249) (lf 828759099868315690) (lf 548883)) (node (lf 1400875) (lf 9371720694350722990108) (lf 1400875) (lf 1400875)) (node (lf 123159329751184) (lf 1053947873035092032) (lf 123159329751184) (lf 123159329751184)) (node (lf 140203773485263) (lf 7453223273088327909388) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 647185) (lf 1105960) (lf 8781560015069509140550) (lf 647185)) (node (lf 91880723694654925561987088) (lf 126454307012636) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1794139) (lf 13690912844) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360888) (lf 7674584206371291693076) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10256777031044749778962) (lf 1144034160575987723) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 141300197744825) (lf 15301640232) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345490593) (lf 1144037459110920278) (lf 141302345490593) (lf 141302345490593)) (node (lf 3195157) (lf 7305703369191469744150) (lf 3195157) (lf 3195157))) (node (node (lf 123705863954589) (lf 123151745351704) (lf 123705863954589) (lf 123705863954589)) (node (lf 99740291233317385788735498) (lf 126455380754476) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1908841) (lf 936830094205911060) (lf 1908841) (lf 1908841)) (node (lf 3293511) (lf 7305658340891777351716) (lf 3293511) (lf 3293511)))) (node (node (node (lf 172037) (lf 3383707) (lf 1071957878195994672) (lf 172037)) (node (lf 26941055082509) (lf 9371810766343270563868) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308438262711230546) (lf 8634112159970596012096) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1007715) (lf 7305703363693911605260) (lf 1007715) (lf 1007715))) (node (node (lf 927837191354318982) (lf 112155286732811) (lf 8560289168072744091736) (lf 927837191354318982)) (node (lf 11363716796102272647188) (lf 1144008871808172072) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510321749) (lf 125358016593996) (lf 6510321749) (lf 6510321749)) (node (lf 69826438225983) (lf 972878684514615316) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1286291) (lf 774704900767711256) (lf 1286291) (lf 1286291)) (node (lf 1728707) (lf 11543150636) (lf 1728707) (lf 1728707)) (node (lf 15772459235) (lf 9371954915616207143002) (lf 15772459235) (lf 15772459235)) (node (lf 3178785) (lf 8560181045397803286550) (lf 3178785) (lf 3178785))) (node (node (lf 3422871587) (lf 128649974693912) (lf 3422871587) (lf 3422871587)) (node (lf 12249124504285601153036) (lf 139646433034292) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 136355080093924) (lf 1103509463061299236) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424597) (lf 8560081973902582349860) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4899282961) (lf 112159246352408) (lf 8781695110963702595632) (lf 4899282961)) (node (lf 130303739076749) (lf 9371864809538799108124) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511432038939215151174) (lf 125351037157448) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958549) (lf 8560181039900245147660) (lf 958549) (lf 958549))) (node (node (lf 14027071633) (lf 128651921014856) (lf 14027071633) (lf 14027071633)) (node (lf 16711688377) (lf 5771952168) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451359) (lf 1144030862041071700) (lf 69825364451359) (lf 69825364451359)) (node (lf 17249067201) (lf 8781587009179482718228) (lf 17249067201) (lf 17249067201))) (node (node (lf 10537312397) (lf 123151745089560) (lf 10537312397) (lf 10537312397)) (node (lf 125358017364100) (lf 8412634126500250615852) (lf 125358017364100) (lf 125358017364100)) (node (lf 15906709733) (lf 126458870415456) (lf 15906709733) (lf 15906709733)) (node (lf 3309867) (lf 828753601639006240) (lf 3309867) (lf 3309867))) (node (node (lf 88253503491431971867082756) (lf 1117018059967332376) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5302214727) (lf 14227767348) (lf 5302214727) (lf 5302214727)) (node (lf 131407411962027) (lf 1103509466550960216) (lf 131407411962027) (lf 131407411962027)) (node (lf 3375457) (lf 8560226089090658467876) (lf 3375457) (lf 3375457)))) (node (node (node (lf 95117487743109) (lf 981870486713761803) (lf 1044949475108126800) (lf 95117487743109)) (node (lf 7449600047) (lf 1144000075715493916) (lf 7449600047) (lf 7449600047)) (node (lf 53332287332377) (lf 15435874376) (lf 53332287332377) (lf 53332287332377)) (node (lf 2089207) (lf 7969669061156398088212) (lf 2089207) (lf 2089207))) (node (node (lf 46731190542357) (lf 1144030862041055243) (lf 46731190542357) (lf 46731190542357)) (node (lf 140200686117039) (lf 1053958868151468072) (lf 140200686117039) (lf 140200686117039)) (node (lf 1843297) (lf 128657088397396) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 6125057705276382412822) (lf 3211529) (lf 3211529))) (node (node (lf 1826975) (lf 5771788312) (lf 1826975) (lf 1826975)) (node (lf 126457193447558) (lf 11543429164) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407277777095) (lf 9372063008604333998182) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522869) (lf 972878685319921696) (lf 3522869) (lf 3522869))) (node (node (lf 1324114368627269666) (lf 1035913683047612444) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 8781650092566125297862) (lf 1026943867054456884) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726093) (lf 8559955859918876213260) (lf 15906726093) (lf 15906726093)) (node (lf 3359083) (lf 1044936279760633894) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 909828291207708714) (lf 1204357)) (node (lf 11745468587) (lf 981870486713958428) (lf 11745468587) (lf 11745468587)) (node (lf 6107603027) (lf 112163071557696) (lf 6107603027) (lf 6107603027)) (node (lf 1144045712696983758) (lf 828753600296828940) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 647215) (lf 94561490010123) (lf 8781587036667273412678) (lf 647215)) (node (lf 106114751783085) (lf 139648446742556) (lf 106114751783085) (lf 106114751783085)) (node (lf 12765696389844770185290) (lf 8412697194487219961932) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 1040507) (lf 828753600833699860) (lf 1040507) (lf 1040507))) (node (node (lf 18143619768341) (lf 1117015861950873696) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288670369) (lf 15435874344) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345375905) (lf 15435874390) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211543) (lf 8560081966206000955414) (lf 3211543) (lf 3211543))) (node (node (lf 123708011454621) (lf 1053954470104891416) (lf 123708011454621) (lf 123708011454621)) (node (lf 129207314784459) (lf 136350985551916) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500755017) (lf 1103503964429336596) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195211) (lf 8781397866791225835556) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483200005) (lf 3506559) (lf 7453376415266868084784) (lf 2483200005)) (node (lf 11068532859376786292748) (lf 1026906483658915868) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12544308438262711230484) (lf 139650862661696) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 811059) (lf 8560081960708442816524) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 119852807651339) (lf 3288473613) (lf 3288473613)) (node (lf 16577454265) (lf 116553870114856) (lf 16577454265) (lf 16577454265)) (node (lf 6241820701) (lf 128656551526476) (lf 6241820701) (lf 6241820701)) (node (lf 141304358953199) (lf 7969849205141493235732) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1794207) (lf 1008892084880637976) (lf 1794207) (lf 1794207)) (node (lf 15235342531) (lf 8265006130714777223212) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 9371972930014716657754) (lf 15504007363) (lf 15504007363)) (node (lf 3195173) (lf 8560226081394077073430) (lf 3195173) (lf 3195173))) (node (node (lf 15235063971) (lf 1008926169741606936) (lf 15235063971) (lf 15235063971)) (node (lf 15906480331) (lf 1008918473160097844) (lf 15906480331) (lf 15906480331)) (node (lf 16644907236) (lf 134702523793446) (lf 16644907236) (lf 16644907236)) (node (lf 3359063) (lf 972878685588357156) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1188989886728896516) (lf 125353386082328) (lf 972881985465417790) (lf 1188989886728896516)) (node (lf 1062944631225090188) (lf 8412670146501176623132) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332287348821) (lf 139646433149000) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007253) (lf 8560199054298754662412) (lf 2007253) (lf 2007253))) (node (node (lf 1543675923) (lf 954875276826345483) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 139646433034280) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 8634058127770183745620) (lf 123710025195727) (lf 123710025195727)) (node (lf 1157564758855778496) (lf 8560289130689348747284) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 2214846487) (lf 94561490010136) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 9371864818334892130348) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 9371999954911015813216) (lf 1892455) (lf 1892455)) (node (lf 3457325) (lf 8191102054232423186464) (lf 3457325) (lf 3457325))) (node (node (lf 94569074278532) (lf 1144042956669141016) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449731143) (lf 123151745466420) (lf 7449731143) (lf 7449731143)) (node (lf 1071986469458690218) (lf 5903624713299868942348) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3514795) (lf 8781695104366632828964) (lf 3514795) (lf 3514795)))) (node (node (node (lf 95118293049477) (lf 1144000075715018763) (lf 1071975470918910040) (lf 95118293049477)) (node (lf 16040468655) (lf 119857237147676) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769417) (lf 16643981384) (lf 66526963769417) (lf 66526963769417)) (node (lf 1693419988264583272) (lf 6125039689778361270292) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 83418980732527781374738436) (lf 125351037157387) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 2089151) (lf 119852807929896) (lf 2089151) (lf 2089151)) (node (lf 53332555735073) (lf 139652204838996) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326217) (lf 7674584207470803320854) (lf 3326217) (lf 3326217))) (node (node (lf 1318945) (lf 426008) (lf 1318945) (lf 1318945)) (node (lf 57729796874311) (lf 8486484153190006341676) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608413863) (lf 139654620758136) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326271) (lf 7674737335355692335136) (lf 3326271) (lf 3326271))) (node (node (lf 15503581351) (lf 774704901304713244) (lf 15503581351) (lf 15503581351)) (node (lf 53331750412361) (lf 1053967664244621364) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906480301) (lf 7305586270103599759372) (lf 15906480301) (lf 15906480301)) (node (lf 3506539) (lf 7674737338654227218470) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 155653) (lf 3309935) (lf 8191291208715307974694) (lf 155653)) (node (lf 3288670247) (lf 774704903586414620) (lf 3288670247) (lf 3288670247)) (node (lf 12396644407632502292496) (lf 1117019159478976564) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 69826438324303) (lf 7305631306099873546252) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 918820095555379332) (lf 116557292929064) (lf 7969930293024530235454) (lf 918820095555379332)) (node (lf 16040452263) (lf 123155772080156) (lf 16040452263) (lf 16040452263)) (node (lf 136904298930389) (lf 8412670172889455689804) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905775456441) (lf 7969714097152671875092) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 116558232961156) (lf 139646433148939) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356162593) (lf 1026940568519524392) (lf 35738356162593) (lf 35738356162593)) (node (lf 12986944728738332016672) (lf 14630469718) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3326221) (lf 828753600967917590) (lf 3326221) (lf 3326221))) (node (node (lf 53330676293661) (lf 1026926274868150296) (lf 53330676293661) (lf 53330676293661)) (node (lf 7047094345) (lf 8634085127377715462188) (lf 7047094345) (lf 7047094345)) (node (lf 135805189808295) (lf 1103490769752735756) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506497) (lf 7969930276531855818784) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597575) (lf 3391869) (lf 7674737340853250474026) (lf 1597575)) (node (lf 15772016811) (lf 1116978477548339228) (lf 15772016811) (lf 15772016811)) (node (lf 14295916739) (lf 119859653066816) (lf 14295916739) (lf 14295916739)) (node (lf 1007733) (lf 6494019602851450667020) (lf 1007733) (lf 1007733))) (node (node (lf 1695889) (lf 94567060389932) (lf 8781695123058330501190) (lf 1695889)) (node (lf 864788446912544912) (lf 94563771711528) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967070923) (lf 8412724216084984234060) (lf 14967070923) (lf 14967070923)) (node (lf 893021) (lf 7305703368091958116372) (lf 893021) (lf 893021))) (node (node (lf 2214797333) (lf 15435874315) (lf 2214797333) (lf 2214797333)) (node (lf 1153027620231119008) (lf 864785690750517292) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1153045214162190496) (lf 16643981398) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3490073) (lf 1044936278686892054) (lf 3490073) (lf 3490073))) (node (node (lf 8265006124671624773776) (lf 1053958868151468056) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1053955576194228418) (lf 12885426228) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 57731139051561) (lf 1103490771094913056) (lf 57731139051561) (lf 57731139051561)) (node (lf 3490125) (lf 828759099465662500) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1220741) (lf 123154362793995) (lf 7969930285327948841008) (lf 1220741)) (node (lf 130304007577771) (lf 8043699236229295472668) (lf 130304007577771) (lf 130304007577771)) (node (lf 1098997070630109332) (lf 1053954470104891464) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2007251) (lf 999900281742016524) (lf 2007251) (lf 2007251))) (node (node (lf 3288604689) (lf 1008911878707740736) (lf 3288604689) (lf 3288604689)) (node (lf 16577454231) (lf 136347495333928) (lf 16577454231) (lf 16577454231)) (node (lf 53332690001999) (lf 9372062994310682837068) (lf 53332690001999) (lf 53332690001999)) (node (lf 1153061708850118878) (lf 8191246162823429537812) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1279039888305586188) (lf 1116978477548142616) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15369674947) (lf 94563771940908) (lf 15369674947) (lf 15369674947)) (node (lf 13134604257418583777378) (lf 9371999951612480929882) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3227943) (lf 6493992592248802672672) (lf 3227943) (lf 3227943))) (node (node (lf 1351717) (lf 1035951066443415576) (lf 1351717) (lf 1351717)) (node (lf 15906480269) (lf 1117004865827602484) (lf 15906480269) (lf 15906480269)) (node (lf 109412288176133265261609002) (lf 114361558278224) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3359067) (lf 7674737337554715590692) (lf 3359067) (lf 3359067)))) (node (node (node (lf 614411) (lf 139647037456408) (lf 1044943977549987910) (lf 614411)) (node (lf 4228259887) (lf 9371900838335818137628) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769431) (lf 1053965465221333064) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800679) (lf 8560289126291302236172) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 1053954470104891403) (lf 14161191059) (lf 14161191059)) (node (lf 11732696719620923834398) (lf 1053954470104891432) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 140202699612367) (lf 8486511196778003169364) (lf 140202699612367) (lf 140202699612367)) (node (lf 3252619) (lf 7010483406417541988374) (lf 3252619) (lf 3252619))) (node (node (lf 6375858207) (lf 94563771711512) (lf 6375858207) (lf 6375858207)) (node (lf 12027664488512367419458) (lf 8634031084182186917932) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 61029808136231) (lf 128658162139236) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244337) (lf 8560054950105794822176) (lf 3244337) (lf 3244337))) (node (node (lf 125355869642884) (lf 85765396955164) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040730831) (lf 136347495612468) (lf 16040730831) (lf 16040730831)) (node (lf 7315742821) (lf 828743704692031500) (lf 7315742821) (lf 7315742821)) (node (lf 3457381) (lf 8560081975002093977638) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 286731) (lf 3506547) (lf 8560262118987189125158) (lf 286731)) (node (lf 57727649128485) (lf 8486276978811053899804) (lf 57727649128485) (lf 57727649128485)) (node (lf 123159329751244) (lf 16643981364) (lf 123159329751244) (lf 123159329751244)) (node (lf 140203773485287) (lf 6272631652368769122316) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 139275) (lf 123154362794024) (lf 7969903275824812474438) (lf 139275)) (node (lf 35737416622121) (lf 125354795368476) (lf 35737416622121) (lf 35737416622121)) (node (lf 16644776148) (lf 9150539935839179931724) (lf 16644776148) (lf 16644776148)) (node (lf 141303956054201) (lf 6493992585651732906004) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 47830433718291) (lf 14630838362) (lf 47830433718291) (lf 47830433718291)) (node (lf 175926222913568) (lf 15033172008) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025179297) (lf 1035951066443415638) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260687) (lf 8191102048734865047574) (lf 3260687) (lf 3260687))) (node (node (lf 87046200935750735069642768) (lf 1144019866924613656) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 58829979623499) (lf 125355869110316) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076843046387410583718) (lf 792714906532446228) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211591) (lf 8560289137286418513952) (lf 3211591) (lf 3211591)))) (node (node (node (lf 873787397950718084) (lf 3506557) (lf 936849889374634032) (lf 873787397950718084)) (node (lf 26941055131685) (lf 8486367050803601473564) (lf 26941055131685) (lf 26941055131685)) (node (lf 981901281160872082) (lf 123158187999296) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 974947) (lf 7969759128750899150860) (lf 974947) (lf 974947))) (node (node (lf 1433759) (lf 1026915279751708683) (lf 8560262142076933308496) (lf 1433759)) (node (lf 3557187603) (lf 1053936877918584872) (lf 3557187603) (lf 3557187603)) (node (lf 6241869909) (lf 9371954907919625748556) (lf 6241869909) (lf 6241869909)) (node (lf 2007277) (lf 8560081965106489327636) (lf 2007277) (lf 2007277))) (node (node (lf 10330573015638421454868) (lf 16643981323) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 5033746499) (lf 94563771777068) (lf 5033746499) (lf 5033746499)) (node (lf 6778806339) (lf 8634085152666482901082) (lf 6778806339) (lf 6778806339)) (node (lf 3473693) (lf 7674737329858134196246) (lf 3473693) (lf 3473693))) (node (node (lf 2617548835) (lf 119852807929880) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 128649974579252) (lf 1679437) (lf 1679437)) (node (lf 13282196222757367775272) (lf 792723702625468452) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3342673) (lf 7674638258362913259556) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1630343) (lf 9060122648) (lf 8560262124484747264048) (lf 1630343)) (node (lf 97318390243469) (lf 8633995046589074866204) (lf 97318390243469) (lf 97318390243469)) (node (lf 47834326425623) (lf 14227767368) (lf 47834326425623) (lf 47834326425623)) (node (lf 135256306630866) (lf 7674737324360576057356) (lf 135256306630866) (lf 135256306630866))) (node (node (lf 11879456909) (lf 9060401224) (lf 11879456909) (lf 11879456909)) (node (lf 135252682408086) (lf 12885426216) (lf 135252682408086) (lf 135252682408086)) (node (lf 69825498701855) (lf 1053958868151484500) (lf 69825498701855) (lf 69825498701855)) (node (lf 1148553160883421374) (lf 7969930269934786052116) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10478164982626875768844) (lf 105557411561496) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 15369674885) (lf 918828887755554860) (lf 15369674885) (lf 15369674885)) (node (lf 13134604257418583777316) (lf 125359358771296) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3162411) (lf 8191093047033168429088) (lf 3162411) (lf 3162411))) (node (node (lf 55528894308389) (lf 1144037459110920216) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436465223) (lf 1008922871206674484) (lf 5436465223) (lf 5436465223)) (node (lf 131407546245291) (lf 972886379418288198) (lf 131407546245291) (lf 131407546245291)) (node (lf 3490139) (lf 8191264186018032074788) (lf 3490139) (lf 3490139)))) (node (node (node (lf 81000833945388945089052676) (lf 918820090991050763) (lf 1044946176573243466) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 1053928081825906716) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882073) (lf 1053967664244621384) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130791) (lf 828744804740546580) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 981901273039798283) (lf 1220629) (lf 1220629)) (node (lf 12953575583) (lf 981901273039798312) (lf 12953575583) (lf 12953575583)) (node (lf 9371954918371161129118) (lf 125358553464916) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3514795) (lf 8191075027137100775446) (lf 3514795) (lf 3514795))) (node (node (lf 14966595743) (lf 1116987273641295896) (lf 14966595743) (lf 14966595743)) (node (lf 127007486173379) (lf 981879282807259180) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108608643271) (lf 128658296356966) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424565) (lf 891813892027105312) (lf 3424565) (lf 3424565))) (node (node (lf 10847144907794660253730) (lf 954848888546983964) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 14966972615) (lf 14630469684) (lf 14966972615) (lf 14966972615)) (node (lf 7315693613) (lf 7674512144379207122956) (lf 7315693613) (lf 7315693613)) (node (lf 3457383) (lf 936849888703545382) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548899) (lf 3424633) (lf 7305703380186586021930) (lf 548899)) (node (lf 10994466657705893576714) (lf 864776894657495068) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 123159329734800) (lf 12885491776) (lf 123159329734800) (lf 123159329734800)) (node (lf 140203773485231) (lf 7969732107153134878732) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 253963) (lf 327691) (lf 7969930297422576746566) (lf 253963)) (node (lf 11215841098488869093392) (lf 128653330300956) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51133398278219) (lf 1117004865827684428) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812229816) (lf 7969732111551181389844) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1252047977422454807) (lf 1026943867054456843) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 106115691323553) (lf 1117018059967332392) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345441489) (lf 1053967664244621398) (lf 141302345441489) (lf 141302345441489)) (node (lf 3227925) (lf 7674638250666331865110) (lf 3227925) (lf 3227925))) (node (node (lf 123708011454623) (lf 128649974579224) (lf 123708011454623) (lf 123708011454623)) (node (lf 120410416455883) (lf 128654404042796) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500755045) (lf 1103496267847827476) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342663) (lf 7674593222366639472676) (lf 3342663) (lf 3342663)))) (node (node (node (lf 303109) (lf 3408255) (lf 7305766433879904206896) (lf 303109)) (node (lf 59926672416805) (lf 918820090991411228) (lf 59926672416805) (lf 59926672416805)) (node (lf 102762974726248130400632852) (lf 126456722931776) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007699) (lf 7453277316283856453644) (lf 1007699) (lf 1007699))) (node (node (lf 1187857) (lf 116557292929076) (lf 8781695132953935151192) (lf 1187857)) (node (lf 1387172460461588500) (lf 105557411659816) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510321741) (lf 9371972922318135263308) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902529118) (lf 1044936278552674324) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14698127507) (lf 85765396856856) (lf 14698127507) (lf 14698127507)) (node (lf 1859779) (lf 1116987273641361452) (lf 1859779) (lf 1859779)) (node (lf 15369789635) (lf 8486529214475047567450) (lf 15369789635) (lf 15369789635)) (node (lf 3211553) (lf 7674755344256643710998) (lf 3211553) (lf 3211553))) (node (node (lf 6644097059) (lf 704536) (lf 6644097059) (lf 6644097059)) (node (lf 12249124504285802504204) (lf 954875276826345524) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 15638249700) (lf 1044925281758674980) (lf 15638249700) (lf 15638249700)) (node (lf 3473749) (lf 8781442902787499622436) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4899282969) (lf 116557292929048) (lf 891817192172601406) (lf 4899282969)) (node (lf 792728653582860428) (lf 954848888681562140) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038939215151126) (lf 128649974693960) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958517) (lf 8781541968785162420236) (lf 958517) (lf 958517))) (node (node (lf 14027202705) (lf 1105992) (lf 14027202705) (lf 14027202705)) (node (lf 16644571321) (lf 128649974579240) (lf 16644571321) (lf 16644571321)) (node (lf 69825364418639) (lf 8265123246295321624660) (lf 69825364418639) (lf 69825364418639)) (node (lf 17249018081) (lf 8191327227616722354196) (lf 17249018081) (lf 17249018081))) (node (node (lf 88521223348365) (lf 125351036780568) (lf 88521223348365) (lf 88521223348365)) (node (lf 125358554235012) (lf 8633995055385167888428) (lf 125358554235012) (lf 125358554235012)) (node (lf 15638241445) (lf 9371981940512506298464) (lf 15638241445) (lf 15638241445)) (node (lf 3375405) (lf 7305658338692754096160) (lf 3375405) (lf 3375405))) (node (node (lf 88255274378863047984037892) (lf 1144039658134208536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6375989323) (lf 1117009263874179124) (lf 6375989323) (lf 6375989323)) (node (lf 131407411765419) (lf 1044953869060997208) (lf 131407411765419) (lf 131407411765419)) (node (lf 3408225) (lf 8191327236412815376420) (lf 3408225) (lf 3408225)))) (node (node (node (lf 95118293082253) (lf 1008892084880637963) (lf 1071971072872398928) (lf 95118293082253)) (node (lf 11879702699) (lf 8265123215508996046876) (lf 11879702699) (lf 11879702699)) (node (lf 66526426865737) (lf 15704342600) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023655) (lf 8559964871516177481748) (lf 2023655) (lf 2023655))) (node (node (lf 46732801155093) (lf 119855827861590) (lf 46732801155093) (lf 46732801155093)) (node (lf 140200686117023) (lf 14227767336) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690018385) (lf 9150639019429028773972) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227913) (lf 6493992586751244533782) (lf 3227913) (lf 3227913))) (node (node (lf 12819095703) (lf 123151745187864) (lf 12819095703) (lf 12819095703)) (node (lf 126457663250566) (lf 1116987273641639980) (lf 126457663250566) (lf 126457663250566)) (node (lf 131407277777063) (lf 136355146301546) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244351) (lf 999900283084193824) (lf 3244351) (lf 3244351))) (node (node (lf 11745419427) (lf 1053928081825529884) (lf 11745419427) (lf 11745419427)) (node (lf 1712209) (lf 1053965465221333044) (lf 1712209) (lf 1712209)) (node (lf 15906726061) (lf 8781316788803793485836) (lf 15906726061) (lf 15906726061)) (node (lf 3391851) (lf 1071957877524906022) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 936849888971980842) (lf 1335429)) (node (lf 11611234467) (lf 1008892084880834588) (lf 11611234467) (lf 11611234467)) (node (lf 6107619411) (lf 9371864829330008408128) (lf 6107619411) (lf 6107619411)) (node (lf 1144045712696983726) (lf 7305658327697637818380) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9961593105864873607178) (lf 94567060275244) (lf 8191327255104513048646) (lf 9961593105864873607178)) (node (lf 106114751766673) (lf 9372062967922403770396) (lf 106114751766673) (lf 106114751766673)) (node (lf 12765696388745191374922) (lf 8634058123372137234508) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1007723) (lf 7305658332095684329492) (lf 1007723) (lf 1007723))) (node (node (lf 1677910037) (lf 1144037459110920203) (lf 1677910037) (lf 1677910037)) (node (lf 141300197695665) (lf 15704342568) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564909264) (lf 1144040757645852758) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3227927) (lf 891813891356016662) (lf 3227927) (lf 3227927))) (node (node (lf 123708011454609) (lf 13690830872) (lf 123708011454609) (lf 123708011454609)) (node (lf 129206509461699) (lf 139649520484396) (lf 129206509461699) (lf 129206509461699)) (node (lf 66527500754985) (lf 1103509461987557396) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244363) (lf 828755800930730020) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 7674737344151785357360) (lf 10000375941)) (node (lf 11068532857727317475340) (lf 1053928081825792028) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14564368595) (lf 954875276826345544) (lf 14564368595) (lf 14564368595)) (node (lf 679987) (lf 891813890684928012) (lf 679987) (lf 679987))) (node (node (lf 5435957261) (lf 123154362794036) (lf 5435957261) (lf 5435957261)) (node (lf 12416508055) (lf 5771788328) (lf 12416508055) (lf 12416508055)) (node (lf 6241755165) (lf 9150639015030982262860) (lf 6241755165) (lf 6241755165)) (node (lf 141304358756543) (lf 8781505944386189901844) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1794195) (lf 1026906483658555416) (lf 1794195) (lf 1794195)) (node (lf 14161633475) (lf 8412580083304722071596) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 8634112174264247173210) (lf 15504007331) (lf 15504007331)) (node (lf 3227941) (lf 8191327228716233981974) (lf 3227941) (lf 3227941))) (node (node (lf 11476983971) (lf 14630469656) (lf 11476983971) (lf 11476983971)) (node (lf 13758980237) (lf 1026932871938015284) (lf 13758980237) (lf 13758980237)) (node (lf 1925227) (lf 101166210834470) (lf 1925227) (lf 1925227)) (node (lf 3424599) (lf 1044936279626416164) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1188989886728962052) (lf 126452897726488) (lf 1044939579503476798) (lf 1188989886728962052)) (node (lf 1062946280693858444) (lf 8486457122796149047324) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48934106603593) (lf 1008926169741606984) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023543) (lf 8781559983183671934988) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 112155958018059) (lf 3422724115) (lf 3422724115)) (node (lf 69823350956079) (lf 954875276826345512) (lf 69823350956079) (lf 69823350956079)) (node (lf 140202833862875) (lf 119860995244116) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162371) (lf 6051252714582900473878) (lf 3162371) (lf 3162371))) (node (node (lf 4228128799) (lf 864785690750451736) (lf 4228128799) (lf 4228128799)) (node (lf 47834058006599) (lf 954857684774584364) (lf 47834058006599) (lf 47834058006599)) (node (lf 61029942616135) (lf 136354475212896) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506477) (lf 8560036935707285307424) (lf 3506477) (lf 3506477))) (node (node (lf 125355869642914) (lf 16643981336) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449862223) (lf 125351037157428) (lf 7449862223) (lf 7449862223)) (node (lf 1071986469458493610) (lf 6051198665889813790732) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3539297) (lf 828755801064947750) (lf 3539297) (lf 3539297)))) (node (node (node (lf 112710479093893) (lf 3489988619) (lf 1071984267011932264) (lf 112710479093893)) (node (lf 11745452199) (lf 9150566931048665137180) (lf 11745452199) (lf 11745452199)) (node (lf 53332287234073) (lf 17046683720) (lf 53332287234073) (lf 53332287234073)) (node (lf 1693419988264583256) (lf 6493974571253223391252) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 117108525670547) (lf 128649974693899) (lf 117108525670547) (lf 117108525670547)) (node (lf 17114325167) (lf 123151745466408) (lf 17114325167) (lf 17114325167)) (node (lf 53332287299617) (lf 9372062998708729348180) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178765) (lf 7969732112650693017622) (lf 3178765) (lf 3178765))) (node (node (lf 35736342749213) (lf 136347495333912) (lf 35736342749213) (lf 35736342749213)) (node (lf 5436416071) (lf 8634058105779951190060) (lf 5436416071) (lf 5436416071)) (node (lf 131407143526567) (lf 134704670924888) (lf 131407143526567) (lf 131407143526567)) (node (lf 3350935) (lf 7969885240535582031904) (lf 3350935) (lf 3350935))) (node (node (lf 1035923583015338118) (lf 7084324429206577840156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53331750395977) (lf 15301640244) (lf 53331750395977) (lf 53331750395977)) (node (lf 1067481769849749676) (lf 7453160222693544607756) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3539307) (lf 7969885243834116915238) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 286725) (lf 3342703) (lf 8560226090190170095654) (lf 286725)) (node (lf 57727649128487) (lf 8043555121041219354652) (lf 57727649128487) (lf 57727649128487)) (node (lf 12396644407632502259728) (lf 15704342580) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 69826438291535) (lf 7453205258689818394636) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 918828891648401540) (lf 116553870016523) (lf 8560226103384309628990) (lf 918828891648401540)) (node (lf 16040583343) (lf 9150593952646429409308) (lf 16040583343) (lf 16040583343)) (node (lf 136354476007636) (lf 8486457149184428113996) (lf 136354476007636) (lf 136354476007636)) (node (lf 136905775325369) (lf 8560009907512451268628) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 954848892909928580) (lf 1008926169741606923) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 175926223028272) (lf 1035947767908483112) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944727638820388896) (lf 1117012562409111638) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3162383) (lf 7305658333195195957270) (lf 3162383) (lf 3162383))) (node (node (lf 53328528744465) (lf 1035933474257109016) (lf 53328528744465) (lf 53328528744465)) (node (lf 7047159881) (lf 123156845821996) (lf 7047159881) (lf 7047159881)) (node (lf 9076870068535266394310) (lf 936825696562053132) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522881) (lf 8560226086891635212320) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 3416479) (lf 7674755355251759988778) (lf 1335443)) (node (lf 15771984035) (lf 1144000075715215388) (lf 15771984035) (lf 15771984035)) (node (lf 14295916691) (lf 8412724209487914467392) (lf 14295916691) (lf 14295916691)) (node (lf 958563) (lf 828755799320117260) (lf 958563) (lf 958563))) (node (node (lf 1302663) (lf 94563771711499) (lf 8191291228506517274698) (lf 1302663)) (node (lf 105564995960976) (lf 981879282806915112) (lf 105564995960976) (lf 105564995960976)) (node (lf 14698569931) (lf 8634085144969901506636) (lf 14698569931) (lf 14698569931)) (node (lf 1711434936395595868) (lf 7453277320681902964756) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 48930482233365) (lf 15704580202) (lf 48930482233365) (lf 48930482233365)) (node (lf 1153027620231053472) (lf 94562832252972) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1859683) (lf 17046683734) (lf 1859683) (lf 1859683)) (node (lf 3375389) (lf 7305766419586253045782) (lf 3375389) (lf 3375389))) (node (node (lf 1008911880453079184) (lf 14227767320) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1053962173398221003) (lf 1144019866924613684) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 66527500509225) (lf 936836691678330912) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178833) (lf 7010555471708161441828) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1351813) (lf 85770966892568) (lf 8191291214212866113584) (lf 1351813)) (node (lf 95119232770189) (lf 8265060165114212745244) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775721031) (lf 13690830920) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023651) (lf 1044936278015803404) (lf 2023651) (lf 2023651))) (node (node (lf 5436088337) (lf 12885426187) (lf 5436088337) (lf 5436088337)) (node (lf 16577257623) (lf 139646432870440) (lf 16577257623) (lf 16577257623)) (node (lf 69825498701911) (lf 981901273039814740) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153061708850118846) (lf 8560181044298291658772) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1279072873855819796) (lf 1144000075715018776) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 15369674957) (lf 1053936877918814252) (lf 15369674957) (lf 15369674957)) (node (lf 107598678076773038304280612) (lf 136354072559706) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260711) (lf 828752502127362080) (lf 3260711) (lf 3260711))) (node (node (lf 55528894275619) (lf 1053965465221333016) (lf 55528894275619) (lf 55528894275619)) (node (lf 1062963875027697804) (lf 1144026463994478644) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 109412288176133265261412394) (lf 114361558327376) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3391835) (lf 7969885242734605287460) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1155085) (lf 139646432641035) (lf 1071965575314260038) (lf 1155085)) (node (lf 7449485359) (lf 1008892084881113116) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348761) (lf 15033172040) (lf 53332287348761) (lf 53332287348761)) (node (lf 8523800663) (lf 8781695091172493295628) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237139) (lf 13691314252) (lf 1237139) (lf 1237139)) (node (lf 1432213954964602910) (lf 13690830888) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 1144037465621479630) (lf 123159530176596) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3260675) (lf 7305631311597431685142) (lf 3260675) (lf 3260675))) (node (node (lf 1319071) (lf 1008900880973791256) (lf 1319071) (lf 1319071)) (node (lf 12027736546106405347394) (lf 116559775957036) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 108203214782563847118798918) (lf 9150639028225121796196) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309873) (lf 7305703374689027883040) (lf 3309873) (lf 3309873))) (node (node (lf 25841275035683) (lf 864776894657396764) (lf 25841275035683) (lf 25841275035683)) (node (lf 13893198023) (lf 139646433148980) (lf 13893198023) (lf 13893198023)) (node (lf 7315742797) (lf 7010429357724455305228) (lf 7315742797) (lf 7315742797)) (node (lf 3506533) (lf 855785095410728998) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548875) (lf 3252619) (lf 8560289140584953397286) (lf 548875)) (node (lf 7046766629) (lf 8633850931400998748188) (lf 7046766629) (lf 7046766629)) (node (lf 1008921229322190992) (lf 17046683700) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 131407411994831) (lf 6493992581253686394892) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 253969) (lf 123151745089547) (lf 8191264204709729747014) (lf 253969)) (node (lf 35737416605737) (lf 9371972895929856196636) (lf 35737416605737) (lf 35737416605737)) (node (lf 16644833497) (lf 9371900864724097204300) (lf 16644833497) (lf 16644833497)) (node (lf 136904835801273) (lf 828752501322055700) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 47830836387863) (lf 14630469643) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115691389105) (lf 1117015860944044072) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345490641) (lf 15033172054) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293455) (lf 828759098526138390) (lf 3293455) (lf 3293455))) (node (node (lf 87046201075363972919787536) (lf 5771952152) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 99739700883462732043010058) (lf 9150611975841031946284) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870068535266164902) (lf 1103486372243030036) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227975) (lf 6494001601647080685604) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 3539325) (lf 972878686393663536) (lf 1089541)) (node (lf 26941055131661) (lf 8633941003393546321948) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 9371954901322555981888) (lf 1744981) (lf 1744981)) (node (lf 974931) (lf 8191120057635816423436) (lf 974931) (lf 974931))) (node (node (lf 1695903) (lf 11543085067) (lf 8560289163674697580624) (lf 1695903)) (node (lf 1387172460461703204) (lf 11543085096) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6241869901) (lf 8486529206778466173004) (lf 6241869901) (lf 6241869901)) (node (lf 17181868268) (lf 891813891221798932) (lf 17181868268) (lf 17181868268))) (node (node (lf 1302685) (lf 17046683659) (lf 1302685) (lf 1302685)) (node (lf 1630403) (lf 1008900880973856812) (lf 1630403) (lf 1630403)) (node (lf 7181492323) (lf 123159932829786) (lf 7181492323) (lf 7181492323)) (node (lf 3490077) (lf 7969885235038023893014) (lf 3490077) (lf 3490077))) (node (node (lf 2885984291) (lf 123151745466392) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921869) (lf 589876) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835916005) (lf 1103486373316771876) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375445) (lf 7969786163542802956324) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2751668229) (lf 105562176487448) (lf 8781623053369664536624) (lf 2751668229)) (node (lf 130304007577765) (lf 112160655638556) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232641372183) (lf 119852807929928) (lf 52232641372183) (lf 52232641372183)) (node (lf 991349) (lf 7969885229540465754124) (lf 991349) (lf 991349))) (node (node (lf 14026940557) (lf 119852807815179) (lf 14026940557) (lf 14026940557)) (node (lf 135252279607446) (lf 112155286896680) (lf 135252279607446) (lf 135252279607446)) (node (lf 69825364451415) (lf 14227783764) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249067257) (lf 8191291198819703324692) (lf 17249067257) (lf 17249067257))) (node (node (lf 10805813397) (lf 4832165912) (lf 10805813397) (lf 10805813397)) (node (lf 125358554316994) (lf 8043699245025388494892) (lf 125358554316994) (lf 125358554316994)) (node (lf 15638241507) (lf 9371972933313251541088) (lf 15638241507) (lf 15638241507)) (node (lf 3195179) (lf 8560027928508030550048) (lf 3195179) (lf 3195179))) (node (node (lf 55528894341157) (lf 1035953265466703896) (lf 55528894341157) (lf 55528894341157)) (node (lf 6376005711) (lf 1026937269984591924) (lf 6376005711) (lf 6376005711)) (node (lf 130307900137643) (lf 1103500669920936016) (lf 130307900137643) (lf 130307900137643)) (node (lf 3318163) (lf 8560199067492894195748) (lf 3318163) (lf 3318163)))) (node (node (node (lf 81000834017446539126980612) (lf 954848891969896476) (lf 972891881070067792) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 10469687324) (lf 4228243495) (lf 4228243495)) (node (lf 53332287332425) (lf 15301640264) (lf 53332287332425) (lf 53332287332425)) (node (lf 2040055) (lf 7305586274501646270484) (lf 2040055) (lf 2040055))) (node (node (lf 29139004465171) (lf 1026937269984591883) (lf 29139004465171) (lf 29139004465171)) (node (lf 17114341567) (lf 1008922871206674472) (lf 17114341567) (lf 17114341567)) (node (lf 1144037465621381278) (lf 9371972926716181774420) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3383707) (lf 8560009908611962896406) (lf 3383707) (lf 3383707))) (node (node (lf 1302679) (lf 1144008871808172056) (lf 1302679) (lf 1302679)) (node (lf 113263053914246) (lf 1026915279752052780) (lf 113263053914246) (lf 113263053914246)) (node (lf 128108608643239) (lf 136354877866086) (lf 128108608643239) (lf 128108608643239)) (node (lf 3473717) (lf 909828290536620064) (lf 3473717) (lf 3473717))) (node (node (lf 1324114368224616482) (lf 1008892084880736284) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 16040714439) (lf 1117012562409111604) (lf 16040714439) (lf 16040714439)) (node (lf 7315497005) (lf 7969660049559096819724) (lf 7315497005) (lf 7315497005)) (node (lf 3228009) (lf 972878685722574886) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 9518817198302440800260) (lf 3449251) (lf 7969786166841337839658) (lf 9518817198302440800260)) (node (lf 90068884478223274941366282) (lf 918820090991247388) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 7822338327135587500096) (lf 1728595) (lf 1728595)) (node (lf 140203773452495) (lf 8560027917512914272268) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 385055) (lf 136348502523944) (lf 8191291226307494019142) (lf 385055)) (node (lf 11215908654132681310224) (lf 9371999917527620468764) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 104576584825608357357961290) (lf 1144026463994560588) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9187586568371679461560) (lf 8560027921910960783380) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1252047977422446610) (lf 15033491552) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 141300197744817) (lf 1144039658134208552) (lf 141300197744817) (lf 141300197744817)) (node (lf 123709622460577) (lf 15301640278) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277077) (lf 7969786155846221561878) (lf 3277077) (lf 3277077))) (node (node (lf 106113677893777) (lf 589848) (lf 106113677893777) (lf 106113677893777)) (node (lf 129206509478091) (lf 9150638997438796218412) (lf 129206509478091) (lf 129206509478091)) (node (lf 57731273498697) (lf 936830094608564244) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457353) (lf 7969741127546529169444) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409392645) (lf 3441023) (lf 8191210149419573297200) (lf 1409392645)) (node (lf 11068262641749675245580) (lf 981870486714122268) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12544308436063486623764) (lf 128655746220096) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1007667) (lf 7969786150348663422988) (lf 1007667) (lf 1007667))) (node (node (lf 139277) (lf 116553870114827) (lf 139277) (lf 139277)) (node (lf 12819308711) (lf 4832264232) (lf 12819308711) (lf 12819308711)) (node (lf 6510321693) (lf 126457528238156) (lf 6510321693) (lf 6510321693)) (node (lf 14093884496544902529086) (lf 7305766418486741418004) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1794205) (lf 954848888546885656) (lf 1794205) (lf 1794205)) (node (lf 13624729795) (lf 1144008871808237612) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 8634103167064992415834) (lf 15369789603) (lf 15369789603)) (node (lf 3244321) (lf 7969930271034297679894) (lf 3244321) (lf 3244321))) (node (node (lf 11208532131) (lf 136347495612440) (lf 11208532131) (lf 11208532131)) (node (lf 14027432139) (lf 112155958018100) (lf 14027432139) (lf 14027432139)) (node (lf 136355080093924) (lf 1103512761596231716) (lf 136355080093924) (lf 136355080093924)) (node (lf 3490133) (lf 891813892295540772) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1188972293469110276) (lf 9060401176) (lf 909831590682116158) (lf 1188972293469110276)) (node (lf 1062946280693907620) (lf 8043735265026314502172) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 103367511405016791359471638) (lf 704584) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2040053) (lf 7969903243938975268876) (lf 2040053) (lf 2040053))) (node (node (lf 936845490254913676) (lf 589835) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1564843) (lf 589864) (lf 1564843) (lf 1564843)) (node (lf 69825364418591) (lf 8412697198885266473044) (lf 69825364418591) (lf 69825364418591)) (node (lf 17249018049) (lf 8560262109091584475156) (lf 17249018049) (lf 17249018049))) (node (node (lf 87971467526284) (lf 327704) (lf 87971467526284) (lf 87971467526284)) (node (lf 1026937276964814980) (lf 112161729380396) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 15906676901) (lf 128657893703776) (lf 15906676901) (lf 15906676901)) (node (lf 3391789) (lf 7674593220167616217120) (lf 3391789) (lf 3391789))) (node (node (lf 125905692565667) (lf 15435874328) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731147) (lf 1144030862041055284) (lf 7449731147) (lf 7449731147)) (node (lf 129207851638955) (lf 1103509466953613406) (lf 129207851638955) (lf 129207851638955)) (node (lf 3440993) (lf 8560262117887677497380) (lf 3440993) (lf 3440993)))) (node (node (node (lf 112710479126669) (lf 1026906483658555403) (lf 999917876880851032) (lf 112710479126669)) (node (lf 11879702695) (lf 8412697168098940895260) (lf 11879702695) (lf 11879702695)) (node (lf 48933972287513) (lf 1117021358502264904) (lf 48933972287513) (lf 48933972287513)) (node (lf 2039929) (lf 8781325800401094754324) (lf 2039929) (lf 2039929))) (node (node (lf 29139004465157) (lf 123154362794070) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564847) (lf 1117009263874179112) (lf 1564847) (lf 1564847)) (node (lf 53332690018337) (lf 9371999948313946046548) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260681) (lf 828752501456273430) (lf 3260681) (lf 3260681))) (node (node (lf 14966579351) (lf 125351036878872) (lf 14966579351) (lf 14966579351)) (node (lf 1035941177349128326) (lf 1144008871808516140) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805324288199) (lf 139653681234026) (lf 135805324288199) (lf 135805324288199)) (node (lf 3277119) (lf 1044936279357980704) (lf 3277119) (lf 3277119))) (node (node (lf 127005338427555) (lf 10469310492) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535523156041) (lf 15033172020) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906676941) (lf 6272568601973985820684) (lf 15906676941) (lf 15906676941)) (node (lf 3441003) (lf 7305766428382346068006) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 972878685991010346) (lf 1597573)) (node (lf 129204227498147) (lf 1026906483658752028) (lf 129204227498147) (lf 129204227498147)) (node (lf 5839151171) (lf 8043735284817523802176) (lf 5839151171) (lf 5839151171)) (node (lf 1076488969238724782) (lf 7453232280287582666764) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1187975) (lf 94562832187403) (lf 8560262136579375169606) (lf 1187975)) (node (lf 864788446912544912) (lf 864785690750451752) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765696389844703002698) (lf 119860458373196) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1007707) (lf 7674593213570546450452) (lf 1007707) (lf 1007707))) (node (node (lf 2214797335) (lf 15301927012) (lf 2214797335) (lf 2214797335)) (node (lf 141300197695649) (lf 16643981352) (lf 141300197695649) (lf 141300197695649)) (node (lf 1013431976446263456) (lf 15704342614) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277079) (lf 936849887629803542) (lf 3277079) (lf 3277079))) (node (node (lf 864779649745649808) (lf 1144026463994478616) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 129207314800843) (lf 9372062976718496792620) (lf 129207314800843) (lf 129207314800843)) (node (lf 57731273269289) (lf 1103512760522489876) (lf 57731273269289) (lf 57731273269289)) (node (lf 3342667) (lf 7305676355290286866468) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074117765) (lf 9059893259) (lf 7969885249331675054128) (lf 11074117765)) (node (lf 11068532859376786243596) (lf 10469572636) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 119311307530389) (lf 112155958018120) (lf 119311307530389) (lf 119311307530389)) (node (lf 111830139851395718072385586) (lf 909828289194442764) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 270353) (lf 125351036878859) (lf 270353) (lf 270353)) (node (lf 16577405095) (lf 123151745187880) (lf 16577405095) (lf 16577405095)) (node (lf 1826911) (lf 9371999943915899535436) (lf 1826911) (lf 1826911)) (node (lf 140204310388959) (lf 7453376399873705295892) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 119857371906194) (lf 1035913683047514136) (lf 119857371906194) (lf 119857371906194)) (node (lf 15235375299) (lf 105564659515436) (lf 15235375299) (lf 15235375299)) (node (lf 15772442819) (lf 126458467762266) (lf 15772442819) (lf 15772442819)) (node (lf 3309861) (lf 8560262110191096102934) (lf 3309861) (lf 3309861))) (node (node (lf 15235080355) (lf 1117012562409111576) (lf 15235080355) (lf 15235080355)) (node (lf 15906513101) (lf 1035940071326974004) (lf 15906513101) (lf 15906513101)) (node (lf 61030211084363) (lf 1103490771497566246) (lf 61030211084363) (lf 61030211084363)) (node (lf 3490135) (lf 1071957877390688292) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1188989886728962064) (lf 1105944) (lf 936857586492899398) (lf 1188989886728962064)) (node (lf 1433647) (lf 8634031075386093895708) (lf 1433647) (lf 1433647)) (node (lf 66526426882133) (lf 1026940568519524424) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523817079) (lf 7969930265536739541004) (lf 8523817079) (lf 8523817079))) (node (node (lf 5570207763) (lf 981896874993221643) (lf 5570207763) (lf 5570207763)) (node (lf 69823350956063) (lf 1008918473160097832) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025195679) (lf 9150566961834990714964) (lf 123710025195679) (lf 123710025195679)) (node (lf 3187075) (lf 6125039690877872898070) (lf 3187075) (lf 3187075))) (node (node (lf 6375612447) (lf 94562832187416) (lf 6375612447) (lf 6375612447)) (node (lf 56630151028807) (lf 8043735273822407524396) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029942616103) (lf 139653010145376) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522861) (lf 828755800662294560) (lf 3522861) (lf 3522861))) (node (node (lf 1026915284114751620) (lf 17046683672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027448523) (lf 126450683002932) (lf 14027448523) (lf 14027448523)) (node (lf 1062978719843958954) (lf 6124985642184786214924) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3375461) (lf 828759099599880230) (lf 3375461) (lf 3375461)))) (node (node (node (lf 112711552835717) (lf 105562176487464) (lf 7674737351848366751806) (lf 112711552835717)) (node (lf 12819226795) (lf 8412724189696705167388) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769369) (lf 954875276960628812) (lf 66526963769369) (lf 66526963769369)) (node (lf 1693419988130267224) (lf 828750302298767380) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 117108525670533) (lf 1106006) (lf 117108525670533) (lf 117108525670533)) (node (lf 17114325167) (lf 128649974693928) (lf 17114325167) (lf 17114325167)) (node (lf 12986944728738600517712) (lf 1008926169741606998) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195149) (lf 8191093041535610290198) (lf 3195149) (lf 3195149))) (node (node (lf 35736342732825) (lf 139646432870424) (lf 35736342732825) (lf 35736342732825)) (node (lf 5973286983) (lf 119858310889516) (lf 5973286983) (lf 5973286983)) (node (lf 127008828350631) (lf 666609718516678668) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375425) (lf 8191246169420499304480) (lf 3375425) (lf 3375425))) (node (node (lf 26940786663461) (lf 774704902646890524) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750395921) (lf 1117018059967332404) (lf 53331750395921) (lf 53331750395921)) (node (lf 1957999) (lf 7674521151578461880332) (lf 1957999) (lf 1957999)) (node (lf 3162479) (lf 8191246172719034187814) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 8781587019075087368230) (lf 548869)) (node (lf 7046766631) (lf 8264916049926136627228) (lf 7046766631) (lf 7046766631)) (node (lf 123709085573325) (lf 1117021358502264884) (lf 123709085573325) (lf 123709085573325)) (node (lf 13503516619794991923246) (lf 8560009903114404757516) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 918828892453732493) (lf 9060401192) (lf 8560262132181328658494) (lf 918828892453732493)) (node (lf 1450033) (lf 9371954881531346681884) (lf 1450033) (lf 1450033)) (node (lf 15034163412) (lf 8634031101774372962380) (lf 15034163412) (lf 15034163412)) (node (lf 141303956185305) (lf 8781370836397368541204) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 116558702747780) (lf 1026940568519524363) (lf 116558702747780) (lf 116558702747780)) (node (lf 175926223028256) (lf 14630469672) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025179345) (lf 1144034160575987798) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211535) (lf 7674593214670058078230) (lf 3211535) (lf 3211535))) (node (node (lf 53330676293657) (lf 1053947873035026456) (lf 53330676293657) (lf 53330676293657)) (node (lf 12101532535098593321030) (lf 9371954890327439704108) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 9076870068535266394278) (lf 1103472078591655956) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3547567) (lf 8191327234213792120864) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3441021) (lf 891813893100847152) (lf 1597587)) (node (lf 1053937981860438178) (lf 864776896133988380) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14698569923) (lf 8486511185782886891584) (lf 14698569923) (lf 14698569923)) (node (lf 958547) (lf 7305676342096147333132) (lf 958547) (lf 958547))) (node (node (lf 1433735) (lf 981879282806915083) (lf 8560262138778398425162) (lf 1433735)) (node (lf 105564995944592) (lf 1008900880973791272) (lf 105564995944592) (lf 105564995944592)) (node (lf 122060489244874) (lf 123158993305676) (lf 122060489244874) (lf 122060489244874)) (node (lf 2105589) (lf 7674638249566820237332) (lf 2105589) (lf 2105589))) (node (node (lf 5972893717) (lf 15704342539) (lf 5972893717) (lf 5972893717)) (node (lf 1153027619828400288) (lf 918828887084269612) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6913040483) (lf 1144050653250650198) (lf 6913040483) (lf 6913040483)) (node (lf 3391773) (lf 7674701301061115166742) (lf 3391773) (lf 3391773))) (node (node (lf 1008911880453062800) (lf 1117009263874179096) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1053962173263995074) (lf 5771952180) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 13282128667113555558440) (lf 972865488697360416) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3211601) (lf 7305703376888051138596) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1237127) (lf 9060024344) (lf 8560226095687728234544) (lf 1237127)) (node (lf 130303739125925) (lf 8412634117704157593628) (lf 130303739125925) (lf 130303739125925)) (node (lf 52232775720983) (lf 1008922871206674504) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023635) (lf 7453340366678639755276) (lf 2023635) (lf 2023635))) (node (node (lf 5436219409) (lf 1144019866924613643) (lf 5436219409) (lf 5436219409)) (node (lf 104465954029718) (lf 1008911876090232872) (lf 104465954029718) (lf 104465954029718)) (node (lf 53332690001951) (lf 1008922871206690900) (lf 53332690001951) (lf 53332690001951)) (node (lf 1153061708849987774) (lf 7674755343157132083220) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1279072873855819788) (lf 94560953106456) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 14295867525) (lf 11543314476) (lf 14295867525) (lf 14295867525)) (node (lf 13134604255219359170596) (lf 139652607492186) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3309863) (lf 7305649331493499338784) (lf 3309863) (lf 3309863))) (node (node (lf 29140078370853) (lf 15033171992) (lf 29140078370853) (lf 29140078370853)) (node (lf 1695823) (lf 116554004594740) (lf 1695823) (lf 1695823)) (node (lf 109412288167125515646877738) (lf 1103509464806129726) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3440987) (lf 8191246171619522560036) (lf 3440987) (lf 3440987)))) (node (node (node (lf 42334217805837) (lf 774704900767711243) (lf 936859785516154954) (lf 42334217805837)) (node (lf 3154468903) (lf 1026906483659030556) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882121) (lf 1117015860944044104) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986798679) (lf 5903633724897170210836) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 13690830859) (lf 14161207443) (lf 14161207443)) (node (lf 1581247) (lf 1117004865827602472) (lf 1581247) (lf 1581247)) (node (lf 1008928926708908190) (lf 9150593983432754987092) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3318163) (lf 7674566193072293806102) (lf 3318163) (lf 3318163))) (node (node (lf 10805829783) (lf 1053936877918584856) (lf 10805829783) (lf 10805829783)) (node (lf 12027736550504854519879) (lf 9150539918246993887276) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 108203214755541699262988326) (lf 136354743648356) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3326257) (lf 7969786161343779700768) (lf 3326257) (lf 3326257))) (node (node (lf 56627600613411) (lf 85766739132444) (lf 56627600613411) (lf 56627600613411)) (node (lf 14966972619) (lf 1026940568519524404) (lf 14966972619) (lf 14966972619)) (node (lf 7315742765) (lf 7305577262904345001996) (lf 7315742765) (lf 7315742765)) (node (lf 3539301) (lf 891813892429758502) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 286739) (lf 3375481) (lf 8781695105466144456742) (lf 286739)) (node (lf 7046832169) (lf 94568469331996) (lf 7046832169) (lf 7046832169)) (node (lf 114912791199888) (lf 1144050653250650164) (lf 114912791199888) (lf 114912791199888)) (node (lf 131407411994799) (lf 7305649320498383061004) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 385041) (lf 126452897726504) (lf 8560199086184591867974) (lf 385041)) (node (lf 35737416605713) (lf 8634112140179386712092) (lf 35737416605713) (lf 35737416605713)) (node (lf 136354476007636) (lf 1053954470104973388) (lf 136354476007636) (lf 136354476007636)) (node (lf 9445854497302812360920) (lf 7305649324896429572116) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1252017190694215698) (lf 1144034161180262490) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 106115691389089) (lf 1035953265466703912) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025113761) (lf 1117015860944044118) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326223) (lf 7010555464011580047382) (lf 3326223) (lf 3326223))) (node (node (lf 106113677910173) (lf 119852807815192) (lf 106113677910173) (lf 106113677910173)) (node (lf 99740291179273090748661770) (lf 9371972904725949218860) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870067985174806694) (lf 1103492969312894996) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260743) (lf 828753601907441700) (lf 3260743) (lf 3260743)))) (node (node (node (lf 106501) (lf 3359103) (lf 1044936280431722544) (lf 106501)) (node (lf 24741897609229) (lf 105563585773596) (lf 24741897609229) (lf 24741897609229)) (node (lf 51133264076821) (lf 125357211287616) (lf 51133264076821) (lf 51133264076821)) (node (lf 974899) (lf 8560054939110678544396) (lf 974899) (lf 974899))) (node (node (lf 1695919) (lf 9060286516) (lf 8781695128555888640080) (lf 1695919)) (node (lf 1387172460461703188) (lf 1116987273641295912) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6241869853) (lf 8634103159368411021388) (lf 6241869853) (lf 6241869853)) (node (lf 2089087) (lf 936849887495585812) (lf 2089087) (lf 2089087))) (node (node (lf 14698143901) (lf 85764591550488) (lf 14698143901) (lf 14698143901)) (node (lf 1663171) (lf 1053936877918650412) (lf 1663171) (lf 1663171)) (node (lf 15504023779) (lf 9150593986731289870426) (lf 15504023779) (lf 15504023779)) (node (lf 3522845) (lf 8191246163922941165590) (lf 3522845) (lf 3522845))) (node (node (lf 2886000675) (lf 125351037157400) (lf 2886000675) (lf 2886000675)) (node (lf 12249124504285802504266) (lf 136347495497780) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 136355080093924) (lf 1103503965503078436) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391829) (lf 8191147092427720228900) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4899151889) (lf 9060286488) (lf 8560289146082511536176) (lf 4899151889)) (node (lf 130304007577741) (lf 9150503880653881835548) (lf 130304007577741) (lf 130304007577741)) (node (lf 65426780905495) (lf 123151745466440) (lf 65426780905495) (lf 65426780905495)) (node (lf 958565) (lf 8191246158425383026700) (lf 958565) (lf 958565))) (node (node (lf 11879587985) (lf 123154362794056) (lf 11879587985) (lf 11879587985)) (node (lf 135252682260630) (lf 116553870278696) (lf 135252682260630) (lf 135252682260630)) (node (lf 69825364451407) (lf 1117009263874195540) (lf 69825364451407) (lf 69825364451407)) (node (lf 17249067233) (lf 8560226080294565445652) (lf 17249067233) (lf 17249067233))) (node (node (lf 10805813389) (lf 116553870016536) (lf 10805813389) (lf 10805813389)) (node (lf 116561924341892) (lf 8265060173910305767468) (lf 116561924341892) (lf 116561924341892)) (node (lf 15369789605) (lf 8634112177562782056544) (lf 15369789605) (lf 15369789605)) (node (lf 3244331) (lf 6494001599448057430048) (lf 3244331) (lf 3244331))) (node (node (lf 55528894275589) (lf 15301640216) (lf 55528894275589) (lf 55528894275589)) (node (lf 7449747535) (lf 1053958868151468084) (lf 7449747535) (lf 7449747535)) (node (lf 131407411962059) (lf 972891876976427088) (lf 131407411962059) (lf 131407411962059)) (node (lf 3342687) (lf 7969930278730879074340) (lf 3342687) (lf 3342687)))) (node (node (node (lf 86321394720901) (lf 954848888546885643) (lf 999913478834339920) (lf 86321394720901)) (node (lf 7449468967) (lf 1116978477548617756) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769429) (lf 1144039658134208584) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114783975) (lf 7674521155976508391444) (lf 17114783975) (lf 17114783975))) (node (node (lf 29139004497941) (lf 14227767307) (lf 29139004497941) (lf 29139004497941)) (node (lf 17114341567) (lf 1026937269984591912) (lf 17114341567) (lf 17114341567)) (node (lf 1144036915530023070) (lf 126458065109076) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3178761) (lf 8781370837496880168982) (lf 3178761) (lf 3178761))) (node (node (lf 1564831) (lf 112155286732824) (lf 1564831) (lf 1564831)) (node (lf 1035941177349128326) (lf 1053936877918928940) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805726957799) (lf 139653412798566) (lf 135805726957799) (lf 135805726957799)) (node (lf 3506485) (lf 936849888300892192) (lf 3506485) (lf 3506485))) (node (node (lf 1324114368627277863) (lf 1026906483658653724) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 16040845519) (lf 1144034160575987764) (lf 16040845519) (lf 16040845519)) (node (lf 15906726117) (lf 8191020978444014092300) (lf 15906726117) (lf 15906726117)) (node (lf 3309929) (lf 999900283486847014) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 8560081977201117233194) (lf 1106053)) (node (lf 10994736874783114616842) (lf 954848888547082268) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 5839167571) (lf 8043699256020504772672) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 6272640659568023879692) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 647199) (lf 139647037456424) (lf 8560226107782356140102) (lf 647199)) (node (lf 11215908654132547092496) (lf 136349911810076) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 12765696389844770185298) (lf 8265123241897275113548) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 9445854496202495295672) (lf 6494001592850987663380) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 86871553228934) (lf 15033171979) (lf 86871553228934) (lf 86871553228934)) (node (lf 141300197744801) (lf 1053968763756265512) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345441441) (lf 1144039658134208598) (lf 141302345441441) (lf 141302345441441)) (node (lf 3162391) (lf 8191147084731138834454) (lf 3162391) (lf 3162391))) (node (node (lf 123705863938193) (lf 136347495497752) (lf 123705863938193) (lf 123705863938193)) (node (lf 129206375243971) (lf 9371999926323713490988) (lf 129206375243971) (lf 129206375243971)) (node (lf 57731273498665) (lf 1103500665894404116) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162443) (lf 8560036937906308562980) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483134469) (lf 3473791) (lf 8560145030894435418160) (lf 2483134469)) (node (lf 11068532859376786292772) (lf 1008892084880998428) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12544308438262509879316) (lf 136352327729216) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 811091) (lf 8191147079233580695564) (lf 811091) (lf 811091))) (node (node (lf 2214731789) (lf 5771788299) (lf 2214731789) (lf 2214731789)) (node (lf 12819308695) (lf 112155286732840) (lf 12819308695) (lf 12819308695)) (node (lf 6241820749) (lf 9150621000632472748108) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544902398014) (lf 7674701299961603538964) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1302675) (lf 85767678558232) (lf 1302675) (lf 1302675)) (node (lf 14161600707) (lf 7527136367765052981292) (lf 14161600707) (lf 14161600707)) (node (lf 15772475619) (lf 125358956118106) (lf 15772475619) (lf 15772475619)) (node (lf 3277089) (lf 8191291199919214952470) (lf 3277089) (lf 3277089))) (node (node (lf 11476967587) (lf 139646433148952) (lf 11476967587) (lf 11476967587)) (node (lf 114912724082829) (lf 981896874993221684) (lf 114912724082829) (lf 114912724082829)) (node (lf 16644907238) (lf 101166210785318) (lf 16644907238) (lf 16644907238)) (node (lf 3539285) (lf 936849888569327652) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1188989885655154692) (lf 123154362794008) (lf 936853188446388286) (lf 1188989885655154692)) (node (lf 1062946280693907596) (lf 8265096193911231774748) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1777753) (lf 136347495612488) (lf 1777753) (lf 1777753)) (node (lf 2007269) (lf 8191264172823892541452) (lf 2007269) (lf 2007269))) (node (node (lf 1204243) (lf 136348502523976) (lf 1204243) (lf 1204243)) (node (lf 1556650) (lf 136347495497768) (lf 1556650) (lf 1556650)) (node (lf 105785658228184424664121374) (lf 8486484175180238897236) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17248821441) (lf 8781623037976501747732) (lf 17248821441) (lf 17248821441))) (node (node (lf 1302559) (lf 136347495235608) (lf 1302559) (lf 1302559)) (node (lf 125358554316932) (lf 9150503889449974857772) (lf 125358554316932) (lf 125358554316932)) (node (lf 9003074085041039229092) (lf 9150639026026098540640) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440941) (lf 7969741125347505913888) (lf 3440941) (lf 3440941))) (node (node (lf 125905692565637) (lf 15704342552) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989319) (lf 119852807929908) (lf 6375989319) (lf 6375989319)) (node (lf 1071986469458690250) (lf 5534689831825006821388) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3490145) (lf 8560289139485441769508) (lf 3490145) (lf 3490145)))) (node (node (node (lf 112711552868493) (lf 10469212171) (lf 1044953873154637912) (lf 112711552868493)) (node (lf 12819243183) (lf 8634058096983858167836) (lf 12819243183) (lf 12819243183)) (node (lf 66526426865689) (lf 1144042956669141064) (lf 66526426865689) (lf 66526426865689)) (node (lf 13872496543863466164312) (lf 6051252713483388846100) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 46732801187861) (lf 123151745466379) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564831) (lf 1144030862041055272) (lf 1564831) (lf 1564831)) (node (lf 53332689952801) (lf 136353669906516) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293449) (lf 7305649325995941199894) (lf 3293449) (lf 3293449))) (node (node (lf 14966841503) (lf 126450682724376) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852103) (lf 8412697176895033917484) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805324288167) (lf 9372063010803357253738) (lf 135805324288167) (lf 135805324288167)) (node (lf 3309887) (lf 7305766425083811184672) (lf 3309887) (lf 3309887))) (node (node (lf 15503515811) (lf 1116978477548240924) (lf 15503515811) (lf 15503515811)) (node (lf 53331750412365) (lf 1117015860944044084) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906676909) (lf 828744804203675660) (lf 15906676909) (lf 15906676909)) (node (lf 3457387) (lf 7453376409769309945894) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 999900283755282474) (lf 1204359)) (node (lf 15772000427) (lf 1035913683047710748) (lf 15772000427) (lf 15772000427)) (node (lf 5839151123) (lf 116561118134336) (lf 5839151123) (lf 5839151123)) (node (lf 1144045712696787118) (lf 8560036924712169029644) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1302673) (lf 918828887084204043) (lf 8560289158177139441734) (lf 1302673)) (node (lf 105564995961004) (lf 94562832187432) (lf 105564995961004) (lf 105564995961004)) (node (lf 122610245066955) (lf 9150566957436944203852) (lf 122610245066955) (lf 122610245066955)) (node (lf 1007725) (lf 7969741118750436147220) (lf 1007725) (lf 1007725))) (node (node (lf 48930482233367) (lf 15301640203) (lf 48930482233367) (lf 48930482233367)) (node (lf 141300197630113) (lf 17046683688) (lf 141300197630113) (lf 141300197630113)) (node (lf 1153045214564909216) (lf 1117021358502264918) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3293463) (lf 972878684648833046) (lf 3293463) (lf 3293463))) (node (node (lf 1008894837821505680) (lf 1008922871206674456) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 129207314768067) (lf 918839882200645684) (lf 129207314768067) (lf 129207314768067)) (node (lf 66527500738633) (lf 1103490770423824406) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391821) (lf 7969759141945038684196) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1155205) (lf 9060024331) (lf 8191246178216592326704) (lf 1155205)) (node (lf 97318390292645) (lf 7822338307344378200092) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916693) (lf 1008918473160097864) (lf 14295916693) (lf 14295916693)) (node (lf 2023669) (lf 936849886958714892) (lf 2023669) (lf 2023669))) (node (node (lf 401425) (lf 425995) (lf 401425) (lf 401425)) (node (lf 16577405079) (lf 125351036878888) (lf 16577405079) (lf 16577405079)) (node (lf 53332690034775) (lf 136353133035596) (lf 53332690034775) (lf 53332690034775)) (node (lf 140204310257855) (lf 7674737328758622568468) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1286173) (lf 1053928081825431576) (lf 1286173) (lf 1286173)) (node (lf 14295867587) (lf 918828887084433452) (lf 14295867587) (lf 14295867587)) (node (lf 15772442787) (lf 128657491050586) (lf 15772442787) (lf 15772442787)) (node (lf 3162407) (lf 8560289131788860375062) (lf 3162407) (lf 3162407))) (node (node (lf 15235113123) (lf 1144034160575987736) (lf 15235113123) (lf 15235113123)) (node (lf 14027432077) (lf 1053954470104891444) (lf 14027432077) (lf 14027432077)) (node (lf 61030076604459) (lf 1103509463195516966) (lf 61030076604459) (lf 61030076604459)) (node (lf 3178841) (lf 7305766427282834440228) (lf 3178841) (lf 3178841)))) (node (node (node (lf 106507) (lf 196619) (lf 972886383511928902) (lf 106507)) (node (lf 3288719403) (lf 116558702215196) (lf 3288719403) (lf 3288719403)) (node (lf 48934106603545) (lf 14630469704) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121147495) (lf 8191327223218675843084) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 1008918473160097803) (lf 10134659219) (lf 10134659219)) (node (lf 1432179870104141854) (lf 1026932871938015272) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 140202833862863) (lf 9371927890719907987540) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195139) (lf 6493974572352735019030) (lf 3195139) (lf 3195139))) (node (node (lf 4228112407) (lf 918828887084204056) (lf 4228112407) (lf 4228112407)) (node (lf 56630687899719) (lf 8412670155297269645356) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273252903) (lf 9372063005305799114848) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178801) (lf 7305676353091263610912) (lf 3178801) (lf 3178801))) (node (node (lf 125355399856260) (lf 1144050653250650136) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027448519) (lf 128649974693940) (lf 14027448519) (lf 14027448519)) (node (lf 1071985919098699946) (lf 6272559594774731063308) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3391845) (lf 7305703377987562766374) (lf 3391845) (lf 3391845)))) (node (node (node (lf 112711552966797) (lf 9060286504) (lf 7969885257028256448574) (lf 112711552966797)) (node (lf 16040452267) (lf 8486511165991677591580) (lf 16040452267) (lf 16040452267)) (node (lf 66526426767385) (lf 8043735291414593568844) (lf 66526426767385) (lf 66526426767385)) (node (lf 141303956299961) (lf 7305631310497920057364) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 85771907383428) (lf 704523) (lf 85771907383428) (lf 85771907383428)) (node (lf 17114325151) (lf 704552) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517664) (lf 1026940568519524438) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244301) (lf 8560027923010472411158) (lf 3244301) (lf 3244301))) (node (node (lf 53328528777241) (lf 954868679756480536) (lf 53328528777241) (lf 53328528777241)) (node (lf 7047028807) (lf 9150566939844758159404) (lf 7047028807) (lf 7047028807)) (node (lf 135805726941351) (lf 1103463281961631756) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408193) (lf 8560181050895361425440) (lf 3408193) (lf 3408193))) (node (node (lf 2751782949) (lf 7527046286976412385308) (lf 2751782949) (lf 2751782949)) (node (lf 101553310987325458780586000) (lf 1144039658134208564) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 69826438324327) (lf 7969669056758351577100) (lf 69826438324327) (lf 69826438324327)) (node (lf 3244399) (lf 8560181054193896308774) (lf 3244399) (lf 3244399)))))))
set_option maxRecDepth 524288 in
private def p37994 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fc1e89234a4a30f24195924f86f60d92926c0bf07ae157c91a5245a48a026a925d19500d1492601180b0a48f09fc30f52458e12490e37980588e1f1c3c04d52418882121a91fc441091d48f608e8110a477027c05582a0a47316fc1c852378de61ea2172c6b105c948d6107837f235d48ce04d870b10021dd416f523181361c2c400877505c948be22691c0a3df04748f7522d8e0a026a915c1e303d5478e055861e8e8f478c3a352298a2a1042913c1ff00660152912c6f30ec5488e08e80bd040609848c1522182ae027c05586b105c60c041525183a3461f343a381e9001e00148c151a38dee1c7c8d1521f8d620b8a90ec8010ee9486e114829ca30b005404d91850dbd1d463e68750a433011c08b81730591485e06f9210a42b02bc20852138f4a1012908c04702ea045a905c04701be482a907c1b704ad4836023920b82ce045a3c9c77b0f25482618682a4a32b465404d5207807a0914902c1b703b11c1e383809aa4074774185520181960a728ffd1c5031147e605a91f8a3fb19d416951fb808a07628fcc06900ae47de37986fea3eb12a420d84bf092d47ce25f8d4ca3d702ac8f5421380c2084a8eac64d23a947c6146830aa3df02f40ac8189021e47b638d8734a3d7027c15251e98aa6077a8f3c0cf05491c0e3d5877b0e050db602583df065a0db28f2c75123c71f3438051e18196092c14e51df84ea0a928dbc0cb049646da8eec8130f011b9e37387aaa3b719e48ecc6a510222094411467b8c9a106423b84ab0cf51bae37587b4a3af104c27f51d58cba19e28e9c8330f8b20943e24813902a204a8e8c70d01351ebe41287ae8d6f199426286b6a32703248c951cf87c6187a417c831105e45528e6c3e30161472e051861e8e8b154c0ee46058e161d1404d860503e11d2e40e874aa3930cbc1d451c7835e158c0f84743901a1d0a8e2c7350de7203437951bd840646f28e1c3010529470604d9199022946fe068851503491d8632982ad22a619e23a6c74d0ec20a4a8dec03100a91bf640f86fca37745bc14946ed8dda1ada8dcc64d0dda45528dbc03d01011b8e04d87090dc61d0c0f751b580c206bc8d482150e8246ce40f874c864f066419351958e0a207437d473f817208c414946e98f261b9e04d86e90e1d1b7639f87470dba1b9c3778791232946c6384809aa35f026c38287090dba1b8c377878d232b465402c51ad901a1e328d5c7470f9a1e428d4c1af03d5469e195844d06d146964ea89dd0bfe275a8d1c0550006043a8d0c0690522467e37e8761903e1d828cec3dd0161466e8cc809aa32f465c04d471b901a1c6a8ccc71b101a1c228cbc70b223e043a3b2c6e70ec946560038364a327054c8b54717903a1c5a8c8c1cb1661463e01980bd023a463602a916d813645b4377518b81361c248c4c6e30e8607a28bfd17f0e7d461e40e873e8f1320743c45185903e1c1a398c73103151c7638e88010e89460e087805523031c5c8bfc81d0ddd45f63998711903e1c428bdc6e70e8d45e641987f3904a1fca8bbc27722eb032c15041e38e8e026c373870c83b7076c00d81e2a2e706bc0f45171852245be04d875f22db2074382516b807602028b4c4410205459e32e86b522cb431c33b516380960cb41b85161803a00a40ec515f8cc61ad4376c82f0dda208641086a4a2bb0fac27750c98cba43228adc1bd0c9519ee21987b50cf61bae3758818a2b319643565157896a05fc27f51558cba44628a9c8110ed320943b45151850e0c128a7c6dd0f4a10028a6c66706be11428a1c0af09d9140635285012286208a8a5c66d0caa1b541688692a293445c0155147830e0c1a8a2c7af228720943e951198d321ada3b5c2af0d4a44643b551418c9a19ea3d8c8150f611f0e3e188310e4944fe33486c48e471bac391513d8f5a44ee41887c28f7320c43dc5139902a1daa89bc1bf04fe089a89ac27b044d44ce27e8413902620543ea440b8816028c20951318d9a1a42897c65108b6105c218512d8032009c1a750f3866a43ca895c3e5066a0ea234bc6d30d2d44a604f80a309cd449e36886aca24b028c056819ea247012c1b651218f1e447e400871c8aeb15ac2ba864aa23b02a4015511b8d4a1f8488cc815104d445e0dc864aa22b012c1f2836ca2270f9c1d4511187de02c2887c0e3085544361f0910b82d6139a884c66b0d29441e1e48402834f027405281a28343069c04f81a0a20b195434b51038caa19a434951018a1e43fe1f08410a1fb033c15150fb819e43e618c82a4a1ef19a433785aea1eb09e431050f387ca0e82878c5190d5943be28686aca1db0f84208809f09d543ae36b86aca1cf0cbc87344e987be0dbe025832d06dd139627480ad09c943a60b5850f07c213aa873c3b507ba0e82872c3df06d9438e3528305104620943bf50e1895a1a741c585e5092a437e35287c3106220822e2c69d0bca0e2c2e250dd8c9a19e42a290db90221f7e41287dea1b31a7425685ed21af08dc86ac6a50eb2201c41450d38c8643462fc86aca19f1a74267849d07aa1aca866c69d095a0e2c24d50cb8952125a864c6790d6a431e40790c5906220ba861c64d0cc211ac33d50c181d204f285fd0bb19ca42f622e8d0ca177118c2378ccca17319342d284790cf942de2118425005542d6254869d097e106c24a46778c9a19da1c3c35f070d) (ReplayFast.packedGroup 6 0x45299fc7170df54cf60a08068a677098c18182dea67314dc2eb533784c64cd61819232a66749ac02b533189424302997c55b0c0d4cb60af810ea5bb17bc96e532b854202bc2074e55824e3952994c0d305414a9629f92a4a64f1244273532587c213b2844d325079a0f5c8445325a14a0f2c846433986720cdc32553238a2a102a990c277061a4c6298fd22d069d0c7e18f86aca63b09dc067831305394c6e0d5922722ff45fc0f4531981a60a9298bc0cf25e14c5637783cd0fb14c4e023817301614c4628781a4a61f154c2dc530d804a03fa985d1f700d54c263d58404a60f17c42ee530584f20a72981c27905411dd60238774a60302ac0ce52ff875601aa97ec31325f709dc8f352f982d2067297bc26b23614bd6067840ea5e7143c0d152f186260a92977c30d04ee0a92175c2eb01614bb613b817724e944460bb9110a5d7188430f85370bb94ba62f98258a5cf01141a74733831601ac37e8732a5cb48b41a952e383d6004c1b252d587de4b52970c3eb06e944461429110a5bf0fac1b752dd8a62177296dc7130dfd47168e2818aa5b30cb496bc3eb22454b5636092c0a5a739242af8e58a5a300a40ef40158222447c00a43c181920f02967c5530d1a16e2966c2510d590c4618886aca5970cb489152c983c24b1e0148350a58b1f6438786ef0f26498402c51ed89ea111c0c591ed02214b0e22681148e631f6439852c1850a188295fc50708214af61148084a577445c0f052b987da0dba95bc5f304a94ad61f680b0a56717c435652b1a2361522957c55306a518f63de863ca51344ec24a52798aa6076a92bc0cd077e0212927c32d06a549363a88214a47b17cc12b52398d4a48d63c28306a45b0ccc911c3310c9547e601e825107860212881c6cd22051d3612f822b035a1d3410a51b9904e1f5c27e519584c207f405c8037046246528dac0d10819469e06f8116a3431a342db43c188220f042074705818e1c128cac05f2341463e02f91948ddb1a64376460584de18128b3c0632469432e130924c8dd30f4437450c982b2463a418c063247120b61e991a690571a648dc482980be47e2412c6992191208e0ac9288903f012c93c481d82b248f240ac159244520361e5924e900f017c92b480584ce46d2401c69922cd172634d85c88b8f1a6c2e345c38d36170a2e0c69b0b81127634e849c89331a7424c44958d3a12522a3c64f0a8d1526327854880db017c036421580c20852034c05f00d10e3e031838e871b018c1c6406b80be01aa158c65305610abe32982ae8567194c15944358ca210d221cc651087110de32884368867194421942ad8ca60ab21c8c063072119e632686788d671a64359449b8d3a126a24bc69d092d200634e90ca8cfb193433e44318ca210c235ac6990d69085e03082168a97193c2a545438c9e150a2a2c64f0a891eee40a87ba8fc320543f047fd904a208a3cfc8250f3d1d5641287548e4f209439346e1901a1b823f6c80d0fd91cee406873a8e27203438947d9903a48b236dc81d0db51e5e40e87fc8f0f20743cb47858f0e1e123b8c7870ee11d763c3875c8e5f1e1c39747d78fb21f5a3e5c7d90f951ef63ec87bc8f6b1f643da47a38fb21e8a396c7d90e591fde40387f68fd7201c3f547a1900e1e823cac8070f291f8e40387e28dcb20c437247f190621fc23f4c8310fd11dee3bd88048f9f1dec3e747ab8ef61eaa3e6c7cd10051fbe3e687ee8e7b1f3439e47c190021f0239bc8010e6d1b7e40f86de8e73207c39c46a5905a1a92413c82b0d49208e41186a4901720a43524809904e1a9231ec80b0c791b96404863c802b1b9400a46e18dc2005236fc6df00291b6e36d8014a3ff02f48ff52ad87be0dca8fac69d23e91ade34c86b6a263195489846978caa1a5a884c6552211439602590e4a203034488045578cae155a0fdc04903f51a3e32a868e888719642214117808e045a348c6550d211a5632a86948d271954349437180960dc288ac33522294aae36786aca55317d435652a78252062a8ffd1ff00a94a9629e802aa5470efc20752a18eda1d664038758a37b02fc8de43c1878243c294dc0830102067c94d819ca53f17e412a529d84c6030c1818290a5371b5c868510d8a1e443293ec55306a11c1693e83cd09ee1c1440e87a508054a660b5850b033d0dd60258374a52f142c94ac16b09d94a4e89284eca5230344207528fa3461dde3e68776a51b057c8c14b6b898a2daa3cec77b0f394a2e02f80b9046200dc034528981b20464087528784b24a1606582a4a50705c493a528181c200aa93fc1cb21b91dd60b380b08e17027c05184ee8137026c38588010eea0b8a8f1c0ad23c549f606383cd013549ee385809aa4f3034c93bc3df016149d6069927387c202c28cad19500d949c613c82a48e2b200438a526f84520a4a936c0612381453e04d914f0e0948be06b922ea4d71e2437746e980c61ba49284373809215e41b9470d81361c343e688030d621822934d1ed031948e61959238a2e7099c8b952678f161e6640f8798a4cb09cc058519981361c1440e86ef00b20014915478d81364664088470981361c14384881d101a1bbc3c6926380ae49860038362a4bf2c6458d85ff163d497602482750161496e05180af05414966141861ea49349241d45257805e01b292ac0a30549494e379874ea46b)) (q (ReplayFast.packedGroup 6 0x233a426c8c100a621327aac0a5013a069405484111ea95396052809d034a012c423888b10fe21f40c394c91ef20dfc7c254e3814e02741524f5980923d641038f8a90db0bb4192486990d221b2a70c0491d0a081c73c4f5580923d541038f849f270124a70820d040e3e4aa70c049200a07fc7e854d9849a1ab242dc85b109e0d7c42a54c78152027420894c729b1537e0248fdd04123e3aa6ec20303fe3e8aa6cc0491fd6029c052809d034a0a94a6c902b29b7080c42354d9808e3c7408e8f6ea9af14bc2c554d58096534e0ff8fb4a9a3012c1019026a99f005c01081dea99b199c31e914ca99741bca64c0a9013a1042a63c049008e0bbc16353c781e64f1a931c6f50f1e0dec931533b82b64ceaa62c6dd03d5530e0b68116a98306aca5fc26f03d552f61f68374a97702b405181a4a973183429b8584a96f09ec12182a0a96b0eeca59c32f074152c633886c4a95f099405c91b085cb058c13882e4a7f3097c9fc54ad82c24742a55c33d0c9552a604e832f008600aaa53c26703e152960af8114a9474ddc33e54a183361024290549f87d2173c19e83a2979b1b3c330865b179a340c26d82f90d8d2f3617c8bcca93b4dd42904bcd8cc218b432d865f1a321b3c36386c509c2137c2fe86170c16347424888fd05ae08445e68c91219a1714a4dc7f70f912f360588409179a089c03b85f923920f125e6c02503ee25d608b82ce916722cc4ba893b01e629624bac0ef01ee2682459c975143a03c45e6486d908a214c07b884a90d322cc43480f310d922ce07880ef1165526602480b08f8720443ef8542828f1f0c0a354978cbe19daa4ac66d0b661a3aa49c639056152462948542a91f18b43179454a91b19c4a26c2ef2899522e0b493f4a913197433b53b78aae01149db43b390161e841d95487a2721f849d582aea90b12a42608494a90717e403f8256a90317ac0e4828d047951fe7ed8fe90b7e3fcaa3ec6d50d2151ee3268479096a4d72a3cd0211c8a08b48175477897203c4a2c54758392152aa39c32b230951c697f84fea8df1ed4218546d896e4d72a35c38b216951a62fe86b4a8cf0abc3b8881b228151962a294638fc61db2a30c5290a89517e1c585c0a8bb0e2c24a545b883210caa2cc41708be10caa2bc38b0b8d51562199453855e51463b887b6a89f00bc02a544d8da21b1aa25c5690c95512640587e30a85511e3fb85c2a68f0f449a35445a6da170aa21c4c1092d51063758432a7134e24404543fa76a10c2a1ec64d0cee20443ef87fd0c621512a1dc27b037607eaa1cd181021d50de13a942aa86b00fc04254338c5618dc228515f8d32179c2ff915ea8631a9c0df864aa85f1f143e984fea85b018412f91d0a85706d40fd526787a20cac1b49267072150a60d586daa84f0f54195856306d1509603183d30fb1508e1078ff0a84309b40b191b083a307fc0d581d0a83f032c1208084a83b198c35a541b819e50660b480b0a82f0ee43565415819e504e0b580b0a82309cc150540f87be103aa06c319061e40ca417c82f101d502e86d8678a81314a42a45407808a4b92999d33306c550166f681211bad474e8e98496a807046c0938f14a80303440648deaa7ff08ac10953fd805e0eb403553f9845a4fe29fdc04102054fe603491e5042548de91b8400a7ef47dc03452ff8fae209a81ac0b5005e40d4287840d027e4bfa9fac27d01614fce2f885d8a7e3439c6f44355865a00fc1e180850bee0d529f7c6df0de1494e9298212a7db08b40d78212a7d701148f453e9808a00aa9f3c6cf0d854f9629c93e38ce6192a9f0c25f035a08ac10a53df87b2156c1b253bd87ca4ef28cdc1592336044a9eec4b109fa1f4c3d78438a7b7170c9ecc2d927af084416b42a7849e032c042429f854e028414f53d5a2721e029e9c2e705ad4f4626786030d654f3e03f8154a79b302c56085a117f54f2e86286b2a793149c2a253c7882e116421953c589fe4f0e3eb8838820f1b543564101820e006408053c189064eba9dfc3ef0c414ef619a8374a7771f843fa43578c7215221a6c34d003a0d5a9dcc0cd01094ede197834ea76b1ed441353b389824ec625484fea75f108422153ad8bc64d829d5c6390a854ea63d787df0a8618dc21853a7896e0ec29d2c4cd09394e8e32e85310732129c2eb85fd097a1aca9d0c80b0fee171a9cfc6490aae0114198834ea73b1fc43a9538d88ba4e34219539b8a62175a9ccc19906454e5e1cc84a6a72b1cb441353938fa613f29c8c53500554e3e2608498a71b1ed49c5c81922814e263d88432a70f19748a053858cae4aa29c1c1870a094dfe9bf82aea70314d4299802aa6b712d49ad537f8c5e45029bec3f309f94dee2378430a6f31084253535589564d529bbd1dd060d4dd60cb819101614dce07b8148a6e31d7411d536f88ba4d729b6c7f710154dae10f85d8a6d31a943149140a6cf476433b5365843e0b5a9b1c1b7044d4d86031806126ad4d7e36386c505ae09fc1f7861ca6bb47648a0535b80be060c0a35359a3ea1f1c4099140a6af14a42e353558832126a9a9c791235a45ec8d8800b03d54d4603183d50fb14d3e06480b0a69b00640ec534b807e020a979c04103bd40d606892f29e1f058c0b08f0e9e2f40d40af8f16a693083c9a3c32b06fe4d161b2926b00b14d0e0b580d124e54d06226882d2242) (q (ReplayFast.packedGroup 6 0x3b042858e7f023a3b14756868d00923a6c430848b107a0d1442a88590cc219dc408880f0fbe1ee4a1984510a8e107420f803303564fbc913480380960e0c76280491d36008c00b83510aa6542474741b3809606c476180471cda5324283850f1d82048442a846708b6218442993c12a5506c6054809d06f60dfc1be81b11daa3b3c95f8ed8836316340d894c90365113e101888a83670dec0d9444b90ae014c44541b38366247474841b380923a740ff888a83630df41bf837b008e3b3442d8eaf1d961a342858e81017a3d546c88d9500923a740238e6f10aa20f4430835f0896113c1ad8677101e06c40d9826f04da3b4475b880310c5216e05480a50096012402385070a1e39c4741811d10b623d49d7844309de191c32495070b1d54ae05480a5013a007c09e92a302a923d602492af11ea211a766d4f91da63b34a94c5132a4f548ca92c3bd0d59548e054809d081d1b9625194b4836705648e8917b03e106c60d981b10dc9546e3c791ad223e46c400481108b1b13c42c651ff8a52178c2a249018a5e155a460c0a7013a16e42fb82a0910309848c5458d918222042c8858d10960084480837d2a3619f440c87d70a0613f425a923f23fd54863cc8740aa3f149c2a154e784da460a8ffc0a9014e0274024804708223cd48008fcf023a056401981ff23fe0c04a7380492002011ca8ec8151e69546e480837d11021634425887d0152027402480210822400491f8fcf03fe225291fc55325e5240643e8901109602a404e804b2a3922062c6884b0152027402588812a360e1491f951d8822424a91fc87d247d546e43e8901009621f4246909c90c71b04431488186fa0dfc2c6884b10fa02a404e923f082242aa2c6c84b01520274440858d06fe54662088ece91071da4159458d909602a404e804b110516262c686450b11220642580a9013a012c440888388223afa440c84b06fa5324441888110fa16e2a8bc0a5013a0692440c0491d3a164443e83450aa63a440ff8895110219f4259913291070df4a6480491d3a4abc74881ff110553e601180170cb2195c1a954dfa9be0e141be9062a9bf417c1bf9076a99f3c7c08e8f70a55f008c00b92aea7bb5374a6f4883a7ba220a425c37b0096212c1c088c120bd24762a994ce91230504448484b90960e0c1c0837b10fa02a4052804b008e1234a7c8f2d1d82139c08d93af10c22154429867d09621bac897484b87060e041bd83fb10fa029404e804b10960694246831d1b92427435688e5123a012c0248ffb0046005c1a885531f8a07fc44055158c7618bc22854f78e2e043a425c0eb07060e041bd887d091a53dc43088550cc219f4408880f0ed21ee442582af0c761142472c6570d5a17d447255138aa21ab2a88c04b008e3b9408d8e7e924b1ab41a8891d8bc22494494891d2a1f14a43e1867caa1b20fc3ec550b8cba1acaa84c1ff108d540e1cc85d6a9ff09b48cd490188f2118448054e190fa1212a65c43b09094d1632382cea5b70cac1c64f0b90223bbe3b482ac9dd71f7c0e685eb0a95230643e848c912301ac96d80f890fb224443e86810d1a012402382cc90fb0294a81809d10ba069444888c1023a046c43e8441299521f6460885d10fa046c08e80a52a0602740d2889108ae007c00b8eeb1dc6040ca7088829dc7105c21a87af0fa63b8a775c01f002e040ca70888a9dc712c427f487d90fa232a76ec013000a4d12460c84d018221f40529503013a0694054804b0092011c4608eeb1dda3b9476e84ed040e0f2c2af86dd03de09bc1368eef0d823b8a43ec0a52a06217442680a90096012402394ff1e1613b443e858d2a0f1b04167487d814a02740d2804b00a6221c447887d06be541a492c5f11249541e1c18f7ea26319a489854758bd651d2a82c04729c9540e023889128fa1a343408049059954062fb9126a8fb19b4168947ca9ff012c1bd8383213d53f61bd90609d2717dc3564891a296224247ace9f03fe3a4a448d4fd109e224442e80a5013a069405388f5040623041528f66a9fb213c426914b014a02740d294fba9ee2172a7cc04b06f6426aa7bc04b008e0dec796811d1ef553d620b84309de3112477854f380960124a78cf9104123f7aa77d46305592136426885ca9cf0a94821484d814a539c04e81a5109a213ca7794c91f0553be023811d29923cd27abc203024e3a2a47ac049008e3c2408e8f56909f213ca7788f508f6232aa77c46508d2233a427c857109e118442a4f0b8152029478554eda6324122a73c2d129cd53ae98c903ea9cf2134a739075009641840238f21089223f2a73c0a9014a539c36684eca9cf02a405286931e1719a4276484d8152029442684ed1e155396a72811d024639aaa72ce7d02363b82a65c04b1cfe3a14a7094e49eb307c438e81149e7f046c78e4f0b814a0274a658f0b05a20692785c85d29961a3402480471eb23cfc7854f5980963d627bec11d1ee53d6608e8f591f163df4a72c37f10fd3cfe02580471e7e3cbc1bf820710fd21f6445818710f94f2e9e587d0a9b30c04a7154c78f0a20ea823c017004217d42fc81e09f271da415748c1919e213c0c388c09eab04740918e6e909b531c34682d10d9a1954054809d29ca3d5442694e70822213c053809d00923e4ca7490050406411ca6c829ca9d3012c024837f040e3fe2a73c18700a6) (ReplayFast.packedGroup 6 0x3a7475388811d8d221e0248deb1bba37841da85151bd23764031811d21050d76a7c83d7075639fc0b0868d118223941da8515016a00bc02f844d02c20f5c02485b90b6e154c2ac8e7b110e014c08e8e7906ba39da443c04921063a2410488869cf7012474b8e7b1d4a3a2c08e882d24d6489a472c8e51d4d39fea7c80472a5239ba431c8030e0a06c40238863089a53247374863900606c438283d7108653e40d98049008e0dfc43194c91cde3a740b08e7f1bd60eec1e18ec71cda3a9c440c06304c2080c05f8881001e470273fd4f929921a341d588e51d4e23064608e6da9c6249618d86ac91cb02d401780491d3a005c010820304c20d748c78e9104521d12431c0a9013a5462401c37b0e091b9e37384028e0b210ca7c81b308ae06c4052809d0096008c00b900910c63afc1c18ec50d1a1c1427884f707f639fc0d2831d11ca2492382c04b07063b1475a868d008e39b40b083cd0182012474d8705247e46c43a185b90aa63a3c0ff93ee8e0b012c1c18ec5008e39b497a8e7f023a200c02580471cda047475a81610182012474d84bd07561c146f383bb1d7a129ca1284210dde4abc9138e8e8e0b012c0238e6d023a3ad40b083cd0182017c93d87370e0a0634a6c8ea2a5eb012c1c18ec51d6a1a340238e6d02c20f3406094f9097a4bd48d887430916123421d8517094e505c02583831d8a012474d8023002e200c93e80531d1e4fbe0d581e8a5eb0274025801700be018c6f38ebd029e492e1dd80829d6b01240258e9b04c209b47518eb5061a538a91fc0a90096017c0318de7296a3af2431c863036546a6375867ca01306cca648f09a9f254a2421d4f9036602a404e88431d6e372644b841091fb1dc415948978a261ab242dcead06f63aba421c1b31086218c757484386f606cc02588631d5921063309140836706c40d988fd112e012c023884110a6210c1c08f2b2076111c80448438096107442984bd008e0084849903d1e5a03041e6820304c2058491f844b0066372442d8f7b09ee210c8644dc9814a0274025851b0a3a1b5c0ce813f02a6393402f823124952106024804700420f5c286837d06f6400479a9043247e058422680bf04063f3c42081ab110123f60d981b1015202740238021299223f41bf837d29f237247848e711e2a3cf405f82031d6e48fc8788efb081e3ba401983ab077e05741ae8dfe9e1306c442488fc9b93012402388491e1123f60d8804b0092011c6e48ffb11fa3c126e4c1b103665324054809d0096011c0108dc91b3e3cb47368f11070a02fc10182611e623adc91f90f1081e3bdc77283b5006604a40ae8f2900aa50943774dc9a992012c42e8121023a37247bd8eb721e1454e33c9153055d420e05f820304c21f643c686ef00060152804c203110d06ce0d988971cbb029ca7c94c926323adc8754d91888e215244bc04b112e3b041c08ebe912f0df41bd8eca836706c40d9888b0152027402580470822225c82f8f1b11fb111c0908854912f222c023837d29f23c7c2268eb721e2533c42a488b8096213e427837d06f641b2427d05f070241720d9c1b103660c6ca714849889a23f20d9cd91097a06cc28f884929c514361be850c90935324186884907ae0124023837b06fa3e0c8008f35210602f408e844d108253fa424d4c90096213ca7d90928a1b0dec1bf90aa83671ab405480a7014a027418c81a50a364bd42fc82a28363029c0d881b31116143444b837b06fa212472e906d21f6148a72ed4f90a1a549a424c1b10366222c42488969b9b402c79e88152095228e2f581cd0566518c2a54849a9f21434a93837d06fe0dec02480470046005c01090ab2002373479a90430d5a48fc05f82030aa23f3c1a88033075617e41e18e5d046221241ae4897836206cc445850d0096011c0108897083a214c45183811e5648fc09095091f85228e429804b083a029c0238023002e008482f8f2d21263724060923f0a463f1401986ad0aa243ec1a8903d0756505c2fc83c304c2422c72683c911453cee13391a89d6f02a404e8eb69cbf07fc98d4897813a02a420781b30362222c28694f92a49225628c80bf009601247c88e1b006608c440391f700a91466143820329e51436053804b0dae146444a88970a1a53aa44bc04b29c640ec1c0903c912b1b5c053837b06fa225428694e320852256a7690a88a3302a404e8049008e008405f889506f60dfc1be8897040640248548f3b216248fc28c840f1fa63e1c1d583bf006605641ae8e5ea013011c288850d2a3a3e0a44bd0090a1a400244ac04b009222547fe850d10a522561308203286602fc0258895102a4fba44ac38502424a3436986cf112e4afc44a54338096011c7968f2f0702143479553efa13614447bd48a38462463c424c849021a228a95fc82f23a93b4611891ba86bb09840d58231231e01b41ae86ff0e8607aa766c6690d1d3b0e30586c49d6f0ef42074d91803e005c6c84d95814e02741504d918cb2040a47ac4ab28b5222e0d88863803e005c8b4486183fe3eda42dc0a5013a012c0cf81a5027e054c18091951c99216631782ae90a7012c0248ffb0b1b0e047fc444b9f8a0e047e1441d883a0e041c1909c883b424c1c29096836306c40d9c58d089506c60d8804b03663afc1c183811d82030476180471cda142c73f811d1006012c0238e6d1d86)))) (q (q (ReplayFast.packedGroup 6 0x1cec88083f88e77012c0368803045a215c16a8f9c87f3012c7278e4907eb0584a1243c1817e00c40258049008e005c0108f051e5a080c1c08127070a3cac02a8f310de21bf40e88df92a460eac036822904621d1477b41d1a9f202a41e0404f836205ec38080310096011c3828849123a14641fa811b009e3cac7888ef707f23c940e888511bf10746023804b0092046c7828031013a017c1188855027e03bc94c81d11e5e1cec1e6942090ab06ac130883d23121bfa428d4f9029e029404e801725350fe6023804b00923c1448e8ef703560984a7c80a5013a008c00b830f033a04fc0f487410dfa20f46fc83f90aa20f0c1a8483d846201a21fac1b102f61c0402587051092247428c8031008e215406080550dde1c5c1fa94db1e220364996940d2a2e142c81f8161021d0fd602587051092247438080310092011c7828fdf01b2011c02580491e0a030441e851900aa1bbc38b88691fea098c0af87d907ea0f24428889507763fda434c04700960124782830f2a2e142c08781611ff9215e02580471dee3efc06c932c90ab05ec02587050e0201247fc94db20752126380804b0092212408d883d10aa0c3ca8b850b10ae0e0ca748ff92076425413080bf02c2460a42bc11b009601247ff90972082427c13080c1237a058498a48559092012c02488551ffe425c820908104c20304101928c90ab012c024838329d23fe481d907d04c202fc94648498096011c79583831e61210e05f804b0092011c7968ffb20fe080c130928c8e9f012c75b841c8e030c64a7144c3877e10721fcd5170a2e1ab20bdc1b1009605ec7b583f91eca130c6ca824f0096368c73644c38096380c05a80471dca03640248f5301d6544401880a7013a1c047bb815f04da4cb48c1871f03fe1ddc7a382df06020a74114823f09863d7a380c0a7013a012c18682d51ebe486c261c04900963d4c0d78267016a008c00b82130e9e1d44379870100aa489c40382071e8e0eac93e8f7e87f306c4025804702f63b9406c80491ea603aca8891bd04c21bbc3a58717265a3ddc1fc8e0305aa4fb47af43f9836205ec02583f9027e03aca8880491ea646f437b876504c2080c05f809d002e49bc04043f98096011c77280d901d654440248f53237a1bbc38b932d1eee1bc439c87110dfa02fc01880f9085a0fe47bc804b0046005c1a783ab077e01ac70143f98092012c7a982030046005c1c18f7f255e0d4c7a385410356074c11582d51ebd05ee0d880310096012402380bd024639bc0bd84c307f2025404b81591e0a3cac7888869237a080c37786f10df2461c38887ab108610b407c800f03d1210e0118017069e0eac20143f98362048c05e80310096012402388491ff23cac81d80d9237a080c13086ef10861c5c278881d10aa424c41f83f8909306c409180bd0062012c0248047070621a40c587350de61c4c02a851910ae46f478288491ffd215e025804720823c44424d2af01b210b407c484580960124a688fe6898705ec05e81b10062012c07580a7013a012402384c3109221a44228dc11fce3c6c42b815910860554a6a91f921d64782434c4f111c921160d8817b10920e0c1c088450096011c6cf8f2d1e621a34460484982f639bc0d8804b008e3cac422c0d929c60c048f744c382f606c4091884487f3056406c8123017a00c437786f10dea1c5c3ec87110e6e207407c818b085a13c426194e082f739bc0d88123017a02740258049008e005c09f814102f63fe47958e4b02b2020411483f9236e09047e19023244e06ac133925287f3011c0258f2b00923fe481d8e97109105ee0d88141027e048c05e804b013a0124023801707020e0c1fc8d9f1e363c146fc8f2d1e62020c040868d077608a44608f291e223a5c03183c9237a080c37786f70fb21d940bd829087f304fc0d88383028239bc025809d0092005c1fc88531b7a3f9c70d8fff0d1a020c04088c107760f0c7ef8ff700c60f24434889105aa14647c88ff504c64322434c04b009236f434688c1261e09521fcc1b1027e0e0c1c0814100960fe471d8e511b06393434688c1102a38c21fcc0a5003e04f4737804b0362027400b8083010217e41fc89151116370442b86ad10d214241dd843b094d2456a7c8e6c87f30fe404e801724950fe674b809d002e020c04085f902b20e0409180bd009653e43568e9b1d220f341fc83c9211a422c28489149d37018c42490389d2f012c130826d04ce40cc16a90129d23056406c8123017a465a747c66108a21ef49c548579cde06c4091804b20ba239442b4e8982aa2112737c0a9013a39bc2084e7fa3ee46f228cc519009653cc73dc1ff1f4d39be7378e79815202749514e6f8362048c0758155108a06c4737814102463adc023804b1bf2360c87786ad1c9e144c6c88e4c9cdf04fc04e8017077e020a472c4f7109522060a088809123027400b82450101221e03081af0dbd220605b806a8e6705043994863806a02dc4484855888e1184233887d123121261019182908704748e28054900708c403647058a2a53221aec8170cf906ce2268854836306cc011801706ba0d3c22081b10e0a02a404e804706f6103c4248e6e86bb06cc00f801722d21c14a7c81b31006218c1ae837f2a523b3a1aec1b310861a340d887051006218c73f844d02c20f5ca7c804911820d7444383bf0776) (q (ReplayFast.packedGroup 6 0x1e0a428c1ab04da07a2426c23f0aa6212e0db81dc9093192c91688478a7600aa422c65d22ca1aca421c571297920f60dd91348f87154c02281dd0b72091c34386ac8f0702d49fb80548e9f53c41018e7a8e8f0f9c25184ea8e7317c429e83970bad186e30d873913f2072c5044739838e072450e461b93c227bc0e689e28c331864057861a8e03087c12a46bb8e721d0228cc03f01010fe622f846508d6339a1c6c19f21d606720d8c5e90a8505ee32f85270f8619e2027c5e921b9008e2b194be802f011c0278519002e0df41bd8f352992005c28c804f0362011c1be837b1e6a39e46ff80eb00463ba40a081231d11008e1be804706f63cd475b8da121e1005e28c817b009e1c041c6804701520274011801706f60dfca7c86bb081a3b9c79c835107f2544a35dc0a9013a10441bd86bb29f2011c77383c307f21ab235dc0a9013a1044a7c837f06f6011c052809d00923c1c7738f391bfa2474a8b819f0d1a230477c8301027e4654789438d8e02011c28c817b009e06c4024803106f60dfc09194f90e8e0eac1c694c91e0e3ce46fe868d1182220473f8f12871b1d1c054809d08220eaca7c8123017a0dec02380a9014a012478383c3077639b43568f331e26018c1e8832b04c246f437787870fb20e340ad815d09223c9c79b86bb09d51d1ea7c8123017a0dfc1bd8031008e02a404e80490046005c2068f071e720d4434685410aa6230477c8f1303fe06ac91386f10dfa1ce43a281d3257a37f23a2c14110791c06784804f0a32011c0bd81b101d600c41bd837f1e721a343808ee71eaa1464027837f008e0dec79c94f902f61d144608f128e8b1464023804f06f60124a6d8f068e031a3402380491e0e53e40118017123a145c77c81ff03561c0478980bf04c21ab42a883510b5e0eac1e185591bfa07ac3a388028e77053c04147338956106421845198362046c42e44c38d66431c8a0444f806a1cca225c5510b710fe618e951687eb249416943c1a5fe141218bc4a302790c3e0ac80c30f19084e109875128590c2632b90ea853b10ac32541e58dde461c0f741a7861614143eb878282f706c40bd811b034e013c023837d1e3d069e0d880eb02f65414027804706f61c1479f417b82f60144423417b809e0dfc1bd804902f6069c7f59071244e24747db41a7836200c40bd8055034e397448e93dc834f013c1bf80a9013a069c83581b3876a103a0d3c04f06fe05ec0d880491fe246f481792271f76011c79180d90096537c018805500c60f4419581a70e321c144118f74834f011c79180491fe2029c04e86df110e07948109197047e05640af829d1eea0c4c82d417b809e0dfc1bd81b1006202a4053809d0096012402380210dde1bc43c386fd034e537c7f88f2320e205ec28a80d9081a0eac1da83bf20d639141e8832b071e01b444385bb0452089c81041a78dde1c5c378804f06f606c4023817b0366222c78e80d9265a415c18481a70a16074483741a78362013c1bd80471e3a0364a7c87110dfa00c40118017061e0d3c1a8842d0aa2069c07c430f87560ee41dd8e3f00d6069e09f81a7062e1ab2184c1b1009e0dec0238f1d01b201247f586f10e221bbc0188023002e419c031832b2852221c7db901b255e154c216835101f204fc4489047078906ce0bd804f06fa02a404e8047036648a478f41b3809e0df4054809d2452013ca64850f036641d20bdc6ef0e2e06c4027837d008e0c240bd8f7110463c7a184c1b1008e1bbc38b804f06f63dbc4118f1c82f706c402394f90de21bf4027837b006202a404e8eb7112e10341d583bf061205ec25e884d09190c2677088811bed05ee0d886ef0e2e013c06c817b1ee607460b0844d022105ee0d886ef0e2e208a027c1d10096013c0bd80a9013a0c24831838324524172184c1d10362011c025804f1e36046c0248fe702f6005c010870520ba030418486ef244e47a47da4309809e06c4023804b1e36046c06c817b03a20c24285906102c253da184c04f009606c40bd80471e36046c0e8870520ba03040248fe7061241840b083cd061e409c4228261237a5434377430f809e05ec18780a7013a4bc2187c04700920b1a184c04f009605ec02381d10e0a41742c88457009212f443e884b12320c3c18482d9058d0c26025902702f2414c18988c30612477433e430f8096013c0bd81d10e0a417425e884b0092113c7f341d18362011c025804f1e36046c0bd884f20be53242878d9120c1013e0bd81b10096011c380804f061e500c81e8381070a40ec820804b03a238c405a804b00923f7c48e85191f4e3a5c98d430f809e53e40bd81b1009602fc1e0811b061e0fd40e888530406098448e931b08950fd602580a9013a130c20e874f21e21032187c3c101b2046c05f80eb0152029404e804b00920fe420e873b0e8a210c1c28fff211e09848de86ef0de21c5c37e932d21020c3c81a83f5213d210e08d80bf0152029404e804b00923fec421908b04c246f418786ef0de21bf481a83f521351d160118017076a439c9d7834e8e7739441c28e4c87f30f0408d80bf0e0200c402583f910a6080c8de86ef0de21c5c37e8739123a112c39d8e4b0702393239dc1ab0046005c39d82310756074c2a0835087f302a404e840f07f2247428c43f9876a0eac08d80bf0062015437786f10e2e1bf448e889504c2) (ReplayFast.packedGroup 6 0x536620c93f89a13133468454d583924372a68c62f0559533e25584b70962325a688c45d1a21532607990c6a53b073494e54c581920202a61c0f112f952fe6f3844d1bdd52be17682d6a957202489c938ea94f4f4c173866d05a24f1aa4bc1cb1561516e26286b2a8b320f49e9545386be1664233945322811fa63f4880ea8a7205c3f585649f7f14b42ff8fbea723155c1a49390a2a30b648a85451a8c60acaa1fc6990cba4bd2a19c187078150a633982cca8371e148f8540d88da116462c5409890e1a3aa01c4a50c954fe6328943ea76b19449da8826a7ef0b6437653eda28220449eec7df1bf14f569ea82b2a78f20f416453b58f6a35c29d2d4531ae125ce0c1817d12e54e8633486c2a65f197c9974b618d362d249d08b60a74700f404453a18bca4e4a9cdc33b295523f647e86a4a727202c3fb8caea71f07341594b518bc62d42657c52d0bfe17025c4c5e70bca2c9a5a9cb890bd617a45a94b89971217b46574b518bce17945a843b18762209a9c6d38b271a28fc2598a56a71b12d425d8c80a71712dc25884b914894dee01e8082a6e3060c91c536d8fca1f9c3b887b526834d04158536188de431a9abc593292d4d261ee851aa18f523c8634a718cba198453853418c7610da99ec1b121b65222998c06504b54cbe2c98678a65b1dbc3b887b50d4a18cc21b531b8bd205ea98ac2f9261f19c436352ff9dca10da97ac65326b93b8e2628ee2a5e31314a3852bd866a0f941d152afa46a20ea953c2f705ad4a8e16b816f0279233e00b88cea53b1a6c29485e32537446c2a24f25917e3c9448f528d8cd6163a940c18302fa2702680cd2b08c6340293fd03b228149f62668494a4c7167c5d652538cca1334376524ba78613f291fc32f00553ca67948a28a44f060c49f520388860cbc94051f9898a33fa8f6c0e101fd47a6326864f17f947863668f10a3bb005c46b48d1802e234275bc6611d6d47663e29392a38f009c00e8102a31311bc8c4867ca38b195436986aca37b480c8a0467b81e619ea8cac5e326ad45a617c9168a31320443d7937aa2d319c43654d9f8f6a1f92313cd9f0c4a189c2e39165a936126a6cfc8211e6644ec6cf513f8cde163a0dfc1bf036e155a7a9cf53106944f622e847318a944de22e8be0a26b0b2c864c16d01ca04f2863d1411def20443b487af1ded424e06884109e173c2c33e4f1785da3c5a79cc6991e7121663fe8809102244e442c8678a11716b4297905aa0ff060c0a5507d81ee0aca835d3b5086d416e3358584a0af17fc63850538bfe3542823c5ff19dd331626084c5198940fe07b80f312893c1e2388f06a07b17fc600503b9106204281cc419290940d620c9355227a10c2422c5ff108940ce02281dea047168493f4f65882e3d923e8d13b0fa1408600e81dea01305941924ffd8536096a78bc6d11e2d041e32a81069fef02ac0d24ff5882619f27dfc35f0ac9172629685ff0b913e46a4486770cc22f927bbd1230b1d3dce053802a9ecb03dc330938c9ebf11b422c8c529ea7204c8ea4d9d952e03dc67b4d99a2720aba6c6cd991b1a1ac46ce4f478c9a19445e94f3f82ca02c279cc7fd1022475279bc0f301ee24e279ac4591a3d3cce34d93a09e631a643fe8811291122be00b88ae9e5f197486e4f2d84e60a92795c8110ced3ca60bf8982887303dc21c8f27a8a20aca464c01711913b863278ee09e4b194c7704f1b83060512499c18712653c5e36486c70cde2242789c0f703063a0a788c6690d8d3c3e07081049e1311b4237845918ad3c1e236845913193c160b281a29df306dc0ef4ee18d36178c7704ef788663b9631d82ae9dc314a49d04ecd8d3219749ae4ec7a3b219f275ec46f08b22f8a604c6990d36302275bc46326b93ad65fd85e318093a961e893489d47011493e4e9b8be24e8a74bc15d23d905ee2c9817a8e8b030c3a2444f816e113a748c0c124c53a2605c93f89cff017ca574295818e0a5273dc0bd254d39e60b0934090070f6499746e981821ba2380c5f30e0100de01b88029cdf12c49e34e5d8bc65242727c0d3281d393613b941a9c9700d499e4e4988364e9271dc4a9271d380e7878f1690630f444184dff84d6471a414c02f105120963268824909b0114426474782e21d1a18bc171062d220601a88809bfb09e487d4df98bc650226fbc0e52985201e05a8806923b1b4448e4dc18bde4e6a6dec6cd1d99224e0b893308ba3174489b47fb8d9a44fa3d1c4a9096623723adc8930bde247c45f87fb00be018c2f080610be622b40e6823b0eb60ec63d183b09b470cbc1d14da18ac6222a6cfc6370935224e4938893117d36561f78d9184fe02c2449c6531b221a6c2f088ad1016017c03087590476071c4494d918d3617842fb891f26da4d826c1c1cd04751fee3fd85f511cd1fee48f85e100be01846c188e70be2249c4569361039a4dc43fd4d838bf2239a6b8c0f328b12826241869293c30bb4362491d85de52c248cc597039217ac9e44915804a00640ef47098e120004006933291cb3b740f648c38a6217bc2ab48c1817e222a44ac22b253922461f4827f0ba61872445cedd2989221e0d794a690d31b3c36348578956215a42ec85d1ac617a465c485d8bca178c6584857897212dc52148558cce19843328d7090a7034c067851c8a1b19cc2978584883b143420e4783805e))) (q (ReplayFast.packedGroup 6 0x235e8d48434919f0a3418248cb9a5e106467341bf826a0ebc0df83f911a222bc00b88c90d36233c465889b11ae12c433085e725e906fe0df83af06920d04ad986712149476620b93f8a17b42ac7c484f72161333e85295b3003e10ac66750a5804a10ac1d94f098042070411080b0999f195c1d98849223a012402580a70c3e163a1fcd0a51e1256944d383f9199d4296a8290bd214906fe2fa91d906920d049e9812d026220f44ba86732b6a16dc0df55b5ab7e56caa82ccc719ce119c62351d98db24e12852cc6708b6343a5d7c4c50982340a45dc117058d0ebe5d78343068a04d41a583af0cae429436686690d5a15446de958908ae0ecc8ec88baa14b0d145d7840b187a04d41d784e5214a2fd245dc8bb2b652ebe1a28135075e2fd48ec8baf08f211845f14baf975e118c5d352598cd20bb4a2687fb07de05c427351d9ab6a2f845e08beb180a2eb41c583fb23b12fa634e869b17d144ae25f8be2a14b2fbca8290a50cd644ac92c50a597822fac6028bad071642925f7d5c117de12fc5f2550597c22f045f58c05181a300425f9504ab8313142608bd6a8d72f845e08beb28d63012adfc0a7044d56f65fa95bb88fa118c4b8517585ae0c941399174ab732b042d28bacab6f19347634bbf8bda2efaadac4b309522eda1d7d551075d56ce098802aaaa304c4aa855b1ab6211ac23f8c4eab63264423389acaaa35544096811691a7005c46955af96fe47d45b955ad8a6a0702ad5cf4906063eb2ad4d25b06491dae329876aab4f0bb419155a588c611f44d955a3a19a47d464955a18d3a1a6c6a0536990364da2acfc0cd082155d61398226aacf09fc362555185f219c4a9b82ce8ba30b5c2e8864aa2fb03e48be818aaa97208489d90cc875f04d41d75433871655e21d9c6570a6a192a1d7c3b3075e1e866ba85e717350ebe1d995751aea0d146508d470ca61a6c40587a1068a33041c583af07f631ea8ecc4bf23b242d21d9c345076630f6ab385e50bce2d521d9d5750ca630f41d994332a96340c2308c5eaa97552c2598699104e1f5caa884fd098a340aaa8c3fb18bd552e1a28c9ca867194c254869910122084abc87bb218a0e2ca198345188a11841a28c90a8671304a6d8345197e32d4648866508361acc22885fd06b2422a280c47b28650ece1a295752aa234fc34c865309821a9441087712276552cace83b30a0201940bc815501d63b967728496ab3b0fec639554b868a32e261ec3452aea552c61e8c9d09661a6432988270fae567462f83fb08f213f2acec4c52b36194c2598eccab3711e462655998a5a17fc9ed941c987b12a4329957907163b3423184791879552e32e86990ca6554440488132a964502acbcd3f0bce2df2acacd730bce2e62ac9d5930bca179c5ab5593972a17b465d55918b5a1a52ac7d57b0d6d5636ab385e5193942961fd90a4ab170654192550587165412abad5751a595626323843b0d1d25d61738974aaeb55d46aa5587838e0ab2abac345170a329c1c584ad2ae956162f38b84ab071334a85558183ee55fe2c585872afb0fb489152598a5e16b492c557b85b255caabcc4a90d36208489d8e3aaaef445c0ec5259a116162c1f49258a4fb106c93e55758d36194c2f388212276202c3fb86571a5a35746578d510a5e19cc3258d0d082a49f2ab9c66d2a8508e63ab8781060a0c2c16c817905ae05541088065047155c62668d0c9a871a6434e8d42aadf0844ab6c2f905ad536634e94d8aa9b1ff43bf830a8297060caa6814a9d0f06847434ee388b23b8aaa1c2d7025a04c4aa1556b896212a466c4149aa9a05229e3d3d305ce4f1aab4c4c522ad559e65c85ed1725559625a84b31495558e0bf9470aac30cbc1d353a18d9a4e82aafcd630b3e31ca78bcf17295d55766b185eb1725556e33092f49a6334c4314863528cd55668ea9557a1ba204431c8eeea9df18bca7755558f9617a44135553a07619f2aa8c4b30952326aaa7c17f0289553632987290e5e44e43528635055d3c6e25a8f1aaa97118c23c8c52aa6b071ca9a51f9898247e2aa4c4b309523262aa3c1cd03962a9aaa2c4c129b5550e41e8974aa8319cc29d864aaa7f07340e58aaeaa7b13342608d0eaa6f20f416b4d998c92191ca9b4d318c9a3662650cd31095212cc650553b8c9a4d72698ccab095a34c2a9cc3fb09f9328e65184ad1a51341e32e86611a0d54de0fb858ea6cf19349b355358cba49faa99c7e10a9154c602183509b334bd4404862f1b3154be8a081c3207554b688a8588a3cb47940364b09838e2c22a95d4511bf154a60e48abca8cb5194159552785ea0b5a542d527149e12cc5425527897612d46545523aa4612cc25a8a46aa4b12ec4f65523994612ec53e551d8ce621225dcd51d177212ec50d551d896612d450a4a1d977612ec50e55198f8e38ea8bcc5ff195e45e4a0e551799be12b464655138caa19b432555118ca61ff252bd511095212bc52b551199a612d452a550da16a333aa84c8270f9642d4668540b8bc6502ca4855078836333a5e3d0b5178d5416657917929b551be2f587fca06b12ac81a47e5a8de1f9254ec1cd03962a72a79c4b929e553fe25584b7193153ee255943ea9f303cc21954d18ee25342a79c4ab096229caa78c4ab096e3282a76c7e10f0153ae0228352a9d3179c41354e19072536e2ff86630d65) (q (ReplayFast.packedGroup 6 0x50ceabd9118a7ef345c69c91f509521f2c413865317fd4f2e9e584fea55f50cc3278f35026a51ac9fb84a91376340c0c3957305b24abc35b53f79a86208489d8baf29c2200431693f72ae553864dd8d03299f061c2329470a8d7308461191f50f9620e4ac754338c9e3cd409a94331a86208489d94479a8e47d46924b6b89822daa4d5c4c1098a26aaa19c4a91a8d506e2ff8b90a14b12c4852540d8392252266fccdf15a9502634e869b1a7d4e9634e869b1a694d7613f87faa6b3202c2949446a683437c8fa52b58d9a1fec1f78f10a4b3012c95a50358b2215125a9c38b20692d465a88b52a2370ce41ba4be98e66367c2a54bc7a23637e2236cbc7189e117c4c841bf826a06fa1d7c69b29d106fe23683af270a1b340df475d8cc24d621d7c3af0eba2fd46408be917a1457e2fe84bd27412fa63288be9187a208489d946aa2570fbc2734f5f8cde1b126abc64d1d99337e0c3941b0d49335e1f383a4998b0f741d24bbf87124d52236c75d17ea1d741d78bd11a861d745f584b108322efc23684310f5a44ec5c187a129b12efe25886510eba2c945d88bab0bce13045df4bcfa276125a5e3c45b08ea26b243ec7c70f621cca3aecbcf10fa1d74a3e4b698d3a1a6c64d475d979e21f43ae8135075e1b549c28c810b5a496461e86531a861ff44198b69178e194c66b8cc518be50cc63d4cc588da331266bccf92866336a662c3fb0ca61a943b887fd0fa613f466294d927f22df4583863b2b0d33166628cf8978f33c463995cd1a7d2da665c8cc1193a551465a4b6187f6304a4c7c45918a9243e6668461189521f65e78f3510f923ce25e82d923c114061fd850090fb04d45b08bc716d21d74329887d1a8630f41d78c8110421fc441387cb0ffa20cc4798d472b3234f2479ccd12af213045c1838b29b6321243ecb6916c21d745e783af26ba0d242fa8d43075e21f44798cdf121e12c4ada898e91e712a467c940d29b121f62fa83491a86194c1d7887d1aae20843f88cd7131e23ccada498f8ca620243d886a50ee2155ca8981c3082a4d049fc80f308da263a66bcb5d22be335a6abc3af0962336a43ec4a90982209c43e87cb2b6a125c20a951299a347d464a95c919a12da65b4875c978f2f3c33583af178e14bca89866b075e4e7c354940899fb20f4667c2b505ad2f1e29783490682333a5b4c653075e55ac5e395050f42565c5c187c70f623d7c3994b61826a0ebc67e8c811aae2f3c2d6875d0ca61a6c61e88270f962d845b48cc12b92351a5b4d12b16d12d8634d88270f962d849d294ce96c344ac5b08b4907162d7267ec135179e4e1434486871aae16b43ae83af19f923ce43e84c511e533f667e935d8d4654143d095970bce2e0c2608b910f96538267ec69b0ca64d7425888270f9633f45cd94cf89622e0c5be4cfd8ca60a7c9d28c39163e33f463d53a58d3612c441087f1104e1f2c8af8b831a794d7632990a516ca44ae67c869b10421fc48af8ceea14b12a466d4d57826a355c61e875d0ca60ebc5e3cbc719e1355e3ae83af179e4e143448cf10d0e355a7a3c025005210aa6abc29f172630d458d8c7319fb0a34236902c978f350c25888270f9635d42588b831a7d1d765e78cfd0eba04d492c4b4f81e64e923aeccfd179e1b349c28b4f0ca60ebc6aa869b178e1a943ae8d569e6b0be4ab94d5798562e1458581c7051a55bc11b4bc7a70a2f1a695d4db1aa133f667e94cf1aaa194c09a8d2b2b0a209c3e58d2d1aba1064ab8849699fb04d485294ce99cf028c2764cd38ffa20cc3594bcf826a06fa5e5c6990d3635da5e4c3e707452f1e6728b89896e329a465c4b3191106fe0df83af1902232c7a38b89178e2fb41d78bc917d24dbc5eb4bc7875e232c5e38bd3037e2f0c5fb8f470832301c89590e0978f06fc46583af1e8e2f2c5f483af19022f3cae58b8917660e2c41387cb178d2f3e1d795cb179d2f2e1d78c8117962e245f4936f17b1232e0df8cd31a8a5684ac98653075e320441387cb19ce106467e8d572b460ebc64095a10ca6564c41387cb1195355e79a8d5699fb339c1d78c812b265362673c3af190256843299593104e1f2c6738cf319160e2ca864cd3837e54241d78c812b1a334c67e846f2b1a194c1d78c811a7e1a6cae0935c99fb0ebc66d4cd39a560ebc669865326de33f2ae1c477299154260df95092b86572e23783af190230f4a6c55c39aaa2d3c20c869d0ca60ebc64088270f964334653536f8cc24dba9edc4bd0d8d457e8af85ff0a5a4f6aa84d5cf2a12533c1d795cb0d3a194c640956d0422209c3e591f52b86332aa84d5cf299e0ebcae5869d0ca63204ae8838b2a12194cabc55d18d3a194c41387cb23ea332aae7c3af1911533e1d78ce49903533c64055cd88da5362899d1332281572eae585ed0bca2d8aae5cc870bce2d22ae2c12d026257125dfd0df2b952e265c48bbf165d572e20c8800919732a44658d2f219a355aae4c4192199571e00d8029069d57169e9883d0ce225d2695c69d0d3634aaae1c38b0c4d320664084b3095231fa640cc81095a334aae0c62d27f156fe32b852f27c530ee61d84b3188d350e34d8d42a6d34da43b882ad0c6a18bc9ae5443897a536a5c1c41928852d3e5c185e50bce2d3a5c1cca50bda2e0aadac5350a6656caa82ccf10bce2d92674cce908fa26a2852c4ab1a59) (ReplayFast.packedGroup 6 0x2d945e38bd096cf2cc45be84ab25e90a3e7858639051d161e339858696a71a6434d8cf496a3336c2568c8892330724573490b9232242c5a88ba5179633dc09a8b6717ca2de45e5864f170a2d4c5f74b8599862fcc64941bf895a06fa485c91912162e125fcccf31a3e35dc6a08bf3895606fa5c2cd791796564c3278cf7026a35142558b6b837e348a485d4a716d6242c2558cf1095633e45b28ccd099a2fcc5c281c915e52fce66686652865242e09a8d3f17e6049409a86d318462df4681890b0cca55cc17a82f705b208e464f8521097a44645fc8b84993f05e45fc8df9246a1f9a5fcc1cd17d52fce09a8d46972b13bc203852296d74abc5b594d90d3a193c67c81bf19992dde33284cd0836474c3594b6ba55e2dac09a8d4323b2340a5b5c13519b52d9e5b384ab095a322a5b3ccdd096e327a48cc9191e6a2d9c2558cf696cf04d46a249bd8b4651d248ccb6b16a204d44de866916ee2de45b381350cd25684337864f17de2e545a98cb710161f8c48c8ae6972b2a9c64549bd96d626f45d28bf316cf2d9c5ca8b5316ad2fce4de8b6b174a2de434e8b510c9e2fbc294956d05f255c25f7d3f919e52f968ec8d04974b04942fd91c496d719c45d289bd0d3a3cd4ac98b6b16ce2dcc9da896a96d71a74ac9864f104244ec40587e316f204d409286cf026207340968497093612f41c486c705f62dac3558be523ba08e25f2c521029e0f125b5cb6b0c9614942a449bd974a04d479a95932b42337468293b513792e9660392af29b22f425bcc4192a0d2dde3348d4496d7191c916842a95470becab382d68473102420380b0837f13345bc41258472563c11c8125037e2a8c6b28b7716d612a409a8d3496ef118c6894b6b837e08e45518d13037e049411c8aa31aca19845fc8135274a4abc97a4aa3aaa22e9411c81bf15461a8c25481351a7233fc32e84632282204440787f3218a566435b8d3305b219ccaa14aa3aaa22e9411c81bf026a2f942f38b8f16da2ddc5b5865d08c62a8a5f2cba50d3608e40df8d1517b3193475b4ba5837e08e4ac643af8b82526c24c423984720ebc6aa4aa78d3612b4aa54847a9de15121d7cba5075e08e42f18529108e19748118aa70bc62e9429483af108e1974811823915f60ebc11c8bc708d6271a5e3c1cd0cba4fb2423c2392aa2357229cc539108d2e9611c9528970b4f744194b7988362cbe41387cb092d2c162f1869b16091d762668aa4875f1d74ade83ae8ebb08e45f983af04722cb45ec866117090ebe11c812517ed0d7602292c884730ebc11c84a906ba1d742318b2f174a13045b7869d0c9e17ac5bc4ba5965e0ebc3ae84632aa234825bcc1cd1012209c89c87cb055a18ec24b4b2f875e1d7423e846306ba08e4254869d12c6178c582c64f039a2f1a551c41b15451d763ae835d04720ebc0df84a90d3a2c145b792af2ab52c1632785eb2af12a8e55291408ebb0d7411c83af0bc612a43ae84a90c9e568c55181cb26d11d762f1864f2af10d761d795bb04720ebc1ae875c95f31064552c8110f8a125a3aecbdf0cc245045ef88110f8a47d21aec239075e0d743ae8b2a8c07568c5f0435d875e0d7432e8603158121160a6844286bb0d7411c83af2b8a568c5f246038bc60724ab545038a52178ca6a435d875e56ec11c84a90d3a193c1ae8b2f0bd6209c3e591f517bd0d7611c83af2aa2178c327835d09222fbc2f184a90d3a193c5d29471030e25f21aec4a91d990a3e1ae8544847308e41d78131037e04d49578beb2b2e197414784631a0214a48118af8851f4f4c41e812d12ea19cc1478b7b1a760734293859326ae436c2a2428f8cba14a4811828f251207345b5884516f10a3e2c98b0484730ebc60395970cba04d411c8b7b0bc614a45524239826a0ebcacd95af0966301c0e685eb2b2e04d41d7865d18464504aac927f1022203c40c88130b3e03ac3f990c50fae08e4144828f1a7e4eb468184c50d6e542c16e83030c06453c28155af980e17ac09a9597075e566ca1f4aa5a0462a92acbc1352aa2351aa99d3e52a8256ca603c13517d52f8e40483578fc244e41ab82ac875f565c254869d09220494ac9864f075e2024410913b17c61304ad78801039a18dca994be3ab2e0494254869d2b26193c410913b23ea554469343af8952193c6038b3317c60ebc3e591f4ab2f04d4acb55b585f219c441d55a388c61d72acdc4632b35565e0928d44a577011495d54d58b425352ac9c5eb0bc62e52ac7c1bf1a9556360928d66aae308441d788210f961fc424b95710b8555ee0638400aaf307349b4435d8fc60d72ab8c4bd0bfa1b2a109c25f042555be063826523752e162f18abd170a55ae2d09288aabb08442fe85c2aa8b4fb4a9bc42f2a5554a60928d5aa51319dc86d94609073562c05847dda5121f72092c839037e04946a54b85839a54a241dd53705910496a5388391e6a04d4ab982d9185634b46ae8bf5170a073468686650836133488c8833106a20ec3b487bb0f0a271c18382b3024a0464229550d9a5a12ac67255098d9a3c4495a84e6a9d301ec0aa5053a0a63572a35c1cd28d520e6a538838a9c312fc6925497a78a4462a35d497166908de0e6828d046d4fde2549340824b04941594839837e20e4957d55d0bce178c5c548399e6a04d46a181bf255e4fdc8fc8d371a2a19948fa87cb1072))))) (q (q (q (ReplayFast.packedGroup 6 0x55269ac419086d30ee61d84b1096e30fa2c5c6730b1514d629a81d50aad34ce0508ff69137055407093fa90ab215444d4d2f898a46e243ec87d2071305625584ad1829347e68f90151c6a08bc7d64d1f9a3e08ac1188e2a9a3f384c1168f9e9a3709cc13c85d8975714c42ab80451755344e012934c9a0b19347984d019a023a0c08e8e70822303640884d018236048c77442158b7e085267fc33b074133d690c82cc99e754f468284c51a5d337681682031fd9330e14081fa997737347c44cb7a0b2327e83a86b120f131de018805697f317b411e450189661402582cb0529ba3e3a5f9d5a52b612fbe0e38bdf851a08d25ebc2cd178f039c3254bb1a13e0dec8564bab8a6217749028556975300fc92b4b0584122c125d3c3e108192e9606c8e7890ff005c43f4b95850607ea261c65d09852dee25983fb0a092dce81782031fe12dbe20d84cd22992d1685b802b01f6110a5a1c4bd0f052d0603f83c49373416481683031ee126ae4d589b9099a26b2487cf07121d26fe4df89b7897e26da582d4dd1fb926c602181029347038c325497181e63b8a485c20f040e3f72468c4ad24a5226e32f8d1a908b193422e946c8bf704d432b85310be6087c2ec85dd07d221141d0833b0bf5211617585310be6087c2ee85d900fe0d24a41839704b209e40ea82a5013a56ca3c1cf532a1517ee10f956d27ca4b0416b42eb843e4f4a174c2e905d511d62f990ea837f53c4a8b4021837e115c010889b174900860df845700424abc2fd84752abe2dac32e8b7312522d1223ac1bf08ae17ec23a8d73024a0084369957305ee0bd446888448bf706fc22b92af004217ec4858b428bf706fc22b84750bf62e6409280210da655cc17b82f50f06211611c88450a45242e2cf88af1192308c49448c997c2119c5d648af9a4a119c63d45fb8bf606fc23a88af18f2348c23489da915f06fc22b8021115e0a344aa8aff08d22b52457d2af037e115c09286d3115e19b4ab9868f039a0b642c8830529da51822fdc1bf1826308423489888a070734a324475a55e06fc22b81350042193c281890b08ea23242fd490b9a862d8c5cb8b7b17e62dba2fdcd4317f1140e0df8457026a00842fd8b410a06117448584ab160a2f82485c45d1a05140e2cf850315e517ee0df85fb12162d922fdd2af037e11d42fd48c99346117423b89b08bf7115c010869b19ee04d46a284ab12e235e223ad2af037e115c01081250da619b4ab9868f026a0b6417b82f50b22350c2fd84570c9e232423a81cd2a6e4a72464c529119208e45e88523039a05e42a287e7246a307a5bfccf713b6117c6914021824a1b3cab682f9296204b413f8020968b2d142338b6e96e72eac2338bde96d731dc2338d2096872dac5a1847f12c52dae233846b12b92d6e89e8b5a9347332c23589a296b7333423589a496832d04239845d16852d065ad8467168125c63278b6a88eb2dcc23a8bb117e62e9a23ac45b08ea25c25b9cba908b62f5a597c41909562cba2fdccf10bf626c422d89929217242c4b1845b12b9242e23a845f168517ee23a845f18a506fe092890b0cb206fc36b86ad0bf604940df86d7033204d49e982e72b8a04b419282730542028c27794a09137049432c86d70d5a06641de85228b3f19743308d24851f133487041bfa55e06fc5b9859f2abe226c1474929839a55622cfd5512a1e167c4948bc718f52dce95781bf180a498caa88f9110221f7ca4849298b3e2d1a44dc1cd17251e0e00b889a892708c43c141bf96fe4abcaa8864f092604d40df8493026a55445bf8bcb255e193c6058b731bf21f8c4058d45095a32fa249cb7f1ae62dfc0988493172a24a4096811717cb53944ed4b9596fe0b4a494cb7f181603aca9f952a8927242c5bf849305a604940cb813f029a053c2218eb11c82191c2118347006a550c49482f505aa56cc151901d03523a248164b7f824a47142fd86d309265544485957305ee04d45bf8845824a47142fd957305ee04d4369866d0d260ad45ca84ef07de21143698649292a45749464b9597ca0492457c125238a17ec369957305ee04d44578b7f972a147a457c125238a17ec17a82f70da619b434982b5108a1b4c3249495115e08e49ba851b07de0fac9464493824a124c4858483026204b408b82d7107a0b4c163449385b2242c09284832aa22f2cac986590c9e327c28985090a2e04d44948b7f02aa32dc0df8c0b19862dcc01f8df92a661f8c6a28cbb17de124c40541bf979606fa661c12502aa32dc09a8483082a564c65dc64f1a8a2a9c65f4cb7824a0bd417b8483125219641a38075016210eca998619067e0eec1b883f096ff110448541bf9a8235dc68f81bf19752dce3278919039a2dcc5bf81bf1739327e098890b024a120caa886590d5a17ec64f834705ee0bd4494823908820cfca0b83c32a3a055430c83710a160fc49ba4c9f8876242a5f7cbef1af1324e08d8e5e80430084367823916af146c29184df26e9246648c8b568b8314a42e04c238b3e168456a4befa2f235b25f2c3bd0a3500860108226974b04c409286d703324f4c173832504e6089c8ba8b858036040c0aa4b67895612dc64d490b92164abc09a95511a862e145b38ba5180a35d4a7d8d3e96cf2e6c32e8b66974b193c5d281cd26d212ac6839544974b193c6068beb17e62f825c2ccf919e2) (ReplayFast.packedGroup 6 0x83c1048fd48acf149c2b349f98242049c0948e66935325444d4496192c22ca450080f313f12ca607780f1165125864b0893101ee2562b04c11d0225581e1f690db0b0200a41ba494981b2465a497c949129e03dc497560581820e045f856038e061002a61d43b286e09620d3c4b5034d40fe3c6951b1f2f00441b14ac7958e3eec0ff8ff0958f081c1068f8e9217242c5b94951a07e530c512494b92a2252a4f2c20d040e3d024a8c951030e05fc4f24951958e05f44f6494b92a2252c0c1892e9f1b3e347cb4ac983f60b3a559cab3153a2b22b00c5ed047557fe2e983c4abfb0d4c0f0c02903c157ee00d802906a557e61bf9094990b12e425d8c84954f179455355f78c3e1432422c661108957d60778d30abe71934aa655f185a60b2aaf7c42b2a254dc625a9370a5d74bac2ed4f8d840e083c1068f8ca8e70f44a3955ed896e4ed2af5c44106a54e462fa9390abd316840e5903b23a9579e34d85e509761ff2af2c27702de02c2af1c6a32b431684ad055e1abba577e10d82d6abbb04ec01543938726136425355db8a62009c10f914d25ba0fa409d83a0abb3087c38095d784b2032c04140ed855603b415755d5896a1ff2960c3e92581574e1c485c0aba306d481955478fbe3bbe77786390a8d4c26251910aa5a317a442341ed835607fc0f64bf180ae4c2437c4b2d957a2fc40e48b2c9703011496883529613551c5848b80ab9f18e415655cd8cae19542dc47bf8f121efa41ccf711071572e93592c2ab4f17acad355c98332147aae2c3bf269545be067825a94c306dc9ed49d192f607344e84a2394c203cc51149bf819605524d5c9ab137e272a8b2c0c722dd17161d7838b0b8a18dc8b243af8bca0e2c25683ae8ba3224c2e855b18cb22f5e16482cd02e62f5c08b55af85da0c82ad3c1cd108d56969d48f2a9f870df47e152c780364b1aad0c1cb108d566e305891cab2f17dc2ab4e1387de384a7f1c3ef07ce4ce27cbcf97040607fc7d84f979f2e08247f149298cba17ac49455938982542aac7c141006a02dc03485ed110145f606c815922f956362d88593209d55e632e940a8fbb12ac20c852903620e2c3ee545d88365172758c27f1d6136861ec8da0aae702d402c557182b60314387556b8c3218741f786c6840308047dd902f03fa3fc2100d56b041608047ee556b9f4608147c742f38da20bcc36355678d3612a4313555b8a36034428f55598ca212e43fe554b8da6120c34745938b26552c58e555796262b0c0e68aaeaaa3071c0e48bfc8b2755445888593163155462cd85a11ac1552e6b385971ad955162d18d66a9db00cca7655438066015a78ac129023a3c5277dc1291df554de0fd82bd22b554ce0178068aa530284207551da22e4bcaa8bc3e7094652caa87cecf06f63b12a83c37d06fe3b52a7dc50702ea110c2128116a9e7124409e54f181c253be02180fea44b489414854ed84120152a6ec4490901536619583d106c953560178056a94f027c056840ea937120c8a5549188922632a44c3dd1b4545c600c9170a8df17c42f78350a8db49949e952698a9e07828b7c26522de0a528b8c02706a130b60ac9269021d2a1e030825f045645c253fc5f3238928ae53f893d030e28aa518c6d30a45289e29785ad0aad262e00680132455260626289379302061c0c18936930326040bf8a26928b2514616898b02fe28c24a2c945150e05f44e54945830e060c4a2546784f2495487a54658bce181a27ec3db079e13f293fc5ef24fd159e2c98566a69313649a484a6a8c311dc25c953a908f51843158846a8c3555c33c50c781ee12e486353b1897e4ec20f0c04503c151060fb81d8a87b12d4a3854338c9e50f431586292535505e32f85ff0d654fb61f383a0906f1fac41b53dd8c9a12ec79c4ec78c9a12ec76353db808a48fa9acc64f26b14f0e22e91ab270d4e9602380e500554dde2b1855d20c5230613088c0a6d72c6c9abc5e515c94d36111821902494cfe2fc829ea66f054409e5333818e0a4c20087ab0ecd446e15e911aa59309ec05852c387a20cac1b14e7b89ea057473d529d81ca0c5a946c1612585208e440933f10454a262e99246a4ff14c42ec4efb823a3bea92bc2d927b5494e05f8058a46b072c2a552218a6e453290cc4891a013df625987fc883f036420f84529e433df479051e98712175a8eec5d307453c5e3238f17094d476632282cca3a7510433b51cb896e53d28d5c81122f31ebca7a51758092011c8aec673059d45362f9936aa25f19cc2c750db8b022e523a2c0350e890a5613282949d23046474850598da2569a2e0c5e30b81295ea798a56806f02e401b4e4b816e392a788c6cd1e2114d62fb8534a073194c8f4501584e248827fec15b266d3d5e0ff8f569fef158ca1391ab03dd3a460ac8110903b0474748837b223e2074008800326653e7e327946e9f2313f49e191189ee30a6c14c80b09ea712b44044f118cd21b0c1428f109e6b44b44d84f318cde185c3624f0b838608441294ee9896e44ba766c043069d3ade27085209d6303448e64e89a6ee19e2720c0ef28cd38d61c984a69c2709e4a0a42f385e60bc40584df9830612d427f4dcd9ae6179465f4d779d62046c78f482f905e522260ec0731ff9305e05091ca982b305460b84b7183914ce2ab8533069d359632282ca9a8315fc3254d3b8332)) (q (ReplayFast.packedGroup 6 0x9ac10a48958ab222546ee8275054a0a84a6185f70b620b446f148958ab20f2c060800d0ac637cc1f7827921ea4b543578de50162214613680471bae057c6f18dfd29c63764180811d05c61dcc90e871b2c4649ea302d43b1bb91476030822b237505ce8bd8886822715c41b7400d801a22546f3400d801a37743028dd702e6379413681131bd6059c6ec80c506f60f2c28e8dc90ac621446f94dc9911607fc1038ddb1bc64b3c6f848518c0a375c0068ddd02e605d405680ab0ab2157c3108df123c216da28ec1131bd618146eb81671bb205d46f784f71bda14741bb8445189d1816b1a81131bd605946ec83cb018a207219ac3d71bce0f6c1e98df3066a37a2089d62d0226591219ac3351085044e056809f0226592408e8447a4523762089c00d1bba09b40ab80ad013e02ac6bf860502ca044c6ec8171017a20546f78e5f1bc2111c6ed93291bda09346e44605801a37741368157015a02ac38f911f0eee45ec42881ff0406376c6f08de326524c6487d823f060237646ef82e3017a01840d788870d5e18142ac90f51be521460068ddd02ae02aca73885122e602fc6ed8ddf1bc2436e11f9328912b02b496540a5817e53b2006c4c7001901462bc81fa801b58ec6eb800d017a04740288df321b606d40dd8ddb1bbe00cc02a86f70eca05bc6f280a5112a4ba2028c11d1afa01440198ddb05ee58ca028c11d001a02f40ab805100aa0024a1c4051ac8e00340ab80bd2c5e4632006c5a72c7a02ac006942b1bb6582c6eb8de3056a446cb1d400dac8a43e46f885731be615e46f383d9001a37bc0bb816b22363762006cde7089a37cc2ac815702261c843c9951b06d201440068011232e44861389628a1f3027c055820f1bc6378415d82b51bae029487c8dd8a1b702ac0fd85731be2436c6f3855902ae0dfcb258def07ae131c6eb844d2a364484089564b82ea05dc0b58dd7014a3762974cdf125d23782b24cded280a04a40b38dd8ac8f58ec08e964582da375ab21c56306de379ab20cde70ab20dbab1fc36d1bd558f608e963b82ca3762a8dc44d06cd446e0528df1017a37940568d7f2c66376c1048de11bc64ba46f9951b1bce15e488d52e9815a027c055857326061874a1d92e8aa37055c13883d92a3658d62269634aa37546c8cd80612c7300346ef83690ab250eab19c0a51be21c260da93ea814b37940528df32c6608343848ddaac6702f40ab80ad2c66376c01980550dde05c438b8def2c121134b1bd2cb1bcd58ce0528df31bca1c26b198de70e1258d60b88dee814b37940ab962f02e237bc35880a5251e378280ad4ed1bb502960b88def1bca02946bf9015041a376c6f181b50e1250dc15e8de70afa192c07493e8a02b37946f780bd02ae468c3bb9014a51f02f4181820f251e0b8ab19c0ab0b0250aa384c0bd02ae027c055837f089a0f5c384826304d237846ef9631847e0a82b17c2712c5b0bdc6f244cb84de081c1e383eb07be0f943048def1bd637a41c180c11056132c202562bac4e58a68cc8de4ac4f098c1388de11be6034c1f1925c91cb0dfc103855f11c95896a1b960b1bb5588e004810eac43057c7ac91b123821d0c00781f09eb300240058f58ac3f0a048728ddcac3b0564b0e429384be08ac149561d9bae056c1608de4ac37028c9655619a3323772b0bc23f053d58561bd837d1bd6141c6f6561382b6098c3ec561180c209a48d8560f87960f346f392d91bdd58361f186c10a0e13b2b05c1ff1bc60aec6ee53e9a45a4fa2997c0491afe53b402a8ddb005a06d4997557b8576375aa44cdf71bad51966f08209018e0994a1d82930456377a194c3290809512ea00837b041200cc3ff542d861a378a921c3191bc51ffe06080588f4b031c2024797a1ca377406387970f4a1ffc8d687cd07b20dec20283290ab250eca158ddf050250b46f2815f0b4f375c263c2bb1bc50ca61bd83d9101a49441b385a71bd2131c1948deea3330ad46f146bf808a35fc0ab815d02b605646f78de51bae0f84283804701ca13b427386bf0942445c997514f9b0237a2872c0c704de080c751c37b1b4136061da94889afb0f641e783d51bce37ac6f4833521c92f2616a8dde9057018c1e49198900744546f447f19bae50148c1432987960ca43cb87a52af60eaca8b432984ca031c1e586070c1216ec357832906ca46b43d4840509e21d1a194c3290946444a3b3cde50582375a2d3c00d06520a546f88265018e0f2c38791d1229e1eac3bd8751075610142d386070ab2158c6ee8ea31bb64f843b1d43b1bbd169e259832b1afa36042f283b0852b1d8c2d3820f0529169e10787630ab60de413280c7079635f46c082930ece0d943c891ad0fde1f343d485a70b56200c30494652af610142598f9f104220cc3f893ad23620b7426591548ecf099406387630526156c1bc83cb001a1d9c1b38791235a1fbc3e687a9236216ac30494652af6101416e84cb096620aa3b3c00d04ca031c3b182930ab60de41e58d7d0ece1ea43ff91b12af6101430494650966131c33282dd0dd91d9e00380c706f2490a3b1c55b06f2099406383cb0ec61d7c3b391ad0f2e1eac9ef836710061824abd840506520cac26285bb075637a45e48deea65f48b4015456f8ade512a7aec07302a9399e27b8f5c99c317ac2f48b588fd311dc23e8ce08acf4cbc3f485669653) (q (ReplayFast.packedGroup 6 0x7b46f380e51bae44842b1962124ce37942df827d1bbd013600985831bde03946eb80d7011a02fc6f0827904e604546f98ddf0e321e64418401385c637742c18def03da379c0728dd7001a11246f68013018202fc38e8deb1bc202bc283827904e6139c6f98ddf0ac6221ca908830802707b46f380e51bae11246f682e31bba160c6f7801f002605640af8dd91bca142cb248df3009a4d0c6f590e51bc2505418994ba809b142c05080af252e442c17881331e09004e0f68de701ca375c1718ddd2242035c0098df32c7a46c438391970de61d0c0f7835f06c258bc1718ddd01ae079c02686de83df03946eb912101ae465c8d88743235a0b8c6ee81ed2c6a379a009c1ef05c637742c18def03da379c890801f0ac60d9c8d886e3235a1d0c10181f11bc2004c941836506f637aa1b3c1ed1bce0b8c6ee85630bfa160c6f78027003e003403080631246377c6f483e709460ea4058870b0baa44fa0f7c2e31bba160c6f781ed1bce009c00680af03de01840318ddf1bd209fc25183a91be613bc2ea8563227e248a0f7c3671bc20b8c6ee912123621d0c0f78df304fe58b46ef41ef83da379c8908563040607ba1b3c2e31bba07b46f3912104f209cc6f98ddf0ac601840f1c1e3110d0b8e2c18def06ce09ec6ef82831be6018489082751bc202fc0728dd7050237940af870f0f3a20c48e88777015e00347ac8dd90606057c27786af05c520c60f68de70922128c4188de89eb30d9c13d8ddf00c2448413a8de1017e03946eb82811bca057c387879d050637cc05785831bde07b46f38f59089237b42859309221637a424888309eb30d9c13a8de1017e03946eb82811bca057c13d8ddf00c244849a943679eb248bc0f68de701ca375c06b837b2c1615641b3878f223e5294b144f59a45e160c6f781ed1bce03946eb9121004a11246f69639021a04746ec850b261237a47ac86e8ac7303946eb922f0b0637bc38e912101ae58e48cb815f2c5159261f786c1252d4c261f39308ac7307b46f3837b0b0637bc013800d00c600046f4805707ce128c1d086f909ce0eac3d584f107fd48be2c18def0e3a07b46f380e51bae448406b801f001a37ac9a183e11bb2056408e922f089237b428384e7094637a40319196a45f160c6f780e51bae448406b878d00c637a473cc4a321cd1c7600f800d0166030405883e11bd5160e2c18ddd0e3a0a040728dd702c207b46f3844d2242035c73c91c100c22f2273cc0251cf11c762c18ddd004a1c7405f8de104ea39e673c8f598ab207ea38ecde50e3a07b46f380d701ca375c0b0844d22424704b1e8df3059619c435889028e3b07b46f380d701ca375c94687210f261c6c2c18ddd02c21134890871d23825844b1c471d81d235fc05f8de104ea54dc2ac8e788b0748bc6f081ed1bce160c6f985630e3a03946eb8161089a448406b8e791eb2470238ec1ed1bce03946eb80d704e6377c38e928cac8f58846f28de3061a479a2c1d22f1bc203946eb816103da379c226912101ae09e42c191c12c7b009cb1e56458ac6080c4c5522f817e03946eb816103da379c2269121004e080c4c585631be648bcb1ec06100c6377c6f483e90ba604ec1d4522f81ca375c890816103da48bc6f3535381ae47024c5d35313160da2b1dd2d51bdd58d637181f10026014c1b24e7983da379c0728dd701ae007c00680b3018202c46f583e107ba37bc73c8de88f9b04746ec41ed804e0dc4b1a83eb1bde03946eb83c702c20f7c6f580c101ae44841f28de900c6470438787ab23a21f348bd83ed1be61564b1d8df10af2377444381ef03da377c1018ddb109a3782b1dc383080a13143045635804e448ab19c3731be158be02c800503d11c7638e8886ac5b080c8b95625a5b2379a990d3211bc5160e00f800d0166030405883e31bd515f62be85830c95582e01281faa243582cb1291211be5589612e960b004a35fc07481fb1a8315ec6a0562397923792b05cddd2c0f099c6ef826d05aa3792a44c163056e3792a1cc16129114a3e08b8dd68ef700a41b8476782c2058c3b344cb8aba09bc10381eb0e921eac3bd84ca9b333664aa050158d5e37640ac80b31bc20a0c006811d01aa378c15a8de52c4e0c0c94782e31be21dcc2b986f328564052008c15f0de60304b088ddf0dde1e2400480110fb209b46ee943b0ab216044068de68ec7057c060811d25f650e437786f30f121c5c087800900224ba46f996071bce0f2c40696110ab21d8aa1cc0c11afe48b402b837b0706379c6f8857906e14bee0af80c10002001c0018033021e376c390871b286e1e4c2ac880d1bce16046f992e9879e09c48d852cf9bca49ee0af9488a4a7003408b50db84e6436a8e6c20324a5453e13c91cca23702f40948056a1f316fc8a7405b8e92461c3c986ef06ca001c02d4dfd9bfa058c0ae8de51bb250b497d4dfd86f603041ec826b00c249ec3ec870f223e1bbc3c98dfd21f2158c6ee94371bb600cc02c96251bae11347cb928ca1f3018413583d91bfa03048e8917b0e1e1e4c1bd91af2a36375cb128dff1bb937f6060870f0f260dec0068559235e546c6eb811701ce582cadf89151bb5372613a82a104520a941f388951bd249443c591b31b92377c13585bf042d37261f38de924a21e4c37c837b018208fc6ed803305ce01646f2960b04e2375c0af86e8842b) (ReplayFast.packedGroup 6 0x37bc2d5802d03ee44722d5c275001a207c6f5838301821ffc37b86f90fde1eac2d584050cea13c4279848d1bd91e763ce8ddd06ce50dc6ed84c70f9a458c6f344c7898e02423f8d15b03f51f361bf8033078e4d1c02c8de90dde0f9c3c48def2a36169a3cec57f1be6003413784cb0162016c1b78de707b21e92265c26f001a02bc1e3879d0f4a379c40f83eb07ca37ac6f78de9070620ac2658163035e588a3d2c37f11151e7613e80908aff00340b982791bd602c406083c707da0fa46f38de924a21e448bd857f0ef64d1c0198ddb286e23946ee477b840e08346ee94371bb515fe00681731bd60fa46f483ed1bce49443c986f90f2245ec1e38383018209e44728ddd0afe1dec26380571bae378c87d87cc8ef7004c6bf80330ef50c4e1898dd88ef7376c3b1c1b527d11c7e6f08ddb0e3b09ccb18470f8ce61612382c26523611b7e150822904290de613083cb06f2157c3d287a9235a1d0c97146059bce377413080c1078e43946f983e907de37a46f7806306f650e42e7d1d10fb245ec377962e8a3b37cc1f78def01820f1c0da81bb1bb6377c12f87670a3901463bd805086cf00341b3925c83cb378c2e78de104ea09a40308583017a012400682bb03ca375c6f5860523364a0c40f94be8c0b034c00683c724b9173e13480612c3a02f40248013050e0b1410782091be2376c99a81b5078e011491f83731bd20f446f342c59bc246646f285832c3a02fc009933b0ee61ddc37991a3265e0b146eb4583823a169a1b3c0cf1bb2034c19acdeb061f378c0f2c2bb056a0af46eb87631bc906366eb815f0fe1044e1ec8ded04ca02fc1be81131bbe01840c68ddd040636820c6cded06fa0ad46f282bb1bae5014224815f207d044e13280bf022650ec2e7411386fa36843024017831a0c3c6f08df107c6378c00b83351bba080c1308dd9017e004c00683670ab2044c6f6868d0b72154c6ed81ab03d6461c37794ed023a4a3a089cdf10ab206341878de107c6378c00b83351bba080c1308dd9017e04a408981e500b90d9e0c6830f1bc237c41f18de3002e0cd46ee82031bb20d9c8d08ded025225321b3c1130b6e1a346f64335814215cc31082bb202a375a0c6c3e3001a0d9c1878de104c237c42c18de3002e376405f83e3002600340c68ded0d1a10442db85070ab215c46f78de7066a05744c5844d251d06366f8830f1bc2160c00b8dd9017e0f8c094811300ba1bd439b80bf07c60034208887f09e202c41428de502b606322c1c3e3001a160a2e7c2031bb9005e1f1800d01a2005c2c1c20306cf37741419498802f1af46f680d1017e0f8c00b85cf1bbe1bbc3a585831bba0a0c1b346bd81a20f8c91445cf87c6004c00684570226017408b940482270df40898de68b07461c8b9401781a20f8c006827f1d621dd402580171bae379c3828ded280a112402e926b258637a42e98d8086cf00340248573259250ac30e8ddf1bb616ec9f04361865a210a187c3e31afe034c13c840f1bc6034c98c89250bf20a82178c2c126320b8e6f28301243d02460488dd7017e37840608deb001a016c40f8de706fe02f46ec80b305c64c446f7844d13190b8e05f8de1017a07be9218dd8812302f46ec80bf1bc203046f5800d280a490c8df405b817a376405f8de1018237ac04880b300260034057827904ea09cc6f98ddd1bbe15741038f3b0e921e4c0f78de706fe07b402d832b1bd2045c1da94050a2a103213ec01324a507be060963e83db0dfc9ef41e782ba50920c6c303031905ce069914e803f376408e8173003e37840488099009237746f180a7013a35fc72f8ddb054209347364173801a05cc13c9274803f012400f41739bb2378408a811d0122025c1e3800d016220546ee81731bca0c0c80a81e709e2141c616818d1bda188400187350b0215cc3798de72a0e446a0f3c3c7001a13b20b9cdd9102a37741e3800d0d8213b46ec811d0a0e37b496a85810ae6379ca839490822b0a0c00fc8151bb9004e0068d7f003e009c0728dd703da379c0748013078e0f641eb83d1079637cc6f78de91bd6128c1d483a10b9e192c35e90e90e8e376411c828304f23774026c8151bc1004e0728dd72242035c00f800d0b0637bc009804d022a37ccb1e83ef016205cc6f59401250637646f0811d061d05ce0f381731bb1079e0f68de705c637741bd801f022a37cc2c18def1c2637840f388c10ab203946eb91210026013438e963d258a057c96a8de483cf04546f982e31bba160c6f7801f02e6376470982031bc105ce02685831bde1c7400981ed1bce039440e8dd6822b160c6f7804d0e3a004c0f68de701ca375c00f81151bc24a0c6f58173103a37620b9c04d0b0637bc08a8de1002603946eb82e31bba1c7489081ed1bce158cb23411583da379c1718ddd0ac6160c6f7804d0e3a004c0728dd72242007c101898b02b237649a190e51bd5013600982e31bba07b46f380e51bae4484026811503ce37cc2b196211bca09dc13e8de11bbe080cb0f8f3b1bd61d243c9942727e1045600982e31bba07b46f380e51bae035c04680bf1bc209e413981151be6377c38f856302e5079e00980e51bae448406b828504fe37946ef815f24d9013600985831bde03946eb912101ae128c6f48063009a079c6f982851bca057c8e041e7809a160c6f784a31bd2124400982e31bba)))) (q (q (ReplayFast.packedGroup 6 0xcb41998de70bbe0dfc569405b80b64ab46f340918e12376a02dc05b00a20a0c6f9827b1bbe0a046f2802303ca37646f181130d1a1454246405b80a20a0c13d80af004615b40fa81ef1be6377c14383890b7e177c02d93eb1bb6094c1158aaa80b708249f58dda80a3012401180bf001a35fc0288deb233a37a403180911bce016c1e8832b041e08246f880171bb6378c6f9942b056a0aec15e82650ab215b46f28dd70c96057c8d891ad06ca20b41be8def1bda585434694ca812301446f58049001a49da02dc0511bd60124006805b24e637ba02dc0511bd6008c02d837f06fa005c6f68df30ece09941e88063017e46c48d68091105a169a048c265017e4d443af86ef001a1564a158ddb29da02442c18dd8812309948e191be80b70f4403180511bd6012401180bf00b6005c6f982650ece46bc9228559006650ac6ed405b8046003405883e31be6156c132943922cd01460288df10706008c1078ad480a3008c0068d7f00a2379c1e5805b0ab215cc2bb856d1be60994048809b0412376c6f18797056a0aec30486071bca375c2dd86b10c96057c6f786e91bd20f9c24f9248813702fc11f802d000e00cc4068ddb0f22154c0da876524de0772048c3cb06f602fc37786f90f121eac194405b80a2379c0118287001a50ac6ed8033041208fc37b876528ca07ec28e949880a315e402840239bc2016c6f88023012237742bc91628123026c6f58de10046012c00681d301220f3c6f982790161024610a80a71bbe099c030809b1bd603046f0809103c508566f18de125de4b3a0e9c0a71bbe06bc1338de3013637ac0608de1004602bc1e383eb07ca0fb46f78de91be6074ca4481611bad074e03091d10ea21b7a053c0a703fe1c7a053c09b1bd603046f08023009602440068de303a6499405383c707d60f941f68ddb1bde37a46f981ab00c65304137917b042a48aa0e9cde3013637ac0608de10046012c048800d1bbe01841338f3b0e8645ec0e980b1078e0fac8e88def042b5224a568dd683a7377c03080c104f209dc6f98de5259e4ba2053c71d1bc1026e6f0800d00b6008c1ef925d1bba026c02592651bbe06bc00b8df301220a7c11488870e8246cc10a88028137008c0538e4e8047008c04d81d3081e029e1de80a683a70b8c04d802303a607be0d98de883a7379c02d809b002e37cc1ec802301220cac0e980bd1bb207bc1b2878b23660a9414f82730452377c0d7821483df0df420885151bd9074e031805b0136005c6f9826f1bce0f6499082a5053e09cc11492cf1bbe47442df81af2499026e0118de7012200346f581d31bd209346ef926524ba377414c80471bae026c374826d03dd026e0ac815f01350936126821127a509360e98de91bce37ac12682e3a3be3772126c09124a21e2c8d981af04ce1ba49388df3259e085413b921a83a7379c6f583cb0182008c006925d1bba074c14c8ddf054a49c413b8df31bca4b3c1264299801a538c93241d38046003492e8ddd1bce0f2c060809103a637cc13c80b10532377c94486af05da21446f24299879603046f1830d1bca4b3cb088743110d074e1e580c104de074c0ff8ddb1bc60c641868dd91bca056c38e8ddf049b58443a18dfe83df50b46f241d381823a8a054c30f1bb1008e0578023054202bc05482a5048609346ef8ddb03fe37746f190fb061a37640f28de4815302bc15280a79afe074a011c0911bce35fc0538deb00464c0c93883e91bd249443c986f9047e00cc6ed824d03a5008e1e38de70122029c6f580c106f61b7476e80af1afe37cc0118ddd015237a41f38def1bfa377ca5b82a503a724946f140a9878e379c04880a71bd60dec0608edd0dba37cc0118ddd00b637c41c48dc907e1029e02d8091078e02bc0548df1001a005c98c927507ba37cc1508def1bd2029c0198ddb0aa6093408385b8814f08a498c80a71bba074c6ed90db1bbe16fc40241d3a9821aec0e940a786564c6405383690f1e447c90e87670532375cb0481ee85331d9c17882c104e237920e9c229298206ac3a081d3236615042dc8215020e090c6ef423f86f61ffa04dc3131bc9024604d92711be602446ee85631bce15648b1409b812237742ac809b26060a846f980af2c85026e02d80911bba0a641718deb045215646f885b70b66150404d8de70ac60dec44a8df306ce376c11f942d23c243d430c83e925b90d9e0ff81ab00661ffc0e9873d0ded026e02d8559012237741718deb001a4ef41b383eb01360fb46f9409b9bde37a41e4806301820c04137942d1bca1ac40b1809a86cf012c05842e3801a005c6f98563103e379a048c55900b637c413a943728760a8412c85f70b65016e02d85590ef602446ee8367286e131c6ed803322c6379c2ad837f1be601641f483ef0dde37a46f787892586029e6f1844d2af5024602d800d0aba157c6f98de704f2496202dc05b00923774103888f1bc6016c8ba80a72411016e0098d7f00b6081c1068ddd1bb6378c0da82bd27d1016e2bf8df30b2200343ce80911bba162426592650162377c02d827700c23cec6f2874325b235f4a108dee81231e742bf8df3001a49741e3836b1bce16ac6f583dd07c258ac6f48def065607b43c7921d00c60dfc13a8767235e02f40488dd905820b8c8f345ab802635fc06087cd1bb606d433993e886d70f1c00983eb06d6) (q (ReplayFast.packedGroup 6 0x12e451a4261979a34b2126c027003a03fa10ac21501e203cc510421594be03bc5e841f187ce504a008c0111c7238541158e2e83df2a5c0778c0a83d71aa419041e99e3a046c75741e5898234320f1cd2d175e351a0eecd770242049c73541d38c8e0b2a0d7cb950bb106ae36b9398831b19b408acdf70595044e2fc840e809301243b140a9846a4a8415640a788361d7204ec17709d9026e2f9821f0bb90266015853f044a025e1cc93068103027406893db078901ee2f885f90249016e0668080809b1a743288b2e809717e45a040478c8a0b22011c2852831007e08094e4802f038499b401381861c12008c011202e08bc7d84011846208b47d0400f8c3218841f485dc801b032c1209410801701ecad94005872a000e2f893388003000c0068ddd2c52005c0698deb001a3774005827d1bae00146ec811d0002026404a80b304e24bec6f980550dde0044a7b400dac0e0002005c00100163774130826d04ce07fc6f08de51bbe376c6f1830d2c2d002e0028dd9000200348cc8de504c6589c19a8de0800b005c06780039bc200041318de504c25862000c00100063774b07827d1bae005c6f5940101a601346ec4003802e00146ed80031bd650040698dd91bc2082416240038006379c1e683cf1bde37cc2c092de800b005c05080031bce06d40fd85811afa37ca001c27d1bae005c1e583d907ae37aca008df3003e37ba000c0031bba46640004003800600146ed81ab22fe00146ed8033000609f46eb80170166028c02a811d1bb2500411f9636800b000c00b809d0026002c00786ef000a1d243a1917b0f26008c03080631bbe29846f44023802e09f46eb811d1bb2500405991b1295a06bc6f792d91bce0dec930823e800b000c00b827d1bae002c08e8dd92802003c377804503d2005c04e801303520014015823f065a379a007c0010006011a005c0030002003c00580230dde011e8c391731791008e00b827d1bae05646ec940102c237bc059805d06f65892005c00b1bc2000c13e8dd7002e02cc05187d92362463484186ef0e86001402e81eb06be5902007c27d1bae005c05980932305002e001827d1bae005c05980cf1bb205648c1400384fa375c00b80b30406081c0ff8de11be2376c06980cf1bd6376408e815900461f64377800b0006465a005c0170166028c02b837b2c6d000613e8dd71bca057c00b80b3013a004c0058ddd0096018403180091bbe37a40dd93db1bb600046f5940101a637646f0811d00a1000600980611bbe06ec0318de9002e02749ed8ddb0012000413e8dd702be02cc05183f3001e378406a8051280a011c37787172596379c9468def00b3142c98440478412005c05980a300b2512c0234051821e4604a76404b8096005c0598deb2802034c6ec8ffd1bc1012e13e8dd702be005c05987d90dde028c04e80131afe0fcc0078de101aa378c15e87631bb600cc104944b248a011e6f383832c65003e00b80cf0151002e13e8dd71bca057c00b80b30146002ca738e5f040e080c6ed8df11bc2034c6f580230fb246c48cb86ef0e86000c007805703e20decb20402380c221346ef400b84fa375c6f2815f002e02cc051811d1bb250040678de104064b2c6f3837b0b9e0004005917f2399005e00b8de70046011c1f594391bdd011e00b96368047005c6f3832d002e379c89180171bce0f946f4806306e21564023802300a237741308203017e1b8a023c0171bce011c6f983d51005011e02d8def004601446ee8261017e080c13e8047031a379400b8de70096444202dc02300a2377413080bf040609f4023818d1bca005c6f3804b001a0f341ed83d31bd637cc6f482852339011e13e8dd7078e005c6f3804b004600346be8df3008e37bc1e683d31bd637a48ce8115088d011eb1280178026003400b809700b5005e05380471bd6008c05f80511bba0984101809b0f4a005c6f98113035e3fdc6f481b387ba06ca0d7c013001a0434947411380a237740238deb0136008c1018261014e02fc445837d1bda004c0068e5f1bb61afc6ec81171bae05848808dee814f004c006805b822e016a04dc5630abe005c6f9405b808e37ac01180511bba098410180bf1bae016c2ac809b1be6005c3d2916707ae37a46f7801f008e37ac28793088137008c0288ddd1bae011c6f58261040602fc6d083d92c8a0df42268ded1bde024628390fe80b7008c0288ddd04c2080c05f805b1be6158c1ec89230dc5016e6eb80471bd6008c0288ddd04c2080c00b83e30abe0dfc49188c122ce432c6f48def003e143c1da840c808f0d6401180511bba098410180bf001a4394302837b079637cc445855900b6377c13f80b1008e375c048883f0b9d02460af809b1bc9016e0288ddd0046080c13083cb017e0dec445855921ca37cc1ac860500b63794142809101364c4c6eb409b82c258ea048c0511bba06bc03083cb0046098410180bf2315016e0288ddd035e01841e5802304c2080c05f927b2315014601180bf00a20a0c13d8df31bbe016c6f580a71bce0dec14a809b012237c2053c051015e0dcc011805b1bd637c4107838315a9026e019820900b21bdc3b2829280b7014413d8ddf050637cc01180bf00b637c4107809b1bb61d342dd90f88137016c6f88049002606d49ed81b50046083c028827b1bbe0a0c6f98049002637a42df80450056) (ReplayFast.packedGroup 6 0x26c28c1c3590c924e5a8c0c421218145fe072816d12e945ee7d1868d1f5941ae88a8dc09893312415786350c7641aa51ac659134610fc51a4b2d9cba4eec2e04b0996122cb28bac5bf205145ceaaf8d72a2cb0f3c8b251679c8a05047ba5157a2ae308e6118c6d0b4a2c428abcc792a8a2c728a7cf8b09f642b2381c353069e17d448044038e06100a53dca9b14f61334537514997360a3461c5135851a2e62381c70300d94486030805f00c638a2527ca4f09cd43e63678f30a1d3192c214c429084e00aa5f4c06317d1293e27786cf0d8928fe51f8a4f1482215c63050e588ba11bc57d50dda63202bc633451b8a4605ac28d50db887e443a406c6cf10d2147c406851aa1ab1aa42f082f92ada557436250cb81360fa48a65083807a077a81fc4b32a49405e23f8467136540566a58d15098a35a2807cc13147a060c6324ffd8ce2192a7fbd2ab09193fd62f9853f043a17627d0c21f24793e6632984b901ee23f26f5cdeb149a12d46534f9387d247726a6c09f015a1042684cd091a99316626084bf18b13dde90882ce988331047c284f32179310627a90bc958b51ac56281c903962cd251ccc41097628e27acd07b26ee3fc27a7c215128203dc4bc4cfb99f611c46af4f43806202f409180549e830a7c8154f3b80c2097c8d84c6781a610424cbcbf318ce11944cb47d18fa235e279cc06100be389a436c6d110d93c1678d84b52729315e5f989b518ae11ec68745198a320f1276ec5eb0bd22d52768c67109b621a2752c6050b1d3a8e230841b097e533274fc5b711853a5e33184c1223139c63b48dfe9cdb11cc33e473f806e467c39f48598c9a2162735c30b237a1dfc3178f929cbf182c99c4e4f8c72159271cc65f0b3619e2709ccf10bca32226ffc7d30efe061c8a3925709fd2f561f483a0935317945e0495192a226a453180ef17a937f60dc81de9be7009c00e81049be3147c0b3897a9bdf183c99c4c03a792300a6f6c0450aa6493a511c0b5289d269e1d683c9231d1ca625781450e521c9489c913b1dc925eeaad819d0a3d1e06183877f0f021da4409937e9287250c51180f101de2f4a4a1c9a7128603dc4bd45678cbe159a0f7c1ef13b537ae25984bb150537a69318c0a9bcf3a1408d8eec9bcb35d42f18d689853273c2f189d684d309b41348fda912b22546148a8102fa27126f1c9c71312060c4a04de1a692200a6efd49f094d114620d84cd08a137766798d48903f17a440f480d81a22032443d2b3110d0de60bb960c840b08141bc4ddb8cca516a6ecc4ad28b9375e0b59310804315040104dc989724dca6d0c203284536461e892da91cb19044724d838dae57226c0c0d3260935fe0dc92689afb02d4a6a4d77805e55ca683c3e92511215633a885486471b3c19144cb829a132a663c0cd2b891f0e0db87c298c319449b746278d3a189a62dc65326d131361e7956e989319449964c478cc2514a616c66b1eed2fa60618ffc979317a45f44b838bd6360a5bfc0bf1d49215632e885496832d6c5bf4b2f89562e0a569c6d729412aae6268c61098a316a530d11506da0f121f6c5d70bba0fb46c8473b81921cea51ac041229128b61169532931b00fc19783bb06a1262e05c8ed0930f05bc9fa4315862a1ab24a6c27f0ba64d8a08fc11f1d2d1c360b1870c921f120c369851a91cb191424b48c181fa03ec29c4895912a05fc0c38a2c912b489c4c3488f896611bcad2488b88fa3fd48ab41a78306069a443d0d1024921fe32384a1289921468eb8840909b05ac949484383ee070241fc483088520c63ef85250a8520be241811701be039c221482d8ce20be489a482b8bf24562411c07f1136096a40fc4b72751207607891d2821b193479c410b821a042c8c248158cae3a4a406c3e30045201617e94b09007556c207851a8fdf03dc25c81448fa335b42ff8d728f9b0f8c20847bf82ba056c41747a580ce12ec86a823c8f3b071c0e48bfa8f2f193c3288c488f2317742eb827f0c4111b6487846d188e267c2348cc68f171104303477b808657aa3b3c0cf03491d8e11281c08ebb010c220912d02051d4625a9562859b51449e4428185960b3414087f08e9b3d4408e8f028e9315442d9469789061a5a3a0c65127111cf68ad8b948e4719348ed471f85da0c86190944c8e3b072c38247098da256ba382c65310161a943f187712b9e1512374c5250c5651a42ec46e388c6210236fc45923951b7674a8f4d1c2a3bfc7e68fd1075a208a35fc4b32a711aee0bb86c107de04d427743238cde137c30a86c286431b4419183211c261b12304cea91ce23a0c40a8e9e8c0f010c8e383528c0b0ce489145cf81424c0221cc4b908710d8e1eb84f5088a0d8c3df84808b57018ca3945a7901218c42a14583843e576c2fd92a28aff17cc083451d81c204f2265c0e102ca04f2263c03b0105125e19c8370888f13049e543f189fe1f4424a437389521304a17849686d7177412c83e929690d9e6798d5e86b317c4a81429383960a4c159433d867a08240ff8f4e867b3d0c1018f40866b17cc10f825886530cf41d343138fbe1da4a498544861f178c9ac42f185e2403c0ff8fd885e3081c1068f9885c70bb495a42c5a7a60b9c072943b059d0a6631890dc852b05f4a514293a8c6151a095c67d02561c8c40c426184c2341a13ec5f904b509ee41e915c84cf))) (q (ReplayFast.packedGroup 6 0x3dc276dc1352215376633890d498eb0fdc1338dd918ea11040aa4dd998ea494c4364c758332123255acefb1e92048476d4a9f953e2ad21fbc3f71825235617c812d0f6304d4a8443f78f623194133865907ee1b344438c6d24c226523d8c26707ee1b348ac86690cb248a42418c6d18aa317c92e8c6b097a31143d885cb18e51ec62948dd90f921fdc86a43fd8ca6437a1fbc26707ee31b46098c79132a2d1c73883fd18ca1ec42548ffc8f63193c3d843fd8cb20bec3678135179a31ac9348c5487ef304c114826705f631b463c89950c9e2eb49358c6508fa061c1fb83ab2ada04d4108821f18be3cac63984a92b42559c18795f324720f04a3883d304e24cca1fbc64f11aa0bec63a8c452b4212ccaf99239078251c413183fd07ee058c8dd526b8cb20bec36792ab026a2f348688c550bc249a662f8c4508d612b4a9d526785f249966fb95f0a4c3193c33486cd05f631d46228c55096611943fe8dfe953f073454f50f985fa43e292ec669101a4e8292cc03f06a1495e94382549d4b1924752512b9e2e19c4a4682c509c204f2737c2ed0da2513489586c48dd739bc37586e296af1b446c18b570a46137ca945253801a52ba5abcd8316ae13843cb4f1789b63c5a928c6610e4523cea1e88f326e128d6065808691a7234c51a4d9591a6365279fc8d31e7d43a646990e88853234c214471f91a61c7a406c8d310190fb646983ec9183234c460498791a6261a190c8d3064107c646981f0a49f234ca4e453991a614e2005c8d300154676469919ca49b234c9f4417391a605ca011c8d30045492646995e49073234c41c524591a65782921c8d32bb948fe4699380a47b234ca3642f391a60bca758c8d31d613dc64698f7085d3234c1744b4591a62d1211cc8d3047148be4699390a407234c901522791a648fa424c8d3109145ce469948aa2bf234c9fa4e4d91a63932888c8d3269d42de46993749e4f234c9a14d7191a6444261dc8d325d91e5e46992748163234c058402b91a600aa2e0c8d3216d099e62585c104ce1b3432a8c6d147a12e45d680f7069a43445a38c55039a265436fcf271ae1170613386cd0caa1e5c17d85c1110e30ec6368c750dbe311282cc71d15a9170613391c518da172c32a86cd18d6311463985c11ffb04d462f45cb85f255b42e587fa9bd33b0c8a64851897e2142133cc5504ce31b47fe8de91ce2337c7954ffd896231926f4c26707f231e433082fb25ea2eb266fc21f2ad931d62f48c4484cf31b463a834d18aa37a479586cf19be099c26d93149e57178c6394e718bd62d1a6f4c5f10d9e1ab43218de104ce315463c8bad1eca28f26f0c4db272d337e63c866108ba0bec97a8de926cd31d64698c6d0d9e0d34635863f025a2a8c11c848b16af234c3678b5698d74344959802098c744542c747b185f6337a36fcc6510121ec436f8c5498a717e48934b2d85f656da4c9c5fd2ba518b69fc862d2a75223e2438dbc903f17e408347e5896e223c315862d0fca06c23eec81f1e55099e25582668f6717e403f82588b830e2c25684190fba16446de84570e661ecc3d687f7227617048af84948fbb0e2c3ee915f1659263e066840e85f71a6417d8c7a8e130b542f88399012e176c29b92d487674e5c324899285f748f43848457244e0ecc17d8c65131e312a384c2fb189648bc384499385aa025a384c6a10c6a18cc51e8bad01ee5152311c5b70aad0ece36784db1ba6191c9cb8de085f7489c32c8421076600641a586230e121b34334813905f6045c17c9513059e359429b95368e13489c82c93af091a43dc91343b398c6188c91386710765188e34d8993244e41649d78457180a314c31186cd0cd21c2407781351475188e34d922720b24ebc22b862298a71a6c9139059275e115c241862398a631d4311884098c7489c21086591ffa489c2109059275e0264197833326f2136ca89848c8133234c1a8813b01313046761864a8c471a6c63586a10d3e188c40888130fbe45cc2d343b391a610841a1834b07665772384c7090d421a6c31a8c111326318c7388c04a45f04d491352298cd2120c6e950f789b61b3c98a4ffd8a623ff282cd227026a04eca774ec391a64a926e9c8d309b6203462b4d7b8c16488262bc4db27cd0bee17d86130d891c26914870909b6489a384c69d18be48a4271923d0e120b4462b470991a61c2482c9415044652ba62bc2ed247a48bc368848d132e374c62b85ef0b5e43dc7614c579af6449a4cbc99718ad48f634d8c72a45f0bb4917869b0da219bc362860b18e548be2c8947d0da21a6c2c98c732457195c2f786aca4533c5c913c69d18bd3c5e78b944c9ce339c4157521f8be61ab290ec21b0662486e46995b280a302fc028520991a617cc7d0821f0bb64a9c0b94f2d819e3cb22c3c1f70b0d477e069925c978f2f1c08b4741882e1d028eed05f1fda158c83c43278dae0c9a8edc5e528bd475e2f985d8a3a71b5c0cc82e70649473632b91cb8bee43aa8e1c6570d5946fe34e8722a37b04344e94f678cb24aaa7adc12906793b7e76f81211ecd3c060ff8f0093cb27947a681ff1eb53a5e16c8e96a36712441d051af8bee45628d1c5b11f193d4e34e8f52a343118c428519f8a4e0a4a8cdc07f04f946662fb91c4a31f023402b4f5f8d9e3d7a447c5e9111d462e0ae818aa30f122c0ee51858882) (q (ReplayFast.packedGroup 6 0x2bea89ec6570a9e4bb26efc64909b6377c62b4b5d896e12b45ae4617a876185a798d13d1c25166e2d282f91e6216943388c230cae19d42c892cf008a166c367886909b61b1498285f70a6a2e54164912705a54c16689916103b210ac88b459ba59e166a981c6711eee5232980cf7103360c92967cc231e62169433a8045259e19c432b931ea59f14bc33886570b224a0c1a081f727c6076401580e703a6314c16949a99352301289bc03d00820552798c5991846164448085f50a5e565c46185a52b8e3cc417e9136a50714bc8f1d4d7065a55fa798cc230b2224042fa95c70d5214bcacb88c30b4a3cc489bc2272ada1692872c67113261b1414182ce9a1735ac2f28cb4971310a4253495d93ae179c4b448cb92ba232c672495d89622e2244dc6990d3635d22d2c5990b4a305c61146eb896e32722d2c5990dd6308c44d85e10bde17d42fb85a517a230346048bc1226e197496745a58b4a312c4ca8c7b168e11dc079953491371bac2d28bad1846164429786eb0b4a312c4ca8c7b08ee03cc32e952f0aad1bae2cc895d0dd619d44aa90e505a6478c2f08d0b0332226c90393d2a3c7308c33a90e505a60c2437550e592aa2574611852f0cae19d4872918786624f92872c6730b224f8c07190e50092039c8c350e58ce655fa071c0e31361342e58f8af313ea1a6432e946095d32b6c25d89ea959f12dc4f4495d92ba2b3c2398af292bb308c2c889010bea1784adc8ae5163e2bcc25b943e8dd725742cc459b95d2166c5858ac112aa2bcc3758afe8c2f07ec13a82548b37166c4ea8c0119de185c6a845998b322b542cd8c708b3316942cc8b1899c74394941495d984619cc32b922d0b22308c4ae852f2b2e075c29a865719c52576611895d182f14bc3398afb8b220d2c1a19581250d2576611852f0ce616444ae91612afe07dc8fd495d97e619d42468afb184619cc32b895d05a648b461185910a5e230c33994592afd25762c8852f0aae17d489686731e6a230c685850d29ae107460b91e303f220f41509435022e347c0ee895c9a17164429785570bea44b43398f3511860cb4685957f0e0602bc05180ad107a00fc15081171a3e07744b452fb8a5e0d2c94352f583f2187a685c52f0ce655fc89181f92bed2bee6118afb0b2214bcacb81d70a6a195c205834119c700ac07493e295f7308c2c8840b0bea24042978045076a07645d585870f9b305c3e64aed863e14820d7d43b035d2ba657d8ae908c62bb257dc46f08ba342c2cd8afa95db338c2cd8aec95d333242cd8ae8a5df28ac0be818313854bb621d864aa5d34dec12b41a3814602b40d152e38ce255b441e9252a5b719c417f84e10d8d4b5625d8d56a59f12dca9d4a49896e2922964c5e507164e4a044c08901a926864e0846f13413df62f48f7ca58b060ca4b52ad8976320a952c1d30fe134266848d28a543170432552978c92129a947c83d251d4a4e2568a5499cf027c673528f827225d2946c03f02a909ee9e990c904f54a2632c84210c954a1e32c85c127c54a0e574846315d949ee17e80b0a4ef0bd417b80b0a40749c49015275865a55f2939c17109d9230632488c10885420e08e8f1c95a309548418256959f2b4422e8acea4e3010c22151338cba12a42609132a4df0e249bc526d87be1812935c1770161167e5e6859ea4d352341f7891c8d9312a436447a58bda1e927b2c4b91ec92036367880ca4c303ac95793cf10b92a96266841b08ba12ac5528840960704d4581525385f248f66fb82cea47307dc2c5522987de20e230bc4b12991185630b8615016146ee16c86e89477310c25d8a3aa2fb31cc29490d5a0462b5282cc07906a1207623b881ca01f04648be4c4f955613042668c4e9df71b5c0cc83249db712dc0864e719ce231b2307c60d0c1e02c26f0c60d29720f9499c4c6398c64ce26c1d0c9059d35ee32794489a630bb4338948d0ba22472428d17102791c7e25a87228d93118c4284147828e126a133c6c904ce0b8e33482d10e3d099e36482e304ce28f425a84af18ca3c5c62f426784ce0b8c63c8a3d175a2654afa8b5788d631524c9d56b0d89099e36486d1165a099a364c6c905c6099c17d89930d9a36f42c88b5718da319451e8b2d096a41645d64b578d92264c6de82670cd21b342d982f9262a52c42708573105e0b3a4c9c6c905c62d5c0d08c6d147a31e48078c65132a11f44c98e711e5635ec2c985af1f112d5e13382e30d921b3c6c18b57165a31e44ca8bad18aa317c077846b095e34c26c1c6cf0272136c4bd48f38b82110a406c80d0d851b26609826718da1b243668b2d09060b8c327845705f62d5c80788f318c92cb62f091588d931b24246499398ca12d463c915716591b265ab8c6d08ae099c32c82fb0d9e31e462a8bcd132a430c0be881110361fcc3c2830705b230fca9d84af0976317c62284db084237849bc86c9132631ca61fc5e10d592d5e1718a3c946f0d1c0154a33946612ec25a8c3e946728dc2598a3290db19bc30586ca8f63028c056819c87ef19c443442e387ee099c17187b110da1b4432c8b57110e360c291812d09be102491e4b5784ce0fdc17187b110da04d45ab812d1cdf19c47374c75807e0a9a3d8c1350332063c0a684430c8e39ba171c3f705da099c63a82e30ff647842418edb10da3bec13c82a1013e1ec277dc86d025a) (ReplayFast.packedGroup 6 0x3d3408e8efea88f2bfc58390b5161533866708b98a88b25a42f6899aa87b35cc2f18d66a6630a1c99849b99e22187204ec09d13714ac632792b0a8730e2c31354378ce20b2c90886c6a4330fe490c4ce18bda32fa4cbc151066908fe4cb8994806700cc11f429da45a0a72659cce1196513260c384c8a53718ac94d50a587de1e425a8cb51097212ac53c44fda14a5432264c17d140d130e27e84c9098550be2f486a4996732cc2f68b8e9a931a6434e8d48a85b4ef496f9378a84f3b0c94454258156089c9534df3888237caa11c07d005533ce6798b98a8434de44d54df39be64ea2a0cc1a32125421e24783f9210d5056a238d5ca08f33e48238cf0a7f34fe46b35413891e1072a02c0a101461882669c69919a550061c195f896bf2d7c2f485eb169142168298d58a10342141bd9080a7f317a465f4c83abae09525afcb5f0bda320a9fac6d30d254fc64cd85e9139d4fa62578c97896a325a94dc64f253526169778984a3e7329c2378c889a7347cc69c52b9872e4c1a67dc3e70bb5277e67d89dea3f33dd408e8f229dbb3b745c585ed196137768fc896899e717ac6b3436799e60d9c6ee84bf1a4d47e62f589ce9dab4ae420e4c6998d251fa4e4c9c9214539ce8fc8ed497f3019c5fc4de79bce048c08e8e72a7cf4ef4a5e8dc0a7c3178c58853dd804e0d4a56ccb0b07f62b9256bc3df0821163e0e08d950b1d2b365668ad713ce4f7456c53db9bee0b1a4cbd3db138d11a62348996a7bf207c2dc5057a0ae31ca9edc3fb133511a65f98468a7973fb40908f02a7934f242ae855f20c94f267f3855b1fe54eee7f3837b1fd54eae00785d8a1eb3f3c87a800f0a7a44727e7cec30bb13cf67c4811d1e793e567ca81ff04063eb27cacfe104123e527e2cfcf06f63f129d4c04306a545d67da837b1f6d40462a995fc9ff73e3c70c822f1fb531a6101901122ea40c22c6c37d0b1931667fd837b2001313ea7a8b7095ef341457b4aab989e2aac62c8c68a65700c40178000a6230f8428f4baf81a64caa4e4c37b215d26d69888bae88d311a423d8461136911a64e484691a1d4e661a2840a975f41c41bd906283c72ebc0f15395a5be4ae49d05057a0ae31ea686c3fb197d078e6868d5d099a078a5d7cbaf29c2078a9c9d4fd20dd4e460fb95b0a71309e430e4b5199b612bc52f46eb8dd62d42539c4b3095a12ec5394a01940212ec5a445658a5a17fca6d84450ac92ede23f8467135d286650c84bb176d4e069c084bb095a28129c0c9ff095e2d329b3c7df1cb9291625784ad148942e629c93e288c71984231936696f717a40864b6381d64eac8a9441388f22dec20990b8941b283407b8b628b4f19e440888130fbe169a31bc637086d1a8635186a0a6ff0d24015537b995a119c62253778cea16da9bad3751021286650a84ad14314dd63268a212bce2f029b9c5b70a694dc651084af17d54dbe16c9244a6d3233c5c94b3982fe2ce29acc91726b621da9a9c17d1e514d461468b70a69f4f3c9a4d19b1e5a1eca9a3d22700952c8e34d95b6953b2a7455981c916454a0610887b2967b179c59e4f4f9e9e08544d24a498bca266a4b9c5cf222124ce4b98932948729245214f29945e061c5414c2586be418a50dca1b25023ca461253438ca6579a3f2c46f0fc911463328450945b02d451642998c520a62917c341245d038e21f80e28b0f14ec2c350db8662436a6ebc0d11bad31be1338c6ea5b71b3c96d5189896246222e8c2d50ba14cee34d944486d70dac2ec533785a206322d3c64f0b4d020603a808087e312a41f844478952111a187c69b061d0a6634f82989757030cb094a7d8be657622e2c4ad0b8928a62f78baa846f17ac11b452b8a56150a50dca291276061c53e49339266286a5dbc4af176d4cd62fa85569d4b191c752493f933212ec49f4ca3aa92328a999c2d929454a4e3379292a613103c20e52ad8c9648b4950c43f1d99262e02f898aa52714e495051f982363cf240ec6330d362d4c54a881d13b1326e34d8b5308ba348253bcc9b14ee12b45254c9b895e12ec64d4a81aaca2a0425d8ca4a07f1aa412a46eb89561baa64ccd0d09663242642c927275a247a63fc8930c95215e98484bb19311a8642b86a1097612bc63f4a49895229124d0c9a1190a292250bd03f142e12dc50a503f897212ec5d94d119a22297425b8a4a9a2312e425d8c868d431a8442b9293147d27be4f784bb15bd342625d8a8a99d32c2c2318afe99ab335452f84b519c9335625884b9150532b664885e51a392bee57d8c890976297a646d1f91a112e1e674846f1a212ba616b8219026e02c252dd4ff190612b466a4a5995d24ab452c49a1990a296a3f4c7e913412b765ac84b3170d298e56e8a63096e294256ec4b9097632324f4d03f15ba12d44f44ae9897212dc523470d87b61c32540d56515012b3e57484b9159d2b8e57184bb13e52b864f884bb15c12a2654484bb19594ba697482549bbf19146ef532f988a12ec51e4b5796ae2652937c4bd24dd4cb609a8b06993b327452684ad14f1327625d84af19394c8660c84bb145d4c4e3858520a6230e0c1bf905ca61329d42568a46993312bc64c46b58cba1ad2976c6570bea4aaa967c03f1a7518b62d2862c984731cc2f38b4695f712e425b8a4c8b4b18cc218459b833204922cccc230b4a19c42cd85990a5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b744b687cf1c2620ec34d8cf08f9f1a849c646dd8aca1b742cc896d0ce20be4ab6821913261b3c85f8675103a1f3c465893f0d36318249fcc051cbe2a4a465cb23119520769c586a1a1ee1a822b2c5990c9a215433c8811102e203c3f590c512ee269c4b68e13127e207468889a10aca298a4d3c97710aa166433c88110dba117457b8f31103a12dc25c8a4092ef16644b687cf010d25b657b86dc927f294c63e95e71995232e6028e5f14d51f3e35187ce8dbb4ddc2cc86dd271a30f441d86290c6a1a6c33c8c051022454c3b48a0d2b0e2bf44fa8f6515e11b7636e93770b3243dc61e86750d42502441dc7230cc2197c5ee8a6918ae332236ed3770b3230f436e88550cf2204457d881d8c9a1ff40868c9a8dbb4ddc61e8599010d14ce5e382ca89cf07dc16743118da239ca140c64905010bfe368948d24d20bfc2734087810e18a44e441eba83625b2043cafb1392341440e404796ae0c4402386d1010e46bc9714087808e195ca80883a808f07ac023949303d6021c18881248633210c97d40878cae472c0f58087175e011c36b81990a46195c1a586ad054e110469d40478cea07ac1888087107647342cc82e727a604d40069561008e56fc20a88cb0cfa20443d787c5086233c464490cd19b5011e20585f72b8e08a430c86170b6e565c2998047005a0c6424790871cc242cc7c490a7215609c4060815b134d07ae0f585f70dba021c339865705ce249408a47cf9c2626a472f95c3128107ae0f586dd8cea3aac36e85b70696565c32282c5247d1b7604383111d2a19d436e840b062230f42cc8a330b6e1f3a36ec3110dba0b9c9e9883d27b51b7636b8311010e0c6492d8baf0a4212f46d1859910aa19dc40790c510221fcc33a85b7010e2ebc18c8a35062251a46fb801b004a03fc6f386dd13b224fc4bb89dd187a2b840e3896893b3215433b8811187a193468290171532579c4ec4eab810e19d441d85f7244616dca6195970c8a0b9c8bf82ce9d2b1b441778671123a09e4ab54e738ce2264a4e4cafb2b6d20ee043831127a6571caba4087810e14bc32b883b0bee095412d803f13922b8e10d9286959b1b5c98949c9a30e0d3a41dc08703d70c440f544d79d2a082475541eb8ce60b9c9e9883d22fe4572043c67515c6021c0f585f704b601e41a185f70b6e14d48e18b450dae12320f5c0870622474c09240878cea021c2fb883b04b5021e18880870cea07aa043c3110b3219d42db84d70da20bbc338891d13260284141827f010e00447c68aac89af19d42db8311187a166426b840b14661f3e2468779a2c6107226bc59915c61b5c18886190cea16dc61e82e716520c940b28df70336460416786451f1a2b348b183430696135c26584430a2a497c4e444d782ca13c4248813b248603fc78493af078e136428a89c91762420417281630d621de43e784d695c72b8c2cc8675091e102c2db90ab047e44b44d88df71ce5488e2db803f0a6520ee91186450c4716dcacb41eb85ce20ec0f586450c45488e9e9821b0bee0b1417386570c2e360c01f946295c7195c8968ae3064e3bec15c89b1259e4c7a571c65723960c442cc8675061215448b18c3d2b8e1b5c17393d322560c94113848b15c6066c057930915990c46188834b0a624ddc943822510850c46a4f90bf062107ce0f993aa90db26c40aa4311918619d42db8673225a14c432b829d0cae17bc4618531062219d42db867305ce0b243258573094a175a188c8c30cea0c442db86730bde195c492825b007e4c7a188d12d136214c42f7865726ee19cc18886ad063a055401f9223069d0c462f7865706224ddca4f85310b324e34339864b10da105433e88110f5e51aaa52c5ed1735528636b82ef123a49a496d93010c21527e2f78308a93b19c419054938bee195ca4954998da24562a4bc4b30219524e1a1834b2436086c12a831505ad5246ace8d54a6d7523c9b58722a91f2c2c2598ae4a917089490d54898bda0432a39c5e51ae93bde59885ed1781397e07b948f1dee19da319c6332b6d315e07b88588cdf0c8c305866f1cbe315ca59497d9bd656da4bbc977282e25f27dccfb9041240b2892c6d105da0c94892816522214fa65b493e90ff9405e32687fd1a0a1a6c65e4b57a02e2d5a627d4f5189d372e6e582fa9b9f257c0778b269b97372c1bd8dce880702ec20154718732026a1b5c21f06d52bde53e803f066928ce17d8a332b6d18b633e88110f5e513c567862d15ed313e6278c90a8db0e641ac8791280a0f8c28c546b886251646828cf88b4b16943fe4c4fa8b217b46275377a6ee230a667d43b03e6495a594d43b199d2b8e2458b411652412a570cae12b322b8aa34d575061a0b5a554c4730e651f7623b87dc9543197434c91d50e4620445548f9f0bd22a82a32c4652ad12aa655485ed15bd3f861038fe08f931f2458e4af5961a255c2388af4a7c34f8458d5463a47e43a2a2fd45f0c9551862fe830e85ff19c405582ff1325517e0e085c0a8bb0bfc93d545b8a0e08e417e886890db14dc63f886ca26b090c77d4f0b93ee2b9c0338aae98c714dc63149fd93fe280c77489fc8f9344d461b4613872a02c2308c6130c2202c23e3c5290f8e1f243f087f723fe3c2c2e35459991217b45b25451a8a22c42a2accb50bd23582a29c5e9191151462f48ae4a89f2ab42f68ae4a897) (ReplayFast.packedGroup 6 0x130e8ea88110fbe48d458d4185860232c48ea88190fae352c48f89cf202a12cc23e92bf0f06130c27f82710f7e061491942e98be60cd460e807926ca0ba423ad0cb02623b0a189c66f0b6a280c33791d510221f7c37585b5008e11d442e897713b22b940e591ff062626640798c8693b31bac33785b508ea04d44bb804710ba475440988110d32287432695a11ea62baa4bbc0470b6a19bc23a885d12ed11d623a864113b1287625b8a388cdf28742da8047146628ec3374a418136432c1d0466f821a19bc4f44a3b85d6217251ad38d0bd247cc5268e5f191128ce32e8699008e548c391804715ee217250ec6eb0b6a011c519865908ea217450e8a352b422b9251ad5a1021a12ec4fa4a1d9962196423a8d09143928ce3758047146a28cc7a795e8947317a4a884a35808e296432e86990e464fc4ae18cea946751445064a1d8cba1a6442e8722941b5684567810c94071b5c8ac89ef85ce44d49e949d98be6307438090cb24924d92375c6eb18191f7632c84748dd7011c33a93cd0dd61f7442bd57918091f969b388108fbb2f042da87dd0dd6215c02387e513b219642f9831526c927662f985e904aa096c10e8079292e19d455e89d90a6e4a1a4ecd43b23451f762da86eb23aa20443ef8bc10fba196423a8e5d18091f7632e87dc939317cc10f914d254e183c9d5485790ae2f045dc8b7a93530fcc89947e597ea1f945e8485790ae196423a8c0526ea475242bca1716f62f023eecbd10fba25e2375c04717f516d602385b50dd6215c65985992b4e568455849a785324a6c39148578dd630323e7d5a716b11bae2da80470dd63b742cc8929155a475440887df24691bae2da8ac1166216648ea88110fbe51d22dac0471ad2166402386990cba16d45c586eb1dba2fec39189c90b32475440887691026166402386750c9a1f3c56f8f5316051f3e2dc89a68dd72e2c33985990cba1a643758edd0e46215c94493d3027614dc94746eb8f9e1baa2dac5990cba1a640238b8b0b6a3b744ec804723aa20443b486750b6226a24ecc723139304d465149a997f62c444d3c199027e0c040e3958705663d3406d8df723de3bfa2dac0471716269c2cc865d0d3219d42da8edd0e4627bc50e8a891472215c0e3942d1f920d7c68a49a78b32011c37587cf1dba25de086813514b51f3e8ea88110ed2197434c8a590e462d7c2f68bbb148e071c83e46eb95be2bbc25b8aa08d7f578c50b466f821a56845dc463388f21afa2b2ce5f17fd10c645989611f3e2042043cdb103fe36fa023c047025e19d404386730ac90c66297834b15c60c62043c12f0a5e021c2fb912d0ce6011c2cc86570cea56fc98f922d255a105401f833504b2096c10c93191e5a0a940518633255619bc1fc84308cdf19cc2978657053910c633e88110f5e19d409a87cf224612142188dcb1c2656da319c4150ce64c7c5ad803f02aa19f440887af15f610c47098b532b6d18b617c8114810f04bc33980870cea011c2b2c2d30a5e4e4497d448f8cae1084aa092fa810f19d402382d3025e021cada85ef0cde123c20583f9053e0b4c8368fb9037f2b6456a40878b3206fc5ad89770dd62d6c09a8086837f2d6c023812f0bde19d42cc867d0aca18cc32b8f3505a618b440d87850ce64c7c356803f0db20554096813502f2065c2888517037e3054183860f193d18b65ad80470cea0b4c14f85990c5a122c7dc45a5896e11cc2d2497d96ba2d242558b4c92ef30f43194565a3521592319c67d10221ebc319946a810f30f404348cba44e2e22228c1c71f4504be2288675025e232c4d3834b068617dc32b85b70a6a3fdc5a248cba6ee232c092845092db44a46ca48cb825e1b3c9bb897c90ab482c908851e825f19d422889a7025e0d2c1a19373243504be2cc937710aa19e440b87eb1026193446580470cea16644d3897708821144099812f022e16dc4d448cb987a232c4b68f5318be340c69e8fbf1a7d26a614f82d31f7640bc7598f230412046c4aa497796ae19d4023859912ed185e6678616934f2d6c02385990cea2686245897692db32446608cb9188a3efc65a48cb9a8e3304a528f5290774c44291481d8bfa47a22b2c6a3189e5162228c45113422fca228c9a108a216644b693770aca011c33a881d119620ea40ec6710cae207494449a1a6ee1144367897d85f237dc872496da6ee25b4023897d0b3219d4246897692fb17842288657255525de2db893f85a641da465c93f0342102c54088952b6e52446d2483b96d2193433e95b710762042457cc9d0e4511469bb845112da166442a88af12ee1a6c391932f08ce3242457c8550cf2205c3f588110c9a25f434d95e70e46232c457497d96d6043451d84bb08ce29aa4b6c96d26f525de6478467188525b62f28cad08ce31ca49fc69b12f911462288cc108a215949bb85990cfa20443f9880f218a24fc6ab8c9d197232d4a0b926f195d24fe22893771a1632e429685ff195a311c6224451a6ee166433e88110c9a11446ba95e7153111462b2885526ee166433e880f0f72205c3f584511aae12ec465ca93265e29b47df8a9088a3178461e8d0b0bca31cc656835f08a234fc1a5834319060b54922481d9bee207241dd3e91485207616982808dbb280c5958b4b16ea12eca1f45a58c9a169440886770c5257022d2c7af0b4915962cc86750aca)) (q (ReplayFast.packedGroup 6 0x29e60e581c9164929de03b80d494eb0a345984a7394e646445564a73839207345604a698bd62ab24e2d0531389299e2b691d892b319b432a92a5058d251e34c92f0917722ec4a381cb12b1298e012943694b70b9c99b4469891a11a48584a5589ca0d9c2058a3508d212348544a538c922f5a523c3472435291619f83471689290e34c8d2e947f337c55182f9132528ee5fb8ebd17a527b633889ec946b356c6868c78946749dc574497794e625da50fc6991b66303c0e68b9c933317c49cb83990bad22ee0e6940c8a67196417393d3024a04b409888bb287619cc29b853292ef26644bb8c9694331b3c7688dd309b60bf4503924e942b17ac5224a0d8a822a72505d03d180926fe15190fd137d281e96d867128b528160fb8cf493ff0e4c05849ed85f20b224f4c347067e184240ec81d279d269e30780048baf42942eb499d8842138c71a496f81fa53a24afc5c11821215e36882ed025a2a8ca2692290d89207607089b0900f1aa419247398e724fcc112802a8c27183c2f893f30bae4d3430947cf80524082370c4c517c11846308921a8dbb387c2b18e5081330cfc1a380988d87070c41846a180fa0d4a308c22505ad14ae2f58b3089ff086405844d3ab262074a42427b84f64d921adc35b095212bc541435b9a5a12d453c4359884209861ac93970bfa2d0a0e7c21f237503b652189a68197011c0658cb1008e032c0e795230b3203b45fd8a8b10b203bc4e741cf808e032c684804701961664076810d039e098433087230d3a0d6c42c80ef237a43dc69b435b97fe43dc5f342618b322f6c42c80ef135d073e2cc810d14ce2a3433087230d3a43dc53a410b8d9e4b6c33886110d8652c426f927a8197032c076810b2b4227a451d410b84c22f02076c04709fe2172065c0cb0cb209840c2804701da042c42e835b039e19c496d86cf14b60be4a588d83154655ac8608d40839f166460d8a51192a267433090c309a6204415587df0e4e073a1adc599180a2f1434d835a821703b406582610b3213fc57b810a89a7454c077899c86b719c452d8bb514324942085cbc12b4e1f3c3388a5b1696198452340ed84c216640c28047021621740868a4d26420d6c8ea88110ed203b439387df1336073e42381c5039e569c0be80ef0286017c40386ff0a561b821adc59910ad042e2cc91d5101e1ee440887df0cba1abc0658261030a13fc3508af713da25bcad388471466227c0e781c508ae1b7459f895f1b9e14ac0be82951c8239ac09582db017e042c269835b2a2925be2cc8b2723aa206c3c2896f02fa47c455b49ed973e569c59b46a18b322bdc4ff44ff808e2bdc76e40cb81964e342cc85a7019616640238a351485032e33a84ff01961a8453140cb89fe032c13085990cea27b45028a51149643dc34d85e3147d281650295a110b203dc56d4a058bc6321c7b28c8e93db2ecc602869b0bc627b227fc0cb04c2166427f86a3141a285a27fd1d510221ebc3b4810d0bc6301464386bf1495032e2cc84ff142e569c0658a0089ff09842cc804701963b744ff84ff2b4e216407b8b4889ff13fc55b49ff93fe2852065c33514fa4d9438080cb003205bc09e90cb09b20e7494b49ed98c22ed2418d36522a21c0235fc0f725fd098641886bf0bd2294c25984bb140a09845dc95a113d9098625684b30ce2166452d8260940b19c42cc8af7140a2ee4ad38a06940b296c64e48318d7e294c25d84ad096e4e3487b8a548d7f17a42cc8a53096612ec25686bf143e569c0bd8a051062098653b8261281520c60bd859914d2166454a8a8f23aa19cc40888312511281657b8a051416289633985372511287e25d85e90b32289450c91d510221f7c0bd8543143e1494538c67325111afe35f8ace94d71f9433e4a6994e2502a52dc6590842377c3254a598a6e4f8a529c5e9147716642d345a18bd2169a27fc5a1164e28ec27f45a78c9a169c31586292891291ead39381237e2d32522c1cd286527fead389fe9487130c5fd4a33a3aa20443ef8a3316c64eba50fcbbd0976287a51dc5eb0bd22c9a500ca01096e12e44ff485990b218a431a9152947307340338e1494674754086881127023bac50c46df81e61b7a4ecc6cf1d6d1d8e29f8762933329cc52148438a76210a4bbc4a9148914f629e92b8907312ac57c47bf8d364b223c1c6d715d91c3632c9292828f12bc0a347098d3a3a8a1d9c2710e190c8618092ee84f71c241d9418f897a3102065c0cb249106160c2818f0b3209ec1908783123a182c9714783923a09e436882ef24d252340b8883886430614177867106420bbc33885b5965248f20c7c1850b3209ec17786d1291a0c949348efb2216247417786d12b1649a4192818f01620a0c099930284f7061413d85b50dd749a4a46891d0ce20bbc36882eb27a605c410c88931ee24494ab5825b0d5619be6a0923c8b6b0614a46891d24d20bbc13d86d125b64f4c9808d94898717a45e0427b808e130c13d8edd0b6a56842e8d5a7155916d65dc8ac11dba2cc427fc1c9134d130e0c2804704f6523448e86710cea4f4c2e886590fd2040445984891b2d09ee0c284c321ee0bbc13d912a89870614176912b05d3182c7af41858b320ba40c286eb0626568458f43138bd23302174c185008e35a20c2c3130cde1bac2da804705d221740c2865d0d32130c294902326d5) (q (ReplayFast.packedGroup 6 0x31540c3897096b31e9429795130b5a26541688c130cda2eb432a8a3d01de05f43df8a9f0a6a070c0eb85c121d2312c62a8b510dbd1efe56a8b4716b2071c9ea47a5975a0b445b48bcf18ca1b4c609831918f62b545a3828d038e31c432982fb270a31143d28a3d238a17bc63987bf1ff92f3e1688c13063231ec56a8b47038e31c44ca866d030e2d643bf877d0ed2431415980ef147a04d45948c5f1d2e48f25b4c99505a2304c336831918f631548cc8c650b6a0b648a394c70d6d170e18394c728390c6618c8bac88bf2d7c9c443198cd21b34133931505f212f41718c1306324b6c87b8c55132a317c22f8c4b2a9620bc2d682cf28760b5a22fc41b08be12aca7c8bcf0f590c664ca8c65063203bc46a8a3c86331b34334826715aa24a46258319030e0acc3b4877f0b862da218cc2f904ce070c0e38b4719be0c649af4929896203cc2388dff11071da43d78bf68b871b348d7458f868a31b20e7c26718f631b45d6865d0b3219e440881cf18e2149c2c78c431889073e133859918f6197433c881118da2eb44948b470b8614dc0e78c4500fe30740e1888301d64d948658fa11c9a4f3a0e7cc6d04ce31ec4948b470be6166432e8679101e431462181cf26c9310e2f490d48b87099c63d865d18da2eb4795917c8b1f31b41338c7b175a24a45a387f30ab2149c6218f2b20ae31cc2c785c303864a02621cc6d0a4e099c63d8bad12522d1c2cc87df183a070c2a34c1d80fe0cd235fc7af0ed212e435f4bf7855e18eca7c4b6385b24d92494c59912512c069ec90d6955719cc2978341068a0d24abf94410e0529e62cc810c8f8f4cd4023458f8b323cba273d06b211507d65808c2e83833f141c08fc282d310840e081a10b9e1ec4369848303ea4a448868239068e37c40b485c10c8e139a0fac893121d07060e08b5f1e5a393416b41c18876307421186470f8e17041a88a7903820ed41de8b4b03222cfc11c84071bde07d45b141c19556307421186490b1e52ec0e04a79836e520c0ed41c1a69207042b981bb27e604920e0cc2d038204942f895fe8b1f29e432486470da606440cb890f1056076c0fb858e94f3108c323865924da448c1f5890f29751f1e60e8aab008a0d1c2c884230842192420a8a791482094c42e82d51bee4d142b987fb17ee310c6028bc117d61f1c5fd4c4390ba194c6218cb11a6e2a9c6b14c43988631140298ae49887350c6218b0700a6317a621c4ad0f8e1c7458d47c787161f1c8664bf792f2273c4aa8d4310ba1c744cd84ad137529e60bc859117ee29e2620c8bb139d2fde5fb8acb00a62622613cfa706fa3eb25fbc5911dba2fdc4e7805316212fde3278a730a961f9c3f0878506162fdc7a98b55051a2b925fbcb7d051a2c1a53ccedd18da29e42a587e70f0a304c5accb6915a92aae60e85590846109421086490c8e1964aa594bb0342442c21d868f1b7a1aa409681a50ece02846138fa117ee17f462083a10bba0894a45924d005a18145ac8aab16fe2c2453c954918de31745bb8c5096ff3f5c7e38fcb16fe3eba620c64708461924ac08a4497ef191c34786a90842192482d85d926722fdc8794c278c3e0494616804904b5307621d84230c8e19242d6957f084a196434786a90092289a191c32325b643e40584c1b8bca32ba60ac1d7248930460eb81d500552e8633682d2970f4cac02b49df970e277a59dcb3b041e080c7ff4b3ba082081c7ef4ab385063504a9b429180c60f448d840c3818608c4945817d052128365848187141a2acc5d081c7167528ae30d817f16110c86515832102fe309a607cf2902fe4d4c6154a9f8b5a565a53cca79153d2fde52281bb2a592ece5d98c8d1a2d2fce2cc865d0e452f9e2f8947128d91efe25687be97bb1b5c9c248fd8ca623f25e2d2c727d5134e408880f0f8a431426941f381723cea0d7d43b03e606ba2d4c37f0b512ef638b8789089a0f5c7cb81d097773d1c88b4bb3991a34e25d8cbb11766256a5d7cbaf0e9e08241018ef0977305a40b591e0976b049c7ab81211cd127e64fc8d0097670a344b44bb1851a26225d7c74f08923c047794b9f88ca2bfa5cec93713592e267ad8f9496f72dec7e08209206d2dee107820d1f492dd657f8b6ba6a230825b4d1f1168d182e3058c6296c700a429d81c1248e30b25afc0af24a92d7656d815496b310743478ba90da62d2c0aa4b5380324f725a6d39b07412d2ea5d90929693509409e4b4384ee1fea59fcdd710192cf6740811b1dcd2cde33693f4964f4b2c82f4b2587c618824e8c5ef156d04be1a2812e840b40c47f9907b20ca0814839496b93a225aa529c64714a52c8e7f383d71fdd2c862cc8824960716b43484b0196220a345c54afd843656b2421c21b10852be61f384ea95df19c436c4aed84b23cb412d49b993724e82575ccc3172a1fea574d43b19860b5a570c5350056075c9174adf8696170247ac8f527652b6e0b2876691eb451447a4ad98caa1b348684acf8cda1b4c3484337a5be4ef41b88337094d2afe08482ca941319b45044abd8c32394a55bc531275520de33294db106e3efa558d40117612a862108659008a55da117c22f20252a760da81ae952b2cf461a4a6582fa2992546c653157d2a260fd8f470fe12a0e68d90f492af255c5868b2113ee51945804a818c9e3df253ec04b071221f2504c6d31411) (ReplayFast.packedGroup 6 0xf5c09e80ad19fe4f4c112939b0056566c36b838914b60d6c6bc8c0b03de2a5c4ed8d451ab605fc260872886b710542cc834706b63d3c85f867d10221ebc3e284330936336a20cc6d706b6352458e8c0b03de33cc10988fc87af14dc33986a70c9603a49e98225273600ac36b82eb063210ac29980fd063a4a321d0cd4919c232041d08af507ae28ea1d0cd4919c2320458e821307420f5e38e8d6687432f0c5e98bed17922ff2109c2132aa254fc599400ba7a6566c2e683190a6e19cc11282eb05ce027c05183a10d4e192c9cd8cff2182002c308819502aa25bc88743a1a7a6341c1738a5b0d5a19641eb870b07410f5e098958b032a003443643a18cae076c32c80a3013e04f428e802707422b4c52b831b0b320f5c6da8daf1b5a361c358895087af0c6c32b86590c360f5c34c91d5086236321ebcac513be1594676431b8cae076c32c894306350c66acd85370ce64f4c17582e714b604d4944813b06320e646838317094a56fc32581db0196250c080831b9b0e36345628212863319cc09d8139063225d409a88930c8614dc94482e714b6040408a84190d521b5c18d831d267212241fc85811e9e3b4c7648e831d723aa476083d717d1106635692b30bde0d3218cc1390ce614dc944813527a6088c17582e714b6129cadf864b0d561a9c0ed93391fc6183c08082fb064a00343cb83c50196250c6c38d8f1b26000410983ad12310bee08086ab019e3ac488883c50196250c6c38d89000208247854267a4764022109cb132aa22e320e7c341008d07163359590831b063463c8599039e31ec13381c5147a063463c8213008e09fe976956d06921b54112821b0249084e0e78c7b04ce195c338956d04264aac36785ef0bee2a8c9b14213838a28f40c68c79026a317c63295a318a9073e0e28a3d031a31e40e782131826063463c91d51026071451e864d0cae09fc62282fb21d617847a98ffc85f709fc622818d18f2071451e8c6509660bec2fd9489168d0bee632827f188a063463c8c7306320bec62f4319a3aa20443e2838b1c750bee0e28135147909fe1098c13031a31e432b81c5147a17d48758c65068a312c8c484191ff9084e0c68c7923aa203c86288110fe61f140e28a3d06320bec10982d9026a0b5c62f8131025a09fc023858f06921b541a282251896308c255810c8dab0d0490d458f8432086c1a48239268d09fe0e28a3d026204d462f818d18f209fc6088c55154a0d0c625427f85b2071451e82d7036e04d462f8657031a31e42c78c73044e308c41e9599015e09fc6388ea52b7d163e62a841b2b0613562fe86b11b820e2424e4213838a28f40c68c79257e04d41094319831a31e48ea881b0f0a0bec5d68ad50cae063418086af0db20c6440a8b468633063418086af0db231e40e28a3d0c9a071c14688cf05b2221c09a82d7188a317c10890d885f7063463c81c5039e28f20e2cbad027e063463c81c50196070c17d899501de2d5caa942d18d4a534439141c5831a31e40e282d085f706342cc8c78838b07142c742d18b32063463c8c4b09722d6c72f42378a62195c13d821f229a026c16b92c1254e430452c41c5831a31e42a082670b3231ec8ea880f218a0b4435a91550bfa12f40e28f2b2306084e62f84cd18a907160c68c790a82099c63d859923aa203c86282fb10221afc625823718ca0b448aa84bd0d6a0f6c32c95a7168e17e440d87850fe619743918847095e071462f8421272e4de48758c5518e60e2460984d50a52171c18383050302084a168c18d0a82099c63c8c7b0b32569c5a3865d16c6502c639423785f606342a0826718f231ec2cc91d5101e4314ad38b470cba1c7c7958b63031a31e435a91550bfa12f4260918318bd063611b8c65132a063460981870eb106360c682d118da195436a831918d628f218ccbad0daa063432a90d1132a03bc11b8c65096a0b44636864f05f62d1c73894aa831b08dc6328c4505a231b418c8c7b031a0bec54088330f491d6618c8c7b046e31940c6877d060d08de11b8a5b182508de11b8a3d031a0b446368995175a03bc0be8ad5060e072c9ea42378caa0b4463686d318d60c641688c6d188a17a40c6864f18f6315409a88d118bd063616c82d118da26545d68ad50396063462580f3046e4d94a958c72846f296c1688c6d175a2b540e58995031a312c07982b30eda1d646098b4727ae08da0c6ca5b182626545d682d118da2b540e5866d0c9e0bec3df936518e63cac294818d147a03bc78282b318ca1db4aa587e3206906363368319031a37dc16787bf05ae06ec9b28c7318aa0b44636864f18f604d462f841b099a4384622882b0d1629123dfc66d14b6304c4ca8bad1bee0b3c1688c6d15aa072c3278b47051a1efc51e813505ae317c108883d21b227a462247bf81de05f43df42d185a2265236fc66b16050dae2fb85310bf6087c1b5809715ed0b465d6831918f61b7c6328a5b18260b4416c91470efb1df486287a58d6e3152168c2d103191b7e32a86d30f4a312c4b88c5515aa1b7c0e39199168d25c625b92a918891e9650482d18f4a14bc2d6866d0caa2d641688971024a17bc6f08a291556500ca5949718f4a16b44ca866d175a0bec369954b238a4e1462a8c4b0bc257b462242d18f4a14bca8985ad132a0b446098bad063231ec54f85352332075c2e08c651896)))) (q (q (ReplayFast.packedGroup 6 0xf4438341f381863fcc0698fdd019a3864309803714460d846d040378c26030c7f980d11ea2033470c80d31fba0fcc05986ef0de21bcc37e818d06f20e141448e99006e0db402f8b23175607cc036c3d91fc900de1c28fed005e141c96c8fe706fe010c7f8840b075600dc0368f8f045208b42a9884b1fb50e161c2837d1fe20d847f3437982ba0de4321cfef1fda0df431fd2d91fcd0a2637a87370de21bf43778db71b7605043a28e4b1102563c0c58189145a3e3c11484b305123f6c4a691b903ce3fa21bcc15d02b63fbc1bc8fe48c2703447a8809f0e9a048c30943d985aa3f6a061c0d31fba09940668e19005e017c0688f5101660db47f383d901863fb41be911b0dde18fc3ec40c386da3f9c1ec80d31fba09940668e19005e017c0688f510166027c3218e7f0e0e1bcc37e80c303c246347a1874d0c27469c74c41e1808a00bc6d085530c260784114806d1c960eac74c844105f5030e02f87d90ebe1c1c37e802f1fba2c147c780c32319190e0688f510c7f056431bcdf71e05184e1a8877b0756220474c4609933e060c49a444f8caa113a2ebd1611a2610aa2e6c6711eee4782227c6cd110d08f614681c70d46204440d87550ed2113c11e45b183e23c9c025458f8b324afa27ec4fd026a33520d2cbb9034916360ed829f1f61113eac382b305561e1446791f10246056c43184b1089d117e335868e85e30bc422f8f8c8acb27ac55c80ef129d14ce6078de286430c844c24519a2be36545274205840a4f3c07085190f660d149fd4519840a4f3c07083490682107610d802a840b17ec1a085190bee195c878807f0bee0f1428c83490a660f941f48657255613c428e8565004a16342a9854f16be520c9549199243a145c16993e315d2107482b82048b1b14749a4456580fe17dc1e283490a66304488e821b0f6514ce09a91c88a331474a5d8519068214ca28cc04b01a21462299c5330a3a52ec09983a88a67147460893488a3b14742a9919b068a20742fb8657063d147629a834115c2006490d45198822012a11bc5fb046d10ce0c187850e5e0c2c998907e8863346c97444198436089401043d78d5201cc8b78f5c872f194462442b185624db43b7854906cf1ed431b435b8ca61a6c99d86390ed50c763b487c51dc90c6e1da90e70366102c963834d22e252a49e04319817a1cc217dc55306990bae800820320850b865d78f9485bf12ac8d5884084db13149258dda84470f84935421380364c320fec06125ed066e2c68c58832b1244272417380060492043c17307de1482005c5d7094d000e005800314b63a7c9e9822505d647ea005c00b0b32000c17582e714b616c40ed81850be2021c6d88fbb256643ac36885b50b32191c322899909ca078c7eb408780160bac0ed81850be2296c00185b10b324f4c1128ae904460b9c04392b321d61b446fb82c7059e4d14492831d0c8a196c33c88110f8a06540708f8d1bce22ec4a9419593322c242f881db0b62065409e80ad0f220e247c69446832b26642d88195068e42ec2448cba832b04b42f885b100561ce41cb8b25280a0f144f483ed002e4864a098994810f002c0c2859927a608940018ae905ce18fc6e38dbf059e09b40ca87730e86021c9f741958b320b9c6e386410c8617c49e9822306020b7c170816302b61abc1308dd51b5243242eb819503e1002e00182eb14b6002c32b85930b62076c6d8806f8426555a005d3d3044a000c57482eb05ce296c00585b51bee1914338819b0d5a43ac492831d00de04d4272836703fa3a7c133d13703b107f62c985b103b656348068fd703fa555a037c2fb0b2616c40ed826728da13941b38f8b00de3f5a17dce9f03b201041a5848907f2250c3044267950a33842c985b103b640e46b38a1f10121ff43f087d312ae084c38e8c0283370b9c00193d3044a2ba400585b50ce2191c6fb822305d6296c35485ef0b9a17c4133831903360bec253884d2b5213b20cdc1db0b62164c1338851094e1364058819b064a003418d89db0426512a18dc1db13ee2c4c5578ac314722b9a18cc2e714b604d41ad82fb83b616c42c98d6709ca0d9c5398fd680df28ac4b5400b85ce4f6a001d3d304460bac1738a5b001601bc00186ab0cb21a9c32b933904ce076c306860f030a0c64192958b05f50c6600680d30789000e17586730a6e01bc005831927a60894173864b01d20c6c0ed81850be24acc8758115063a000c09e809f1a9a1462001c00301d204b41eb860f0056170403a91c702a90f5e07194e886370bac33982e71b8228a42b9923c80df14dc339831b0d4e192c071806e874303f42e0406f8ce60c6c00586a92672296cacd831905d60b9c03790c9059e15cc514841880df14dc33986a70c9603a400586a926724f4c112812d0c1e06540aa806f245a00aa18dc00b05d6296c18d85911452455a18dc2e705d6099c00583190a6e19cc9e9822514b60c6c864813d0a3a430416780190c964a1c3558943267215cc6cd431b85ce0bac18c959b27a6088c18d835b9df6066415080d326250c6e17382eb04ce002c29b831b0be2000c309958b00ea05cc1e2431bab36296c18c8a5480170c64acd867327a6088c17582e714b61734683800b05420d6c3568267064a196432b80b1099607c40ed89a71bc206142c8831b1df60e821adc3190a6e19cc353864b01d2) (q (ReplayFast.packedGroup 6 0x3a64018813f222a3f9c019837b0182015c3788711058e03e20c9c1931c32093c7f783e70dc9064e0038e9903263d440a0824f00ba39e47f741938712064c7f784a3221a0e240c98fef09463fb488a8fe706fa0f9c05a8feb00ba04fc94e910b1e0600cc6dc84f106aa3fbc2518511062e009c9f692b322250d561e58bbd2425093e1c481939fda3fa40038e99006200cc0a981931fd509160038e99006200cc1ee83df1fd23f9c1be84452b96015a02ec0071d320b1c7f580071d3200d4019805d1fda0d54197835d049e35f441483ab0de21c4407c842d25ce08a40328037048a50447fd435d86ee44547f3435580ba00cc0038e99006a3fac7f68fe9075a0e04127405d9fd602ec0038e99006a00cc1aa8fe9075a4ff412786ff27760e0c389832d1fe203e4216805d1bda0dc48918485048a16b492d8b5f103e0d321aad11527760632163c0d90c6d09167c780331fba2c142494153876a054a0f0c13f0282331c70c415387ba00dc207408d9102386202ec32d09e23fac0038e99006600c40609123078e01747f8838317e101767f5832d222a3fa4017912307d63fbc031957d1fe60f1c05791630ab203040038e99006213c401980371b7237b41d991071fca1ea43d386f30dfa0154582808d00ba3862046c0071d32100c4408229263a3d4202ec3550f060a92017c3ab075a0d3c01f8e18800f0b1c7f681e10066001c7f3802f1fd6331c70c805d1fd2054c052405d800e3f9c1638fed06fa00bc7f581e1198e38640038fe7008600cc6be86f50f8201742168f0e80bb0b1c7f681e1011a13c401994dd09023c0c22280df062e3fba017c0071fce0b1c7f6837702a63152003c00706da3faa003c0071c3200bc070832d058e3fb404684f1006601741d583ad1fd20f9487992bd2c0a00dc1e683cf1fde3fcc26e860f06e9017601982c71fda0e046be86f90f5602d40f0808d09e20ffc1e683c91fde0c5c7f44007858e3fb40f08033006e45ac2638cc707760eac7f58fe9079203041c0835d0f521e9c37987992a86015c02e8f8f000e46dc122838f12160d84634435d83c2331c7f58037098e0b1c7f6808d09e203041c081f2858f110408081e183c2054470c41f387560eec0f983fe83c3023409f84f100ca05347a8835d1fd6078416393bb07021aa41968fed0882298476641e1816a00cc6be81e10dea3fbc39b918a86bb05347a880b5011a04fc2788033006e36e41ae8fed0882141c44b8fef077a05741b6834d03163f9c2a085510aaa1cd42078ff10b322b1c3f683e3279216a21aec0b5027e13c4019803706da3f9c1be8d7d0de21bd437e8737031639ec0ad8fef1fca0f844c38c3b1fb628b47ee42c78a424b649dd424f9afa02d498541ed84ba02c20f0c0c5006600bc6be86f10dfa01ac9fe83ab03c1004e01b801304c63fcc6b88fe4811b07b4046846d1fd907b6243808d806602347f584411fda0e044c881ed1fce0cb40468feb08823fb427992d71fdd07b62208fed011a3fac0cfc3770319064e1e684f32c09054e22284491fde485c781408d811a102a052c37d0149030e1be8449014b572c6be408d885a00dc0468f5108823fb41da8fe9014a2b5c7f340a5806600dc1be832b06c643fc7f7408d876a440421f84a7099500ce1bc8f510cb60de47a8803700663fac28a808d1a9a067a046c3791ea200cc7f58515011a386401780b5006e04fc5a5841108160f1c1ef83dd07c60eac7f38fe91fe601ac19586ff0df646b43c381ed071e3fc42dd81250a3a4f7a04ac36d1fcd02360198feb077e0234019840b1fd502361bc8f51011a054c74c80331fd614540938fec811b00cc6638fea80670d7405283791ea20b1c309803706ba0de47a88405058e06740c9808d012a1b5c1808db9014a030c7f38229071a4b341278fdd160a489401942c781863f9c1bc8f5102ce3c0c0b58fef089a0fcc9dd8c54832710141ae80a506f23d440c982c70c27464ca628e990032046c08b8f02858f36e401b83791ea202941ae84050326030436b830101863f9c1e592cd071a3e3c124824f058d10161bc8f51006e0d740b2819e86bb02941bc814f1ea10b1e7ee8b05150e3f6a061cdb914a6458c2ba86a71fe102966fb80a506f23d4497e82c6814b0fcc6dc80a507064eec7f8832d06e2294c2ba40a5818604fc70c802f1fba02947c78b05251647dc3ff40a5818604fc70c802f1fba02ec02284051fd20cbc30980a50de21bf4516835d00d1184e022855303b60d4477c9482880b030c09f8e19005e0eb41e4861286bb3f6c11492048187030c7f693cb024e3a6414bc0df29dd030e061815780a60632061c3791ea200dc94c8fef079a1a9c7f88fdd1c3202ec02f83f3052e4eec1b08ff304ca055c27880c3189a262c37382291f1e0eac2a9835c82af067c0d081570602459214bc02f01761ffc4f386f70df21d943d58401052e1012353c38303190a5e278806703420c0414b465b9fda4f2c093920b1d31184e05d960300d50f669068f0286f305e40948fed02463a643a6828981be46120f9c3c91fd10786a8b8fe8806f00dc0c640c382c218da019cb0500663e3a052cda11aed00deb0d93bb016636e406980cd01a23f7470c8f5100be00bc0618ff30c2600dc052805714463e3c1bc83851b4233740f98fe703c2154c3e186fd0b723f6c18d825f1fd2) (ReplayFast.packedGroup 6 0x288405d817d12f102ee05d8bf50ce202fc9b88dd309b6166422b933310d102fe46480bb17ea2f34048914110361e1418382d90d8e136c5f5869d165a54ea05dca21096a060c5f080910dc6468440d84bd0f0a0c1c16c930e812322fc35786cf0da22fd45d195bb0b3219f440c881b0fae1e140488a21096a060c6fc94a30a0a0c2c0b18263079a031c91840918d9e02445fa40b5826a180c5f5409181222f8204ac599181502463688ba30122061c4bc40918d92301a01dc03b01c2054407f408f80f2095a046c1c3144d021655d81c9165501be0ed806f17162fec169808c80df023c0378a73010a2cc404895471021024633c866116e10216037808f012229cc0ed829f012a2e8c53a8084812b01bc04795a681231744560408f8b3201ba046c29f03ea1144588406f853e1f240ed806f010b0b4c7d1406dab0a355202ecef5023a3d1202cc6d113c1015e74682091d4100de7c6873d006b00d410782091fb100d6828820d1f6500ce0c7914f217900be80290af0ac6425a00ad0070abe4262009c015065a448cabe916300263d4405d8df7002a0fac7f7836d1fd603047f983c700b23fa403180331e0605840178fdd04ca465a017cff3002a0fac7f780c10ab2004c7a880591fd2018c01783b31fc900be0579316802b004c7a882c7000f3c0c7f380591fd2001c74c8033006200dc00a80352585005601b80071d3200c40178f0301b201647f48fe706560f440098f5100c600cc9dd837d1fda1af47f980571fde05840e880150e321c840d487990f260e3c1b485bb28fe18043c680bf016a3f7470c82412ae9015e00991011ea100de0178f031fce004c7a8844d08923fbc7f6803722024eea01bc0071d3200c402c8fe91fce0f4401980371fd6030491b8056806f3f9c0098f5100b23fa4019910d006e12441df8d911c321e6c3798d7c806f004c7a8850b006e2e9a01ac78f0f26447c37c918f022100be781802f1fd60eac7f380351c3201647f4803300ba030c7f6405d80264c8c7a84035805e3fac0098f51029e331a017c3ab00b23fa40098f51075a386401f873a802700cc01b801302ba00d47f5805d018a13dc70c806d07564d2c09f818b0e6a023c00980351fd613dc062805d1c3200dc03683ab269604fc01f808500b23fa40038e99065a00bc1a8842d011a3c0c018900e811b039490d8c1115f901b600980351fd613dc06280591fd20f4c0ae80630dce023404792751fe609940368fdc811f00d49dd86f3006a3fac06280071d3200cc63b408d806a004c7f584f7018a01647f487a9220d01b612e803500ba386401f80371b7209c41358fe51fb6507c12083c3062a0a8a01ac01302ba001c74c8033006a01b4781808d1d221c6c88f87350dea025412e808f03120c040488f42812b004c0368f03011a001c74c80d900b23fa41e9815d00c600cc05e878c811b113404a406d811a00d402c8fe900260f4c0ae8063006636e405e816d01b63fc40878fed06da03747f38491065643240368319052213c425f91ad06d215642db8687110e102a087c0bd00b23fa400983d302ba018c019803709ea09140f6831881bb0db47f380dd00b23fa405e803500260f4c0ae806300660c6438384f10f3236441d5840a81bb05b4036c03704ba02c41f18ff304e209ac03640db86fe0252048c28b26323f72046c035011a05b402c8fe900260f4c0ae80071d3200cc01b8031017a015c37786f50f121e1c0f3873704ba062c05883e307be3fcc7f3832b2586536425f86010721023600980071d3200cc7818031017a015c3778bbd012900d600381e11d31004e02c8fe91fde004c1e8863e802700d47f980131fda0e1401a8ff301223f940ad80131fda3fbc02c8fe900c6001c74c8037006202f4087826902e2365201ac0911fca056c0098fed00b23fa403180071d3209c40468e19006a02dc08780130c8502360098fef006e36e406d808d01b9043e8b6911a81b702447f2827100263fb47f780371b72036c06ecfeb07c22ea41df811321de103206dc15b00b23fa40318033006e031427d95710e621eac09f81f32695024604880131fda036c1be809481b702f40038e9900623fbc0bb803701220f848af8fdb00263fb488d86f10dfa036c70c814100d228b41148fdd04ee4ca206dc6ef0e9605dc01b83e122be3f6c02c8ba91ae2088c114947f04ba085a048c0131fda001c74c80331fd613ec0189604811b3fb41bb863e80273fbc96c801327763fbc01b809080273fbc0038e99006600dc01880bd00ae1bc437e801307c2141c20683ab077e0232009c033000e3a6401880bd00ae1bbc38b80131e0603640ac810e80273fbc02e8e19007e3fac62a92d91fce01647f483d1065600cc0038e99006202f402b86ef0f120d9433386f90f561bcc22b8063006e36e46db8dbb02ea004c0ad8fe501ca35c41618ff3245a158401581a90db6036c06e863d083d004e02c8fe907a2018c01b87d904ba004c0588fdd07de3fcc0fe8fdb02a6100202ec0071d32050402e419389220ea20a9c3ab283d02ee0038e9901ae03641ec40598326001c74c8033049e386488a8fe702a63fac02e80bb02823d449dd8b870dde0b1c7818bbd00b23fba163c0e52419093e01f8037077650d41978193069e26348d7824f1fd60f74289840c849f00dc1dd803f01060cbc1a7842d000e))) (q (ReplayFast.packedGroup 6 0x3092150d0770b72123c2db4263804228220fed0f7160e06340fe8b1d179a098c57984ab08e64504408917915fd098e0a581fd163a2f34326818d21ee2c1c3678aff08ce450440991590bc23d4c57285f90bea01ba0fec0210cd218b2010c2a103fa0c2458e86d304c600849c28b1084c71b4c32a92b283fb2b041318af30542255457284b7289e07f457f4309829647f2150c30904c62bcc32a86d314fe25545608e9327c20a848688ae4854303cc25b839684c70c24336826305420c2453f8b1b0d3619b4aa5859115822c449f08529062e2b941958421160e12b46bd432b94fe2c6c588852927c219b4aa5859109061b4c32c883f24e203ac07d94870fea20d435690b91bb22c64acc8b1e862f1b4c415430982960b4a150c14b155a2b04169866d2a9616441508b1114e629a41848ae5114603ac9e08b070d3a12b438243098da6196463542a18cda098eaa585512389052e1308ac102962bcc110c199026a0b9c9e9800314063becaba822125c64ca456682a084c3255452d8142829707b42cf8aff04c6052c36b8261163616644228ae5270a502c58842618dae296c58e826124562c42130c2630b320c24a508261163e3b6c57243098b321742130c5990dae487ca5090d30c822c7c130810d09562c1a131c6a304c62c449f08a690afe1f7458e8af305a3570c4aa42638bc20c220f6ca5b1639052e34c869d163e3c5c5834145828627d40be814b028a2bcc13181ed13ea2c1c58f8aff099a1ca2131c48321ee497458384bd0e5105164fa817d15fe12e4a3b87b70e5e05120a5c9f502fa0c040a18b0b0342052c579810108e239f47898ba10d1624a458f82339dc62bfa0a5c9f5161605f40a582b30ede1cb478d414b82960c2c3bf87271e35052e0e1828702962ab4329870116361a6c78293e1068a4d5a0a5c4b5046208cc0a5414393ea2c7456080ef0b320b44565817d02862c2c25a847d0cfa2164aa98e6b1036178411981c308662ab20a1cb1d028620448ea8679179a2c7a0a1cacb13ea2b0458e87270ed20acc15781c30c5e032c33c8e890756206c3c2830b04c61cfc0a142df868a01ba168cb1d13ea2b0416f8b1f0546204439382d101de12d4aa742df963a27d42cc948d097a222c168cb0b13ea2c7457f846b0b3e1b5c2cc86771582204407787690f5e0acca3b81c315e60614415938514e62c42048c0910b050b1e32682d085870acc0e18432854716648ea4277922a04f2137c52d23b509ae93b936484d31ebc39942658bca515a12ec6cd0cd228fa12bccfd2479093e048836a848b452458f42418a2a2d2a10bcbb112a907f65a78635276907ce757868d1d9507b6a7893c083cf1b7473241e1829e25ca0e8c67124cd06a61a28046831f000c16989ec8317544c17c934501ce17320bdd1c5024905de2d6845e82c7346c94241618a5e24040a9930482bb03dc1cb415b82b60f4c1ed909082b742341ea90a082a701142ab41339c2a07fc70f4111a06208247de410f8bda2022076c2212a4d03769e48f5881b72b1458a8b8f038e2ffa063c4b91cbd031612d903f00fa1072061c60f244103063298750817f1994262841708b21a6432892f10e82290c4138cd30dda056c06287bd079e09c44a484528173129486040b7816e02e47b440bb9dfe082478c40b58b3219e2048c531013607540eb95db073e00aa033c2e705ae086c1a083492485002e005813500cd002e5f0800b17a2117442088110f5e2884a3b897880cf2f840058bd108ba0b7c5f5400b81222f040058bf5096602d406581c30b32019c0768bfa80cf06340058bf501222f042cc8479016a019c33e88190fae18cc5108ac10826060c5d185f70cb2449c3708c0c80cf166404880b5019628845e0800b17ea12cc77b8b312746019cade8bad08160fec6c295b6816b002c05a8bf4812b30142cc940a8017232404a8beb0176123c05f8c0d270e203c86288110fe61a642cc80910176011c04a8beb1782300406086190016075477b81351d8e2882005c09517d602fc05d85ef084214c4005839f0122011c0229242818303046e0937928863012060c0450712306c602839f24fe06dc92140bf812a43dc5f540bb97f602545f580bb21ee303205dc599012a2fac0488bc1267a14942938a71180102560488095181a2f042569387014e2f8204ac091178212b434e86590d9e2f3461f953a812319d41a280bf0be202540489499105601ba04acc0d017602fc33a809501822fac5f084cd257e0b644f440c182660d641a38ec2817f030405f8c0c818302ec33880c117d6267450c834517f630142cc8bf52b7629aa060c345180a166434d8eb501822fd4add84a92b6d03061a28bfb180a16645e6940a81770d1432c80c11d6a02ea060c8c9068a2fec2cc80c717ea167c33b880f218a030c5f58be1083617c419f8347018214dc943867303ee182c6318c0d0bfa560a060cbad0b32167c33b880f0f72205c3ca88110fbe2f845fd867518020dc42d7852706be0e1c62385470ace427422a83f304de1e2c0608c932a1d031e1a28bfb01862fac2cc95bb0cfa20643eb8be114424ec40c180031745030e06185410a5609ec75a40c38cb202ee0618c0d01762e8c6298d30818723246ab937108424e1c40887df0cb20d145fd92631cba05ec6028a59180102fe2cc865d180a0d14a058bfa8177) (q (ReplayFast.packedGroup 6 0x18c22c91c5048e38441218e330412041a22cca7f0caa1b4c868813519ae3314487843488ab1b4c0a78a311076263a229c6b1125910ce45f91c50eb64714369865508a610cc9c2813511ce12b44864433923e1b4c32a806300be01842198b8318d61d4c09a913b08aa238c46d88dd1c92172c474445580be01845c187570fc212b446689bd1111114e22a88ab18d6114a22ad38508a7227c09a84ad114d11460e38884889304d448344358caa4714868875b11de12dc473443380be01849d6939d170510c652d892a83cf248c02f806103ce10cc70b8e1b1122156c71041e7924610c402f80611c5e22440f3443380be15742af8e530ba63ce2218c06300be4b4c70e441f896a12cc435441d8ae62e5220bc1c71119104e2118a408823150433a806e881b19d42cc95a704c51016750811b1e19100e427818c83833d5459e419b838207fc0cd4401a41e096a10ec0290be614fc10e43ff8be6077c0dc821d843a0f921fdc2f90d890f962ec8bd50bb905fe5fa8979126605fc50943dd94e62e2a1c6cf3d02420e321edc65f0cf2204440b87690fd6393c15643d9abbe04921ebd43d1b9a0814aca41c9988222cc4b081c901e10f560c6840b0ef10f4e801820320890f3e3bc818c879b2c24620817f0c35081e449927123da110a099c133041a081c70443cb814248521c6c1291dd90d4e1a68353007e09f2166c1cb0b2e0b32158c4b7039617a41584085871a02145ed438d83960e321e4c45b03190f1e48a93fa875b0ef420543a9868e4a1a1cfc9b503190e465d0954a871f193c546438d838e2db21c3c2b304c50e1633882f92ada4c540b8896d0d890de666c84af14b90dde5db818c86e70dcc7ca810686e72ed4083436b8ae24b5c9d0436784123ed213cc27916850d967c6810686c71f4c9c14361829a04021aec33d05c22e721adc35b1262256c0c1896486b7132459c89fa86b318244bf43558ee2573a199c4611485097e29891d7156e501421841ad84be06b49ff41e183c2053c3d8431d8c5e02d217ed023020d0b4625c80f704c3072c159829306ce1dba126c23312f108de66f82368467072c08341738bd212cc38e41438fbe072c77740f18aca03c407989e282572c14083410b8086093407f95310a9a268a084c0a105fa042c872408d811a050a083c107011a0982083c109011b023409586cd0caa0084083948f03da03ac56082f9026a55b43fd82d1042217f4356835b0b962c6a095c021020e523c0f680eb15822c742cc813505a22162046c107163e02340958b1d28a20084a478a7882572c7c0108b0b14b605cc565408d963e1a640108107291e07b45608653011a513c09285310ffa20441518b1d2a260cc4950408d820e17ec58d93570bee2c7c34c8021291e07b40758ac10ca62fcc405882110122c743fb90c522725664159808d1631041e0f680eb15820084585807b020e221c8ac865515e613f49b08b1c820f0084083812b163a113c58f8acb161605ce4aa8b9f00422c2c4aa818703da03ac5608021161604d458384a909824ecc18e87d282572b0456581ed01d6008458586750db22554169847d030e1e0416c85990ce22afc0954107804201ec08386d1163a2c7c0b98af319c64e1c40887af06a905ce010807b020e2c740f68b0b01f603f44aa847d026a4f4c0b98b07043626a49a341ed86b208cc1ae836106c6514457f8ae51582194c0f6804503be06dcab682d7026a2c7c16c88d1160d07b61ac8333030a07b2199c35904660d741b0836328a22bfc010948f0cb22b043298b0b15960ccc90f8b1b0d362f6458e88d5026a25540f194ce866719641eb836506d200fc90d85c1066648b4a898aee86d31aa4576815486cb086c07682a5207d0d8e40a83430696486c10d81d501da40fc9e983d705490d8657f802116160d741ac944f291e2b04329932d0d3a4d021acc35d04662b043298021161604d4583869d06b22c742278aff031a2c7c20d846127ee0d84534834516210d869e7817906e50d660108b0b06ba04d458384a915820d642cc83611622285455693cf02f21b2457f4361868a08ca1aec14314b60426565895513ea04245604359804233a2168d45126ae513c2c18b1a84672b041198b1d00422bcc27e82d086ab04d43998b068467296c0108355163e2bcc5608b0b15960d644fa818301ee08ca1accac115960d5458f8af300422c2c4aa80f308e2061c47a932c86ab2bcc5608021161619a43668a5b159624a44aa4143828625520f0c16503c10d3e25b843683a719140e9432b8cb243aa0a2c6d702890c5e00193c6861314ec91c42a18a5e2a7a140c4ab1a69098e0058c0a800b183400240df81be21520fec67124a5074e3208280829701148084145813e4c02010c955158200844fa814b159604260778144804300840fe8b1f04c62bcc1848b1d166e2bfc22b8665082e0a843d690c50f7204d458384cd2232114c16c810903a63594a8942a186122c74010826315e6255459b8aff082e115c1508434861325541318af30542166423b8aff082e235a150c0f31581098e0c68263163a07f458f802112aa11fc9c3880f0f720a84583895508fe2bfc2668b6f0b1e2c6416c867302290a86010814b12aa098c58e8599031a11fc1508309091e16e418b89b5222a4b649bc4317848237dc8fc430995fe063458c85b7066e) (ReplayFast.packedGroup 6 0x874099890c843b000409a928911fe21dc4778f65001507b603180610b9224b208cc91f0492248c08c88110fe61f143aa872700ce018c0308927117e07b410e852d115a171c6ec85e51ece239c102935884930464408891f05f256fc20a87c500c6092425e84a1093a243212fc21b15bd0926adf87c50e4e0fdc12483d915be0872124d35900cd0876031805f11de22fc9aa8dc9121a04d443b40678002019c061408b80c6017c0308e591f2638ba033c8c510221fcc033808a8127018c02f85e9274d022e0018c8480cf20443f987c50ed21d54393865700c6000c45f892703da22b42fb80670386022c43b820521d604d409689170f462434737821d0931022e031805f00c2372415688ef0c72171c1a2808a80cf00040318047040a2f743758917125a019c04941ed800219d402f80610bce08ec0e3808c828f018c0a34183843e08dc12f4151913222846e4935510ce04d44534147916a4d5445c41198002030e2cc800996ae19f2000c431118a002400088ac8013002445f81c7020d002645f8009002f0a3408340098186017c03082350eae44e415980ef10bd000649580170d9a19a40048655000220b498a81fd11262acc1fd4017802e000443c8431118e0024488806300be240c20d814702fa219200bc017122e046453f892a8267392447f411992561b4c061800900c6018409987f90f96054408c8183095e3c920c1c009125619540318061120e3b8425d90d111b9054603189091c9223ea099cc85023317dc8e2892a802f030c218800900c6017c00b8911118e060c0a3841b1205024e71d890c802f018c00b935b0e4a44ec71d890d00130024496892b0caa000433486cd2ada0be466f9315027631fc10c83fb0b9a15ec4c940098862231404980090d32030c25a935b0e5e0464473811f049e247a08fc64f285d046613d80088187000443b4093801217cc34c892b000209ec12791c511be244c2f488730976193c031805f0761002600b8009124e024c473892b01860004031806110ee12ec7708815123d030e36989168127000420f8699011621dc031806126b61cac39787f70735022e2f288e6802f10c446240098862231409d892b0bf2471400b84fd067e002200bc06300c2249c0048ee10682247a004c92b0002018c0308877122e249c9ac84b50e563b843fb891f0b9230441504001925610c421981350186049432a866d0012022c09880012736024a000c08b09fa1d6c00b865500c6017c08c80011c7a1ab43458e5510bd046600482d5011613f43ad8017269a2314061865500c6053c35689bf023241547b683032051046602f868b0d12481c42f89f9057604cc0f640938baa57ba045c0c3024a0024112866d0caa022c90d802712bd022e004866d0186049401f808b05aa544c08a85370b69022e00b88d5026a1394004805f02aa05a416a805103c6390a028c66d0b69005e0618009026a005c462806300be054416a84cb1c8e3814181829f1c65005e06181250012089433681350caa4e6c2ea951313460e8421540098cda04d406181250caa04fc045800900be0184ab692a705ae092415a82b700a2005c26591211bea38043a38e2d023e38ac345868d110e2d3487994b903cd014616b80c3026a0924092865500be0184028916103b617bc298927f25ba0f941f4888724ee1a2c03a8e2b0002049c42f405185ae030c09a8249056a04c433681250caa1d8c0288ec30056517c9cd84fd0eb61772028c2d7018604d412482b7254e19b409286550012024c02f8061007e00046fa8e0b02321d9c711811b00a10466890805f00020184a748e01169a04641f4927f18810926ab6806300be018480c8e250e8e053c80f8273007e01847cd80632032017c712824906d222a420b8bf484e70184031901900be389401e824906d2246c194890482673e34099827324010e6e2e386250d490da6733901a84930edc9dc421d925a131447f40c3826a030c10e844f049204b457c821d0caa221c061813f0116002402f806106d20b54a418e2d1c4a1d9c15b868b1c0237d408f8e2a86d3577c09880c3026a087432a888707364d1c022804306d10e6e22783b5049301ec031805f00c20f14714920904320b548e78e471cb643b41cd421d8492087409a865507fe19b45a643ff81860e9a124c0c300be087409a806300c238a416a812d2a1209241d3d4bb02a90926061805f00c6018471482d51c8e04b410f8135074d087609a80c300c6017c030821d1c520b5410f812d1c8e0924a8483a780be018c0308e29248e13ac72d839b88a6395a124c0c300c6017c09a80611c520b54098812d256a018c02f84cb1c0a045c2728dfb1cae04744d5421d826a030c10e8249066a17ec1cd804107fd08761d28335043a17ec9794329899a23da150c2a11245030e09a80c300f204c4194833b9d86026a194c91700fe239c3d1806300c2249c48685e50c4d030e03f80c3026a092619483a70676544a061c2490d9a01cc03c812d0262030c6f492c126c910d6039807900fe04d40968131043e1c04061821d1d862a0a124c14f00fe195440a86ad04922634205806300c23d84812875b09f2245a219c6550da610cc868845908aa1b4c21a44598caa1b4c53f90d100be018422c9121257a3ce422d84a31c5a37dc6fa844d11fd116eab09120886b120c21a445980be))))) (q (q (q (ReplayFast.packedGroup 6 0x28d420585b7002a00ba177c1c3070d0bb6036846f2a0909a6694826919c9095e02f948d04ae05c473742e987c64a4216fd4eb06a50a6e7b8829b09c20bca12bc2ed10fe43dc33a86d10ce25274362859900064f4c2da925316ae095c10d841d1a8219642448dd08593179c54942c7811a16da0e7c1cf03190a8675f83831d89005600a855d0ab63fe214ec13b119509be6a38d591aa609bc65541cd8686486a05fc599017d04ce0e68132839f07041c18de6821f0df40c640c782a64812046c6730cae14bc005864b16ae0a7411481cf011a011c2eb8135018620443b4804703860ab431a88130b32193457d810f149a031c644408d811a073e339829d0452073a14ec6570a5e19cc32582a1053a0af61588ade853b19cc15081cf853a14bc0d486570ce6192c212867505a601240e742a18542023613b8aab0ce60a7433a82d301190a8613b800b0ce62d5c32b852f0c96030c40887af0b32011c0e182a118b6516406391611a2610ac09a89fc8543280409a897c811b19d404681ce853b0a8418b42778ce614bc13b8657056243a414e42b183aa210a14ec6570c9603a414e42a38b320b1a150c00305ce095a13dc0c31022166432687fd021a1a746a3427783ae0d2402340bf858e18a431a87608003000405f427380020c62127c0010765092600087d8847700048e84235800247020e7c6730a5e195c5eb408d846a16e40468047069215b40e786732b9a192c0fb80e9005508d6ae6823a811b06345cc8673062e098c3e4806f0cae0a7c04681c7046a3e8c6b6823b9a2606d4339924c846b15642ce85b7205d08c6339858b25ea161210ec3470b8107b67b981fa83cf3c5476f416f89be14620a8c1cb0bd20ac431c863b0a92367c1a741478dbe1aa451341338bd61c1208cc16f02e24782029c18d1376014c58340b7847a1c8a05ac67503a102a6366866914c62bac164409181e6220a045c22d04623e72033c0670406083c80540679fc2412a031cfd106f63f22030c18719c9017e96d891d05de523493493d3000636540a292e2809f09a453e87d326f9005e05e80b71c0d00261e1815501c24612000c0010cea098c0318001009e204403380b50cbe248c004808b0efe005c18282d905d202442cc867d0c5e017c03080a90386071c0d4888d08de221200bc067002e022a048c08b0002013c40880b50cc2166447c95a7116d022e000804f102202d433088a50012337c031c001009e2044045404f80c6013c004800119be022e151808b0169018e027800100c6046410e85990121046603181191142114445a41198002166402780919cda0632031c063012222b445f81cd123d0246031875500be0184048823b0bd6247a031c755000206a40e180628123013c3b4800111320c74156408b8cc2240a031c06700be01844568bdf020d013e45f8119009e000404888130eaa0024326805f00c2018c023891f1706227c2f4931b1ea6248c51288a680c700043aa8009038635fc0228151028e17bc1a18133113a22942338063274604d430882d507c9018e00085990aa60d0c004806300be022c72c8e611c8a445428681e7057a44f2099c7550266239a0a8c0010ed20ab431c87df0491051e455813311c10466027806700020244180867505bd013e033809110361e143b48009009e20c4004827b00ce051c10f81c3056603ac9b292a705b20c1c0bc93cf04ed013e0048769012200040a385f3101e431408c813522b2032c0e18045055a18e4317936502760b64a138de90d7217f435a85991242013c474411980ce206c3c280090d8600243b48091028e1f14156863b0232239c000859925a1046603188e10232241a0a3c3450127093c2c14091901e431400480910126051c46c827b02a208dc47641518002051c2cc880f218a024c40d878511d622d43e287690002018c0f681c3055a211c31d86a30935051e40790c50122024c40d87850f8a1da4393800900c6017c030935503da070c11a8151028e3724159821f10e203aca93807f29064f3c87d8e24849316642a3423580c61f149aa872700be23744588dc9026a21aa0f6c0091062019a0a8c27b0011024e0f68093038608740a881c30eaa019c000867500be018411a828d011908763aa806700be01844508235051a22120f6c75500ce017c48f81ed1142520444241ed923e1d54033805f00c205445c1948110f5054644c80630f8a4d54453872700be0922049c7c50e4e018c02f81510eaa019c02f8061012622d45f78884812700043e287af00c64d54049890d031a43dc23984fd29ea23fa049c92d00c61f149aa8001008e0024298890d1d36191c10e409180020eac04981ed012209cc023891e84e7018c3e293550eaa1c9c02f81c30266229c44c82499b9204d4433409180c61f140f693550756024400080470892032a048c3ab0492002404888bc849307b403187c526aa0eac393805f1b920924483813510e90926048800883db0eac3aa8009000223b402381c302660244450413380be0184b0040938f3e024c00480010b3204cc45a88f12b4e337c4504133800216643cf80930bd204cc08684bb026a21ba099c0010bd2204c3268f5311d50466256849a801304640008599124e00249d64119924e00042cc811900131fd440980088233000408c81ed124619cc031891f125a14bc15188110f8a) (ReplayFast.packedGroup 6 0x34aa00ac11901524f4ca1d85f70656296c173834306e20d2c9228345025e0bfc00a4161831a537c4da845b0919046605480f115be041c574811902c20b4c5824161aa2615347c641198bee042410c834301524c645af8375023209741a2818d07462054369927326f2078c9c98689156104661a180a916be0dd49c480f115d20d1408385f7008e16dc00a82f11ece1f42084d52724ad03c62fb80f080a3358c67885f701520144078c1d5043656b49e9861680a30d1405485f701e209746ba91c51ad634740c6835f0cda125c65c86671aaa102ca4884b3098a118482e80511f2103c66b98263008e070c0eb80f1039a2a4c07789d681e340ec06140a9857a56fa043c00526ca3e8403b927680c710fc9d440379ea6014a011c56d0aee105a010c6d32929001e0118007004250d405080368043001c010875d090644b40cd850b023100de01080070906066c28584df09c206e4011866901620b8c14f80d5007e119a003c00701421b4c010819b09be19a4270802304f251741918805015204242fe868d010e045c0738d7f006e041a003c0210336142c00380092389001e003806300421a340cd84df0372063424180232596076c08091750392216a031c0070042120c080819b0372063401181db25b20a8445980f10392168c03140078bea001c89883490042066c96c8483020206e40c6802321ee19a4369816109ba0a84078827d09ee076213ec8c31f1a264c186829e800f00840cd92d90906040428581b921ee19a42d685530a9a021c26e80068407117c4d841b98042141c0cdc6d3262905be2a68416804336f40109163065a0daa010cdbd25b619a4010882f022e124c00c854d08d500860b7819b0ff647848818021112613ea0b7c19b23c219a40dc819702de55b20dcc10703361fec8818dbd0372452c01190f70cd21b4c2918d8121ce06341018979042e309c62081c702ee15344b182e105061544a1d85dd1325080e5c489f921b613ea0cdd103056a0adc010c1b92296008c334818d0042066c14f82e116d626cc59f81e6827b2cc407b8b64823343dc08c8155027906e66de802324f106964fc8216804714640d293a10046440c6de81b90f9e4b5c3fd82b50b664fac29d913e837314646de85530045069601185191b7a154c0dc81a509c214646de80230b6618542048bc4837306e428c86d30a3d06e628c81a50a1e4972078c0f1125d069601185191b7a452c33486d3008a154c3e781df086606e451884f311a6113c0b485b28227080c08340878cd24b6c2494023804617e423940238046120c00fc6d3102a0d32003c18d0d1a216c8ba8007003e07fc4974023834a008c06980cf1461008e0d2808709be008a043c2790cd202c414d91ea80473c449d0866910d21b4c20f80870162008c08989d8810f4e8433488690da602b497e8086834b19a4369851504a60fec0b7880d2742120c20783e30a4209f4a2681a50699103e28a866904a60fec0b7880d10d214748b989d9140e103a0b7d0f709c205ba1fdc52b24ba36f404f825d0cd21b4c29f86c107f514fe33487fb0ad215cc249915c8a57145412986690a7e142c295453f8a2a094c33480d50a0e14ae16a88688a3b02c48af935c8a2b145428cc4830da6205456c834c8a2b497427084df0a2a028419186d3102a16cc6de4515a22202c40668a308a271124a98450d821608e42914505826a014a1a9c3530cdd13fe1a98c7e87eb0d4c1fa410b86a6042a01bc353006d05861a9816089f70d4c55944f986a649b227bc353177513d61a98a5289e70d4ca0344e586a61fc226ec3531511136e1a98a5889970d4c90f44c986a64ab2263c3532735125e1a98496893b0d4c2ba449986a642e2249c353178d123e1a98c6a89170d4c959448586a6221a18ac353062912061a9860488ff0d4c2be447d86a63662024c353009111e61a9924c88ef0d4c2b7447586a64f8a239c353255511c61a9940288df0d4ca8e446b86a64b92233c353263d117e1a989a288bb0d4caa0445b86a6225a22cc353109111561a990ea88a70d4c8ad433986a60ce2228c35327c9113e1a992cc863f0d4c18f444986a648b2219c353222d10c61a990ee883f0d4c356441786a6192a1ffc7d328ca2a5a1fbc1db053e2ad40f380db161228345ba84a908ca251a17fc2ff0c3109ae2f99365043e09ac6b88cfa87db0d0c60843df94c20f7cacf43e586a64aea1dbd36f0d6d0ece36b837c876319b4348439b80e60cd21c8c47b0319014616c805086ab055c0834221838e0a343298b0121c5047e2f4869925620d5408f400d85ce04940d58efb0b364f4ca34800d026208845c2438786a60b5c10d90c90bee19b46c182cb1652289cadf80e924990e0e0db8d1316910df61a990d0812f14fc0128225012e4a8a1b4c53f004a006c39c425f86a619c4ab6825f0c950d4e32c83530caa2d021a9c6570caa16e432a86590916195c32a91571ba10d3e6728f3717e90ca66b185ff1ad10c769398f86809f130402743198b5a223a08ecf4b023a3bf20d2d19903490c5e1c8869680e701cc03c936508ea49da183d11507da14dc472415d897205720a2c2d7028a13fa150d50f06fe0a82063c5ef0a6219d49bb85b7018d02fe3fe869f0d3602fc602430396ae431a179cb6509562df205ac48b127d024e12b80b4805f08dc04940159ada)) (q (ReplayFast.packedGroup 6 0x541405b8c1e834716648ea881b0f0a197433d81a310722a542f384d1099e4da48f882db04e509760298205068a0bcc0538b70847b002c2cc91d51026041c3268c3d026a014c11e8f5316a908f60298c3d0b324754409865d0d3219343918f53047a003460c4255836206e433a81d5858e06c42cc867516ae2f7405a41b983620d140d8804703720d0c09d8c10837306c40238045020e19d4550920503b219cc9e981b50b6e0a7c169890a83630d5401b89ce830b0d140654163885a00dc0104137885a008204ac5b70f8d00de01b85e900165684083407d8be609540b18258806f01f404a80370196166406181c310221f7c8ff8c19000632e201bc095006e01f40ea8c191922280c09a8137194d025633a830103a201f4660865d00fa150404a885d197214a417e800a812b166403e803703aa17cc10f936505b2163c41285fd1fea45342ed8649240632444cd8457099a0a540298135149900de2cc80370372025401b818503aa17cc061880f218a20443e287df0b3201f49b2821f05b22c8437485fd0bb60e249aa8053026a032c0e1854509861afc5264185812a024c0ea85f3030a00dc061881b0f0a20443e2859900fa0c4c12e81b12ab2294409a808f177e014a0d8c1d50d860a6204ac037018620443ef807d0a8221742cc80930a86025403e854110ba030c40886310a5232f4aac8a4b17e604d45b34095818620443ef8599036218ac3188094830b00dc2cc81b900fa07540c2826d048e4f4a136c07d0126166406188110fbe00dc001854110ba1f140e1829923fe32f422a8ca5165e014c09a8a4b1f32301212ec093187102560618811143a02520dcc4b70b4100de03e8c8900fa514c06188130c9a06e409a8036837301f406581c30b320a64061881100fa19342f492d1037101f62cc80c31022002c0a1826d00fa15049f085a680fb0754136800b018620443ef85990d46211c0e1827904ba09f42fc825b00fa4a7c10d85c1043201dc8cd841f0d460cfc2a1951f018a14945198ae3015a2a3c25784b500a627fc6a7427d84ba09e400585990d46211c0e195e303aa09b4061881b0f0a20443ef828704f60d1c2a1951f0a4a09f45718b1684fb4f4c16b92a705b246041828475186109ee3d9825f84360cfc523425d84f2002c2cc86a3108e070c136818d0186206c3c288110f5e1da43ef81d50bf2150c31c82af01d609ec12f8135279e014c554825c84bf030c408826d001609e4af1825e84f713f40ea818d0bf215048cd82df04b64a7c13d842700ee086409c89fe84f7014c554837884f316643f280c284db002c06188110b3209b40e1954684db000c00585990a8219d42dc82d304d909be2fc86a1078909b61198fba84bf2bc435f89f284bb05e4143831f0616307a0f1c287080107562068411018620443ef859914e647fc0018b92839b129c02941b9942e1ff20d1c093092212ac13d419ba10a09ba0add08907a2056a0a9c6d713de107a047c131043e0cec04d85db011e14dca33412f8802096c0228915268d046617c86710d9a09743fd91e1070a12841a940518892291a010c051002a33ac68a818d17f6194c0108d4b08c204646b0852d06be04bc02984bf0e12106ca8a8e8f0f76359c3ea8a5b03364ec2097cd15031a04646b0835f0cce14b48b180211a961a6c09a8a8b025e359c2d78593188e51ec2fe83290b7a45a4251908e825f358452d825d0336186419490151f0242840d19294823304642fc91591a2a06340108d4b08c22fec329869b025e296c3668c2f1ad240540cd815300a604d44e78a8b01de12d46fc87d30fb61da416141539a96106c254894702a60fc20cdcc2f1a96061c4e741539a9612a433283890b7a09b422383f30096286a097cd4b1a2a359c0978137ab46014a097cd670186203c86288111a962fec3298d150842114409a8a8b068e575492283b705f2379208cc18d00422fec34d885d196204bc6b38599023104be6a5865314b630bc28089ce8043063468a81371ac20d7c0a9812f090600820a9c5f9238a11cc8b185af0b26186419490a2826f345433981370bf247141d984731ace35a42cc815300a6133495f82d924c9054e210845d067e04ec51b41378ce62174658815300a643dc09b8d69026a115c2418a8b25aa359a0a9ccb117f6345425681531ace030c05380931ad1054e20d8653000e0a3c6b4413788424a24938813b0a71046608c8d14825f358442e8d670186204440787f3218a04bcacc8d68825f095c0e841198d36352c2598462802b014400a85f7031a04bc09b8cef0a5a471467b8093208e046209bc5f704ee471467b412f80a200540978c1f031a17dc34d84fd19ca04dc0cd95bf0a5e0ac418c85ad02a633e49cf8429199a08140f1838708c2199452f82d92589066e6728c1f031a33bc12e8cf90c32411c33189a508f6061c223850502023d3c743413789fa33dc2cc8093217e56dc36c93851c2504be0c6801514b633dc13b825719de411c2968119988e333200ac5f70152005409793d305ce296c19582110686304460a81371cde0d1408c412f815217dc09791c505a616dc8b18160825f04bc2a7825e825f02a40788adf025e153ca89412f8bee1b648ac411980a6078c08c8cbf0fa2171208cc1e300a6030c408880f10261f1486294150232536c1c58cb48233014c0f194152a32) (q (ReplayFast.packedGroup 6 0x124427542a389220e92029c39900a50a861ce8052827304e4029429d894a014a14dc49f00a50a6626c805284db138c029413b8276014a117c42700a50036001800c845b05d4249422b8ca6575202fc05f0dd503c615880f082c3001c46a40638662018a05fc5b5022900062588000816f12345224099895a50e2002c2a9053202dc2f884550132001414d92cb068a0b4c2dc8160816f0a6c05b8345001502de09e84af00a6098c05f87e70ee207bc9c780b7011902fe2a0813522ae397205bc2990536108404c845d054219cc1c98481031a17e41be8347053a00ac2848511086228cc53b83f5109d022e116808b1c4e08ac718408b811608ba04cc2a905360d1414c809921ee0a8a04cc18d04d2002c2ca8099026a02dc19b81d50c320aac1af81a2816f014c25780bf04da20dc05b40998546026414d42ab8b5e164c85142a9830612ec09e42a380a612bc09e42a1884e114214dc0b5097204f214cc13d096a03d214ac30f00150a3e7b5868d1ef50a1676a818c84fb10cc819422d9f3a383c1168fa684f30ccc0c6400b8016359a13bc00b07fd09ce0058be484df002c4ed426d801629ea134c00b1ad909760058d9c84af002c51a425580164fe211ec00b19e50856005894283df002c0f741d580161f420dcc00b16f106de0058bca8363002ca9e41a9801650f20d1c00b1a45066e0058d0e831f002c61b41858016322a0c1c00b197d058e0058ca8827b002c54b4135801635ca086c00b161903d60058d5a8197002c6bc40c78016349a061c00b1abd02fe0058a9a816f002c53740b5801633da053c00b1b99026e00583d6811b002c5cc406f8842014a023ccb10966352a01bc07902a9002e023800b04ae023433a8cdf00de031cab6400b801602340238037013617cc10f839b2a4e24549d580451d85026e04d80378016023402385ef0bf6031c55b927f050a0b5a005c08d008e002c01b8cdf014d00de023803719be002a01bc0b5006e35a4023800b26ca0b6410f80c310361e1401b85f3164217f47fa8ad1050e0c1461740a78be6060a005c00b014e026e04d8046814f029c08381c7018620443b482b3055a18bc31d881b0f0a203c86287c50b3202d402385310bde023405b80bf068a2f9c10a805316a2032c54c8a2f09a6233c8f882db05ba433c13940cb820e071c4088769055a0aa4155863b0566206c3c287c5011a011c07b80f519de307c67c88cf23e20b6c16e8181093613542d583da817f02340239377274602d433a80a7053e16642db80c705a651e205bc0470bde14c40469377153a19d40c740b58006011a053c047011a041c05393771722283c1a281c31c7204f481d40a78196070c04681071722283c71c88110ed20acc077896881272e441468c32811b011c049808d013719d4001806e8127011c29b8673082e023433a809b000a029c05b809301360ecc2cc808d0cea16e405a40b7811a00dc1bb409b808e14dc3398095882e432c04d810d19fd024e02385f30a6e19cc20b84150186023404a80b7012613f405f810d88e2026a05fc80f218a20443e2803700a62ecc24a8389267217f4a858d68816f14dc33984172512104a04ac0470a6e19cc20b808d0cea001404a80a7890208742dc8308812b14dc3398417082a030c40887c5006e024c3f4809500a62ecc4008268812b1124002839904de319c16f4047812a011c21680b7006e00840924047812a011c0d880a727a604ec0c28045036e0d0c01540a7814e025402381b127a60e0c0d440a782c602560d8808d008e029c0d880bf0196025432282c5069248fa05fc6751e9e030c408876905dd025633a8094814f06c404980b7018620443f987c509fa049409a820504aa014c05380bf0335029e061880f218a20443f980a7195a3464acc8d1c817f47d46688d20808f19d404980b703621b6440a8675016e011c13180bf05da541486381250592283a05fc047017e30f2023c599008e02dc08681a309fa06e40928976834702dc27e80bf868a06c2023c0b7018620443b480930362041c32687a1048a011c0d187fd068a13f2023c7a1018620443268047038602fc02381c315ba328412e8cc0816f19d42cc81b1011a02dc2db85f516ae0d1422a80b4834718d434d8b972b0e302205bc093034602dc660818d018620443d780371a4a3ba401041a3816e024c0d181b1008e070c660823d03aa091412ec0c310221d545fc8135153108f604980b7034633040618811172e2cd49a18135142107560d88047008a48149e941a38362011c0e180b7012619d4660826300a651cc6a184ad054502de2cc86990cba02dc0d181d5047a30f4457423d836208f42cc867516ae02341a289a083ab02dc12e80cb036219d40c281d484bb06c42a98045047a166433a8b57016a041c0d1823d03b206d414f859915422e845b9423d816e16648ea88110ed206c4005823d0566070c5ee80ca847b02dc0d88f4f030a155422a41a3836202dc2cc91d5101e431440887f30d3200dc12a80150346556454995991521068e0d88037002a002c05b86a306064f0c53640b7836200dc05b81a3031a005412a823d0b32475440790c510221fcc2d28cb92b3232d212ac0a904ed08f62cc91d50d4632b40538504834708f405bc1b1027e0814005825500a60d142fa83ab0b32475432e869909e2041c22a825d0346) (ReplayFast.packedGroup 6 0x29c0d1825704f101c62fb8341102a01c418a82d7043604ec9bf407182760312027c1a300961a64131813d026a178c115827704dd01062f9821f26ca0c5495b403d809602d401e833500e20384020804e80e302d401e8fa1043e549c19a9365254e17cc03e804b00e20ae45af92eb017209f2038c0b5007a3e8410f952700e2479c1394071816a00f419a804b01ca0114027403d816a087ca9392a726ca012c01e801900e253cc93b826b13920a8432481cc807b012c05a803d043e549c2f9804f01d2039426d81d32755013e10f9527254e17cc761833b275602e426d403d816a087ca9385f3009600f400c8027027601dc04180a3009d01de05a85f3007a03a49b2821f009601dc93b83950bb617f426d82d904d2023c137403d843e012c01e80970a7a508a01ec21f26ca0ae42f980951d8600f408440b580fa06a40db800b0c9e012c002880904c608cc1ab407d80fa098a047c13d031e032c0be85c280fb01f405a808f0096057409e408f816a00bc02580a7027a09740c780cb011e03c409a804b000a0d041a4802b274a3c3c06b80e9027656fc14082690c3207543d687b70cc639d475d8b77218a1cbc0af82db27a21fbc0c08234811f00bc0c7804b04ba04f405380b5000a0b640478305050e068c1e4843903860b5494f408f8efe1da43d792fe80fb023c10f82372bb60fb403e40ed82ca53ca05bc2c51d7d026e78e812120d902660b582a8811f04d42a085bb026d0236338841680fb14c403e405180a2147a039c02b044a3f3c2ee83e92365014641d82ae809f46cc975404d811a012e02586712ada086c02680790892486a026c09b0016012c02786710a0a55b4108805100e6107c04785fd22d212f4026821b02620be404c801d0e1a02fa039c0510096141433882f90136002c02785290d5201cc98a4099809655b410d921b00a20844282812d0ce2215c027809b001611cc20f808f0bfa45a425e804d01fa0e9c993404d8bc60132028c04b2ada086c10c8211026219c417c809b0bf201442248479016e0b7a026c04d0132061205bc04b08e6026c005804f04f619c427e80b728c21b2a05bc81d019e16c2047c04b0d9e026c005804f0bc614a4327850502c64cea039c6c5097a17f4166404f8096337c09a404b809e054c282813100960b5405b81350be6023c0f182f500e63e848f382a502aa44dc7618de927561aec33984db10a6131c21e82aa816f026c00585e300960b64282804f02a6193c0d180cb01da23440c1404b8a0a066c02582d70a0a026c0058211043e04d4294825f016e1fe43e590cd0305012e9b282d70422086404d800b009e14140d481b9026a04b43278aa7009612ac05a404b8a52193c7998389030608e402541e38be610d419a419b8836068a05bc2650305013e28280f50136002c02780b701961a64254864f2aa902de02784a9019638ec0cd8389026a17cc001808e809f013c0c1809b0016121436c93d3083202da027c0cb030602d42548f07009d066e1c58e3b24fa066a04dc50504c6194c2fd81350d36081404d8183071612b441387cb03c649f40d141e383c6032a166c3af03050afe20582570ab216dc16e90ae83c714142fd8135057e08142fb847302c6098c04d847303c50afe102818283c70e2c34d83fd05f9077607094f281db17e423980cb040a01fc2fc86af020e0df436c826305e2078c3bf8769056603ac9a793cf032e145c13782d32066077420080ed16be1dd20f1c107040a0bc4131807f0bf2063c0f180eb05661db43f182bf059a0a1c979919a859b0814005830505b24d9409a915723fd0afe10d840122a20b5a0f1c07f040a17e49a793cf02f20c2c0f1903284ab001434e864f0716437c17e41c18dae20540e0423d9822188a0e0c2550766164c134800b001a08f40e04255801609540838269001a0b34131422d82a202d20e0c527038107be00288fc83830234281826283333acc8b182c51d59003600681991e9d00360a9800c83570ac47e44199833203ac0f78d3b064e06ac0a991768333066436b81c10a4203aca4d826f060637dc21d82ff1bce16e4adf85b683831b5c075949b04de0c0c28381c12422009c15f92d7024608b4187831986323de41628f84863306343538f7e861f15342dc41c181d61b5ca4d826f0606141c0e086a71bce526c36b844b22b107bea4d81ee8607148c28f94fb13f10666a4d819903dd0c062c882e305fe19acaa5939905c60bfc2c8947d06060c04335954b06320c3c1b683090056077c07d934f22e10c3e1718301061e164417f866b2a96136c092830281170b140454319867e102a187c2e30b2217041b68308861b0f3450d817f2a562252181c2ff0b2251f41b6859105fe0b8c335954b28320eb46a68301060653cc01280e111e614cc8ac868b058a3daa181c59105fe0b8c335954b1a9a4604180813b08b10c062c882ff05c619acaa5834708150bfe8ab8c1705c50bf607a90b503450bce3278be285e3002c0e5826285c70b7408382e3057a102c1a28d6085df01bc22142e38b220b8c176d49b062d0b8e13482dd8586041a164c18d20e106c60b59326818f0f8499340c38362030c25f80c682c712a42568162858f1d3c0878f94831b0dec0c642c586fe0632161c59d03190af62d1818c856f0e040c642b186be0632157c49109dd0aae248842a8553)))) (q (q (ReplayFast.packedGroup 6 0x13a0a4c119185504a608c8c38824f1a1c02741238d16013a089c483009d03e6518804e81cf114c0f640e5823214ca03cc37d02aa107c03c82a681b302dc0f28d24816f133425f8d5c8163013c0588ecf03e602dc0878ebe817b154c5c040b7a2c604640588ecf0af23a749658b5f02263a9a058c0b701623a9c08c8b5f259502c6107810681374664027407782323082035c11901c9015608c961680630d544bc401faa620bba00cc1bd035d0016002906d003e458c027800520da006488481c5020e0524087905d065a15e400988611702011400e8350803f043c82e40098786107a002c009000a006400f4009890e0016027811900ee039c82e848301363abc22b8019000a1a1c018800929760684699806b056201544e1406b8232068469994bb1d5e00c400c89ad00ab04fc0bc842d1b86371400c8df7029e3cfc78e8e3f0166107c06c85e101f20f0438984b30dfe01aa004c04f023201dc073905d090600647b78009027e2e7415883208013013c00c848300ee039c82e8f6f0162026c2168123017a3abc01880050d0e37dc78e841f0aa203640ac8009131a03e481590670e261c5414887350dea0624145805482473dbc75780191c7e05040aa80b182322e74158893c800b01dc073800480ef013c24180b1226201dc0418005800a4172058c04f023210ec33584830136115c00c89790b5a041c0a4827d1f6e218410481cb002640ac4c189c123d62b6c5af8275034e02c47ae893a80ef00640618076813711040278027238e026c33586910da6121a04dc3710135039e02791150906006496f9395284241ba04dd05d000a009e8c2878b009e1a042a6845e8033013c0918f6f003207a404d802709060d82013c11902463dbc00c80e503d1006608c804f02463dbc0b3920b022e3abc0128019004e039c093906d0252120c90d81a08253013c3368417090e2b3c2a68b52824704a4091908320da0a247574153966e013a0a4c119042e3d0200fc04f02321b4c0a4902b053e0df400f41498232041c10b820f041241c47db82fb009e1b4c1be401f803e013a086c119009e19ac128827d087a05a40aa40af815a028c05783e10219020e96c8082828b04640278ba1042611041a2810b25f60c5c1ea413d9faa043c7e4403b8d5201bc13e94310076096209dc1191aba061c61c40db8232076c06d8245053e36aa09bc2b11a4904d608c8ba2825b041c0ab89a48257067c3a740ff898a354202ec1db00ba03fc790412185623ab208ec18d1d59046e15e89ce8233296c027410da33a016207fc0db09822c2207ac0c3215903be242840a801305540048c7481230e446778c3301221a9c1b140c3818626dc4e540c3899a030a074d005031a3ffa030cc1f00c20d62072c14d0341032e6ae80b913b9030e26089ac81833dfc7c584451f110296083804f03b6452c14f874f1f2a0b845ba80851f52029470640bf8c9e194c1c782e117b502e623284bf1f0d02d6027914b053e041c027914b03420d72054d095021e42a2053c04f0d1e19ac1e74097a92a013a04ac04f2a961b4ca4d8007090620ac08582ef012a1ec494888030a360aba04ac04f0da6001c51894a700a1023e037845c8107445402c407d809a07c203bc19520dd01c6939806580a6016202fc553079d016603781cc809f041c0ab826e809b02ac8a1404b871221f402940419dea046c746403d821e3de200ec33f068e207c2fc85ad0cd6107c8e286890d0e007401e802b122a1274011812b21ba100a01ec02508b100762fc841f0d120874212866b140900369738a270699002e1ef840a800b0b1416440038006001c08c40038006074401e40038452296c02682e700060074339804b000a0104a26805911260d4a002c22914b6013400e867300be00349e9800b04860b9c00294f302da0fd4165400b8452296c026805f001a0014a79816d01da012c080826f05ce0c9436b9218800b08a452d804d0006012c00e867300be0034080821504c64f4c10c82e701ca03a416782cb2b7e008c00581a900ca00141d9804e80cb09bc87d91571bcd012e52d8229009a012c02f800d003a19cc17393d3022a0194070803b01da01dc403825a80cb000c173801d0ce6045452d8229009a012c02f800d015206a4005826327a601c4a798077000a0ecc8b84005826a001412d85f900f90016137800500ca04f4077814880fb09540c140719bee098c114804d02e20594038807784860fd2038c26f035204d434d83250dae030c4fc811d08ae04f417880c10219012e00e80a927a6086c819401d8096007400c8a5b05ce4f4c10c800306220754114804d026a084400280bf0c8a08f414a404b94b60b9c9e9821900060c440ea86190452013409a821100e207040258195018617140c185b7068a455c234404b842a0404025407194b60b9c9e9821900060c440ea861904d208a4026821b001a04ec123802b08aa01c419f82be80e303fc10a804b87f2122476b4041807a4f4c123821b009619cc10a81010082077c29795bf09fe115407483f909123b4c01580c3045d01060e1804b04c6075c0d48215036e07ba006c139007a01048e686d7099604d4005800d0766098c9e982e70422051414c804f00de07341c49157232a1fd43f08e5c809f002c0c1822d020d010601e82630ca6012c00280cb008203d4027800b00e2) (q (ReplayFast.packedGroup 6 0x19e10c813680c316440d0815c809f06dc28f4033809a4efa014c18d22c60adc82f401b8052006c027946f009e089400d80251d8600cc051807b013e02849d5819d0372001c20b806f264e4c52027c0892bbe01ec04280a3013e028430e81d5009e05ec1ec86a900c1013e00d8067011201ec05180a10c3a0754aef80330192021404f806d036e0144027406780f616cc033408980ce01ec2d980f10036009491f80330192028c042809f05f207c403782af00da01d60db955a80db04941a2840b011100ce033807b006616ca030c0510a0900ce00d8025247e019c064807b014600a4ae385530aa200cc20483b500c206e40e080c50f22049408281071e9e015a030d5c70066102427e80670aa60df424280750ec601845fa8ce500da0d3c1cb4075804a01ec033855303420564ae38033076a102400d923f28760ad415d930721ca029a030c0850192019c2a995c7006610242428107067a3e5478380608067019cae380a3005201ec1ba808500ea03e40668f4f0065033607280b0819301ec03385b301e2058a033c0c90a6a058c03d80672b8e0f3c15c840a80cf019c0e182910399019e01280c9068a48bc0da81b7020e11b403340c980f64b1c1e780d3019a0ef420081a102ba076c5948364814f0334069825300f6028c0508621010a027c012801b0206045c23681a513f2347c82681eb12cd01d6102807502c6035203dc0a7019e05bc10a812b004a006c29c819f010a028c01482d7082e06ec0c9840900f6224c0f781e90191064e1e180d4825704ac0b7c0a702d64b1a095c025003614e406780290be2028c05081f705f2187c0f740c982d6577c0ed80c8819f009400d8539033e07dc053841709ea070420f40c9814602842b987630c3d02c615b818d051d029e0518029011b448c18440858052028c89180d1010a0f3c184808581a20324042808d2bf6154400d8025247e571c01481a1082e0aac1e2805302fa0814092408d814e023405180a101a20214afd86210aa2006c012923f2b8e032404f8029036e065c1e2825101620da40c940b1853607c2042c0a701a20234051809f01620d140678245032e0212067c0d1011a028c05092950152036402c8da3044a2742054c0a9056e063484d40b18b66029e06480a6811b03240f1808d014f05acafd845d00c605a2046c1e30432001c06880cf0146027c014802500360dd42d9923f0aa602340be80e3014e0bbc99381e9056a041c169812b1f29029e13f95c6810b0abc027c21305dd00ce00280b10406029c0b7808500660a440e1843f08ee013a169c2eb021e1d3a027c005016205bc1018291010a00cc05381c3087e008c22e804302ee144c19f82d9009e0b4c0be42d98ad64a1a027c203014e0014058829102de021401981770a260cfc21f845d0086070c01e912f0a6e0b4c00e804e85a703ec01542cd830e02e2142c47f06c9080e0428487016205bc0428033059905be05880050522021401980a7038605bc2d9403d807a3e0a0b7c1c301c605ba053c085248202c2042c0b1036e0214089875d270a181a042c0b1014e021408340df8c0e153410140a7836e029c3a481ec810b06dc0cf817703860b4c12280df01f2038c96c828500460b3c28992fd05c2007404242d3836e0b360bb8606850b154c23740918bea16ca019c0b1020e00140e08123037200cc1e78091057a305c07ac157139d0246855810f02ae425c96c80f5010500ce00281a30382048c0dc8157012242ac0879097065a4ea4166828506ea4b849f390af03be00cc4e242cda752010c0d181c10e0614bc22f93fa81230b7415e8091139e14bc101409189fa27546a880910061021615280851f550b2610b8c411f5504661648c4081230464048406182320182027c1190619007600e804e851f0a3c027400d801a013a003c007009d042608c8108834b04640d240938232024a165c3b1009d0b2608c8a0c857f04641fb42b985da013a0bdc17b009d0aa608c8320828f051c02742a782324be2152c11916e90a8608c8d32853f04645ae417782ee013a0bfc11902fd090608c824083c304640f042178232085a14cc11906b5062e0c5804e852b0c6c0274169809e04640b4429182322e820fac11903e90a2e08c8b4a8513046456d428189ce013a13dc1190b1909e608c8b5e84ef04645d842759372013a139c11923d509be504804e838b0714027426b82322e72134c119269d099608c90dc84c72b3c027425f8dbe013a12ec959009d096608c8a1a84af04643d8416182c2013a12ad17b009d094608c897a848b243c0274243907e013a11ec1190b9d08e608c894a846f0464a334235944e013a119d54b009d08be53f804e845b04644c0422b8232251210dc119126d0866881804e842b046499f4211ab12013a0f9c11916c107c6a89804e83df30b402741eda38a013a0f4d1e1009d0796898804e83c736f402741df823252ea0eac7fb009d0746884804e839b441402741c38d1e013a0e0c689009d06e6366804e836f1b4c02741a98d0a013a0d3c683009d068e33f804e834319b4027419f8cd6013a0cec669009d066e08c8c1e831f046460c4189823228ba0c2c119185d060e08c82a4830304640ce417d823206820bcc119131105c608c8c3482db0464619416b8b5a013a0b1c119053d057e346804e82bb1a5402741598d26) (ReplayFast.packedGroup 6 0x1ac002803f004e05f40f0800302460df409f81df0542067c265841f053e187c79f81310a0a161c059800f05460034010833900560aac23f8107008a3e32010c005000608a42ac82310b1214e415a82bb005a0b5c123810702b600d45bd802104e2380c11d82490eee1bec17280691c6d0086107820909ae02ec7e68fd7174a3f22006c005007e048c013817d06fa132c0ef85050546000c00782a11e7e02cc30f813103c20a7c20f800d033e15642168169021a120422c8253005a0b54083803500422dec12782bd16fe08248274027800a067c01f82b9001a048c013816309e6041c15c834d009a3e3202ec6a7031a3b12008c08b0021003601f8003001a077c297805d00324b2c118405d807e121c006c005001a14bc01f8123033e06440cb805d102a33f48f1405d8c1e0a02006c0050a5e00fc091819f02fa095c00382b925960c2411885ef11861124022800d06fa0762024c20f209100fe01f819f038606dc0be828900921aa4145805d00c208d40eb846680c300fc0cf81c3036e0a2c024828902fa0d3402ec20500f9012601f804880af01ac1774049833e070c0db8163051611b40248355042d012682186a7209500fe0d081c3036e05f40ef803f148a0cfc046403f8342070c0db817d118200fc0d084c8807f110c0a78168806f001401f80370382068402482cf009b00142458cfc8093001401b816b03b6058c15a83728083110c0048168807f05ac019844308460d4401ec03f02d100de00281c103420df401b817d012a00140e0816b004d00de01b8033003b05ac1218423003a41640b4403782d6000c0ef8289051601f401982ef25964a5406c80a8806705ac1a64013816200f2001c1fd02c2001400181e3056a075420e81a108a6224c0f44003800a057c083800300260584003817d02023d3c0198e85041a39da009c0050006041c0af8007037210ec22080131f1a058c1448079006d000e00181a11afe344c024818a806f03944f24033800e039200cc00502be068489e88c28027001415a84fb03a9003e0ef809880170d540058107051a25e40e38f4f0452040400781db02c63a2a007c00512f208a47a78107038e0acc3b787b500160a34080829102c6362c4a0812d038e08a425c8f9912ba14c420b8415086d002e0bc81071e9e04d40e382b30ede1ed40cd807728ee0622002c00f000a002c003848680170684007843b1bee105c00281e514ce074a002cdf70016004c00280eb04de06dc00c8033006e0df40368405008207d424781c8806f09bc1a6403384de06dc0b1802786fa0d3200cc26f1701004e00581b7102a002c13185510aa6041c00981b704be058c5828019035e04440ab91a4802715341314005801e002c08380270f16098c2d9826f017a3a34131805703fe09e413980130af2477c08e8004804f009c04d800a804f041c0058263001e06dc01b804d04be009c01940378a82055c01b403382c63a848b1803302420a92026c263001e058c0fa80271d41002e6fb804d2852002c026805d02d601ec033804d03ee0174030856d07510176005817d009a0684007806100ba01ec083811b1eea096421d824d04fa3eea03dc17d001e37cca72405d868a305c8fc8066806f058c036400b8016068408a400b809a003c01b840b048203bc3548127013a07dc132807b0c920174005870e80bb00dc026809d04ca07dc160840b001e09043e6808704ce1aec0a3850500ba01b203dc1f108a214dc523807b02490276053804c806f013404e839f006e11fc053cdf7285100de04e82cb0d520e7c02681a1001e192427a858103ee121c2409115267210f494381df006e049204ec005001e049c242823f02ae06fa049c07704d6086c532404da2c6024c02685410b660e7a049c00f090e01342a081a109d2090420583cb164a1e2c1df843b05c616cc132827d09ca06648b3820101ba05544f8404d86aa003c243804d068a019a044c355136501360448355135e274c4e082b1098a041c026916320c1013600784870342065402692df00de139413e94d3002502264e68157161d02161b780a3015a0c1a03ec5f900fe04ba03dc5f9104501b60ed8c41042e3e8a033c40b047e0012030c487001d014e3ce83dc8067024c083400f82a6003c13c8265000a0adc0194029838e2e4a007c053001e00a4002400f801e13a4205846d068a0b8c2d9810f20c5014e007819f038a07440ac86a9020e0adc002800b00a6043c1b3902680a71f3c022835100ce076a007c00f038a014c030810680cf00745c0406199ba57447dc405384f209940028033831a2c9a007c219001e41d4673804d0066060c83c810700ce4074029812900da41a403085bf1ae9014e10c800f20ea339c0268183006641e40838067203a40b4029828d00da41a403d85bf172606840ac903f2856337203dc06700c101b610c8ce707ce01f404e40618bb6177c354864502b1014e10c800f20ea339c0268183006641e40308107000a06540b681490bfe05c402981f3031d014e02985f10bb6019ea1d8cdc80c30864673804d264a088c0ba825c801f08640078d1901fe35ba00cc61900322e52007c06120ee019c0838219001e08dc66e400f843250ec20e8283034206f400786a902b1019e25e821920f2458c82f91dd00ce32dc2ff8cc3058206f40d08f1f02b2113435481af1a39))) (q (ReplayFast.packedGroup 6 0x1c673801f013e469c015801b006610fc0218449168a008c006401d8056004c002801b0146027c001803300320bbc2218051055e0874324849313f2030c20580a88027000c01580330032458c27c8579093a12040048177004e109403780ad07d609e408b801313f2041c06183d3047e0df493c801c8027458c21f849c800b006400291590026012407d80fd006610fc2a884590122144a024c01922b200cc0aa84490aa20f0c92c4013803245640048748800b00cc0248213000a00241538181047a059c564400580920a5c02480eb00561644029805500ae004c21f800502fe08e412c81f10a4a0a4a02bc05300aa012421f802380064c9400f826500660064085837d005649c40f8854d1bfa000c00c80970046136c05a80bf255e0afa02ac02b0032081c12840538092084c019802b003202ac17b82cf03f605dc03180228093000c01582ef00a605946fb8207009227e40618d4d0151014e0158443084a0bbc0018019022e06044fc80510186065405483ad083d0036009800d0125001e003802b00660064050809f014601d4157800f0a0a1432024c02b088610941778019040e03b428f4047839e0c046f3403f8882070a00fc02b003201641978021083e0ee400f402d805a0b143539094805b42b40c6909e804f00640898522803300dc0db80270032002414583ce803300641a2802d020e26cc01f82bd1a2900fe01b80271bee0e32016c03f00320d141a38063005a038424c402d805a00dc0138019068a00fc031827d0d5206e40db9163079e09946a682e3077e4c9409e80c104b6046201fc1b70032009c19f803705de110c10e8649084a00fc1e78d4d077e0554a79403f806e00b4ac0403b81ca0c6200cc1b9036e00b40138053020e017c00c8047007e0a1c0b1827304f213b4024803b099a018409a81850292072c23280b91fa6039413e824b01c6055201dc1b7007e09cc0dc827909da058c029802d004e01bc17780590076480a024c1b9036e009c6608c0d1ad2357409483130966194c0c384651b4e553201fc019008e00fa00cc1b900ee2f8400c8d24807f017c02a8057037206dc013803f0276032a01fc05f00aa015c08381b7004e1334030814908ca012401f406180be06dc0138019059a2fd202fc1b912f205e400c89dc80af041c0298037005a009c03782ef00b209f493880e1065e480c7c6808f01cd01560838053006e06e40db802d004e065403782ef04fa485c0f3838d04162ad2023c1b9036e077c02b403f806e009c23284c5216100660db86af003200fc044866500a6273c80a80471a961acc0c384652789014e01b81b7004e0d0c20580532afa0f3c18492fa807f00642fe801500a6358468a803f1dba488442e4053806e06dc013840b079e161c97d403f8ca606dc3578699139e405402394cf1a9500660838037036e009c34c85410396018400c85fd002a01540ef803f00be266c6538cb5030e11942c390331e9100fe01b802d0d5221746f0945480331a6408381cb00c2150402980191dba217401f90cb008a37f200cc1b70d32041c0e580610032329c6ed83571069006634c8107039606dc00c4061836e324464c85e905e5014e08381cb0d5e014c02bc1b7004e002494a91b506de003402b40558d32005402a85e900bd015665a800900a9017e2a0802d004e0bcc256851305dd014e02a85e900a501560db80270d5e266c653818708ca131418e4053836e1a6400cc2f31bd612b42824015802a014c00c8037005615642fe809724fe3704a1d93bd02c6041c0159279058d010601b84ca807f17cc10f81088033156400a80370056205404b40158032041c1618015007e01540758f4f020e0d34134804080ab041c1618031233e03d201fc019002a2e0200cc107002a17fc00c82c30ab217f493f8dc10bde14c4461943b00aa4ef49db8b3b076a158c07440298d32273c4bc89c702e6266a00ac029020e17fc2ac85fd0586005401f80530be602141aa89cf12f226cc0e581aa80a717fc00c8106807f041c8198ff50033055c4eb401580520ae42168559002a0064461939900bd00562a080148053041c01e85ff0ab2058c1618053007e230c0308029141500fe2ac8107058600fc02981a1227901864618fb1051a2e4a029c10705860106029827b02ae09da01fc2b9020e458c1e7840b068a076c029813c807b041c0ab8178800b051400240378382001201ac1a9000900ce0d38004805b068c002402b82be0012013c1230009003e021800e804300140e08551083d003e0a691ec801b091405b80a88013067c006816b0012144c002800d02d60024963815f001e110c01e88f2801f0024019800c80130014007800d02d62d4c0e0837d029600240af819f01be00749068036803b058c10b8c4105920adc12a400f800a00340e0815f00820534002800d02be00240be820704890026002800d001207041de841e80130014006800902be034488081c1281e102c17494a704a211f4460912f00460e840b4801d28690026006816b069a0db4006819f01be0014006828b080e003c010819101a205ac0e0815f036600245a98117216e00dc0fc80a48043001400681c106f9003e002800d051644040e0815f02ca0942006c03f0482067c224800d004e05f40cf800f024a07842828537082e04c40b482aa801f009c035400d804e) (q (ReplayFast.packedGroup 5 0x4cc07580f3003637740008591045e003c014401b86264f3c5cd4019803212ac28240198002164400692610e39001600284fc802f03d408340158062061400b81070002001400a819b0b220b442478188802f00140c2819b0062063c083815101e605e200ac037000100462d98000801f000401b837c80170104000c001002a026c002835512d2000c4ee8699134a00040db803d12f2041c0b1800f288a266c25b82208003001400a800306aa27744d289c7000225a40d0800b024a3c1c0084001800a00541aa800313ba271c4d2801713ae00641028a49000226ca00cc00506aa271c4d2800313ba03947a78ee31365005e0178015800a000c1aa897913ba26944e7824d002a266c25b811e802b0d544e7824d020e005410b82bd04f500560028355139e25e4001801313ba093434c85f903da13f400a80eb078e265c61488fc802b17e403f93cf04d20a7c15081df122a10040408f3e80270d544bc8007002612e407b89cf06aa001c4bc800d020d004e1aa8940802317bc4618531145211240228d13082e012c039829c801f4e1402681db1f19003615e8260800f04b4002c005001e02b40069123000e1142002c00d000e0044007819f000a0d1400c837d07ca4b2c92d82848023003c0cf8007000a0034008847f250500460068013010645c4a79400d8022004c002800f033e08cc006803a8023001400a800f033e08cc9cc801300320034003840b07960eac1be834706da0f94994805b0602005c22c8025082e14dc113801105323a147b48f4d1c0e3d8c01c91e50359005600c8005001e067c01f4013826200640078005033e070c006800708824a3422c400f801e001415c400f802600d424b8013001e003400280150882000c0ca802d018637dc0e740158006102c1d58d4d001e031c00c80ef001a00142168df703ba53cc02380d70602331c0618e631f16218c76c4013800e001400c927108860f3c07791ec801f003c02c801327320a52009c013001e01649de8505001a001418c83cf088237dc04982a9039e0ac400d801504ea019411f401b85ba425a00ac005079e003c02c93bd001a0c64282822b1bee11040e7802d045a24e4154801501260ac4009805d028208fc03883bb1579004e0078059277a14140068005015e00ea007c505001a001400783eb015e09b41f78319012608ac15482b1002a428c3539098801f04e400184ec801b00342828003001a0064007811301de00240ef836f000a06c406c802c801f001c007400d800e0034007c00f08850036089817c800f001400c8210800b00ac00c8013000a006c0038009001e23cc1a58096800f004c0028003003a) (ReplayFast.packedGroup 2 0x180210001000e00180050d32036c005889a800b005c00180110002041c0158591000e00240098031002a072c0a188330032003435180050a96002c02787e703b6058c25e877102ae0ab415989dd0c5e10bcad59118801b00c40098007002200040838003001200642c8800d0e3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37994 : (runProg 6 (evenMask 217) (s37994,get4 s37994 0) p37994).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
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
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h56 h64 h76 h77 h84 h90 h91 h93 h94 h98 h100 h107 h110 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37994 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,Z7623,(R u1 Z4 1)⟩,⟨Z974,Z4927,Z974,Z974⟩,⟨(R Z2053 u56 56),(R (R (R Z5409 u56 56) u90 90) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2838,Z6934,Z2838,Z2838⟩⟩,⟨⟨(R Z294 u69 69),(R Z4146 u84 84),Z7780,(R Z294 u69 69)⟩,⟨(R u71 Z1172 71),Z5038,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2264,Z5710,Z2264,Z2264⟩,⟨Z3105,Z7077,Z3105,Z3105⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4614 u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1606,(R (R Z5163 u84 84) u107 107),Z1606,Z1606⟩,⟨(R Z2478 u64 64),(R Z5792 u107 107),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3378,Z7216,Z3378,Z3378⟩⟩,⟨⟨Z772,(R (R Z4829 u76 76) u107 107),Z772,Z772⟩,⟨(R u4 Z1836 4),Z5292,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2658,Z6031,Z2658,Z2658⟩,⟨Z3616,Z7473,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3873,(R Z7650 u28 28),(R u65 Z26 65)⟩,⟨(R u93 Z1060 93),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u121 Z2115 121),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2876 u120 120),Z6970,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4215,Z7831,(R u71 Z321 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5062 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u77 Z2334 77),Z5731,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨(R u62 Z3182 62),(R Z7118 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u4 Z555 4),Z4691,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1654 u94 94),(R Z5192 u84 84),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2504 u110 110),(R Z5813 u107 107),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3430,(R Z7254 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z807 u76 76),(R Z4862 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1919 u69 69),(R Z5346 u90 90),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2681,Z6218,Z2681,Z2681⟩,⟨Z3675,Z7510,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3939 u107 107),Z7716,(R u65 Z69 65)⟩,⟨Z1105,(R Z5003 u107 107),Z1105,Z1105⟩,⟨(R u98 Z2177 98),(R Z5657 u100 100),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u121 Z2951 121),(R Z6997 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4422 u100 100),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u91 Z1384 91),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2404,(R (R Z5751 u56 56) u120 120),Z2404,Z2404⟩,⟨Z3257,Z7154,Z3257,Z3257⟩⟩,⟨⟨Z663,(R (R (R Z4748 u56 56) u76 76) u120 120),Z663,Z663⟩,⟨(R u98 Z1744 98),(R Z5248 u100 100),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2560,Z5833,Z2560,Z2560⟩,⟨Z3500,Z7398,Z3500,Z3500⟩⟩,⟨⟨(R Z859 u89 89),(R Z4883 u76 76),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1966,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1966,Z1966⟩,⟨Z2740,(R Z6542 u28 28),Z2740,Z2740⟩,⟨Z3729,Z7537,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4042 u76 76),(R Z7751 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),Z5019,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2247,(R Z5686 u100 100),Z2247,Z2247⟩,⟨(R u57 Z3021 57),Z7032,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4531,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R (R Z1575 u27 27) u29 29),(R Z5143 u84 84),(R (R Z1575 u27 27) u29 29),(R (R Z1575 u27 27) u29 29)⟩,⟨Z2437,Z5768,Z2437,Z2437⟩,⟨Z3321,(R Z7192 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z723 7),(R Z4774 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1779,Z5272,Z1779,Z1779⟩,⟨Z2625,(R (R Z5854 u56 56) u120 120),Z2625,Z2625⟩,⟨Z3546,Z7428,Z3546,Z3546⟩⟩,⟨⟨(R Z915 u90 90),(R Z4904 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2012 71),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2772,Z6890,Z2772,Z2772⟩,⟨Z3778,Z7584,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3833,Z7627,(R u1 Z12 1)⟩,⟨(R u4 Z982 4),Z4931,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2071,(R Z5414 u90 90),Z2071,Z2071⟩,⟨(R Z2850 u56 56),Z6946,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4159 u84 84),Z7818,(R Z298 u69 69)⟩,⟨Z1184,Z5042,Z1184,Z1184⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z5714 u56 56) u120 120),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3115,Z7082,Z3115,Z3115⟩⟩,⟨⟨Z493,Z4635,Z493,Z493⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5172 u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2486,(R Z5796 u107 107),Z2486,Z2486⟩,⟨Z3385,Z7223,Z3385,Z3385⟩⟩,⟨⟨Z779,(R (R (R Z4835 u56 56) u76 76) u120 120),Z779,Z779⟩,⟨Z1871,Z5299,Z1871,Z1871⟩,⟨Z2662,Z6126,Z2662,Z2662⟩,⟨Z3642,Z7484,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3877,(R Z7691 u28 28),(R u65 Z33 65)⟩,⟨Z1076,Z4985,Z1076,Z1076⟩,⟨(R u121 Z2128 121),Z5634,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2938 57),Z6976,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4227,Z7843,(R u71 Z329 71)⟩,⟨(R u57 Z1244 57),(R Z5067 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u62 Z2351 62),Z5736,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3201 126),Z7124,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4722 u56 56) u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1659,(R Z5198 u90 90),Z1659,Z1659⟩,⟨(R u57 Z2512 57),Z5817,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3454,Z7272,Z3454,Z3454⟩⟩,⟨⟨Z811,(R Z4867 u76 76),Z811,Z811⟩,⟨(R Z1923 u69 69),(R (R Z5355 u90 90) u100 100),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2690,Z6342,Z2690,Z2690⟩,⟨Z3691,Z7516,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3982 u76 76),Z7727,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1112,Z5007,Z1112,Z1112⟩,⟨Z2198,(R Z5666 u100 100),Z2198,Z2198⟩,⟨(R u121 Z2961 121),Z7016,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4474 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R Z5121 u84 84),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z2409,(R Z5756 u107 107),Z2409,Z2409⟩,⟨(R Z3261 u125 125),Z7159,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R (R Z677 u13 13) u30 30),(R (R (R Z4752 u76 76) u84 84) u90 90),(R (R Z677 u13 13) u30 30),(R (R Z677 u13 13) u30 30)⟩,⟨(R u98 Z1757 98),Z5258,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R Z2585 u34 34),Z5837,(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3506,Z7407,Z3506,Z3506⟩⟩,⟨⟨Z877,(R Z4887 u76 76),Z877,Z877⟩,⟨(R u7 Z1981 7),(R Z5374 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2745,Z6638,Z2745,Z2745⟩,⟨Z3738,Z7550,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z268,(R Z4058 u90 90),(R Z7755 u28 28),Z268⟩,⟨(R u7 Z1143 7),(R Z5024 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2251,(R Z5692 u100 100),Z2251,Z2251⟩,⟨(R u121 Z3045 121),Z7040,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4551,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u93 Z1581 93),(R (R Z5148 u84 84) u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2450 u107 107),Z5773,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3328,Z7198,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1791 u3 3),Z5276,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2640,(R (R Z5861 u56 56) u120 120),Z2640,Z2640⟩,⟨Z3564,Z7442,Z3564,Z3564⟩⟩,⟨⟨(R (R Z938 u3 3) u27 27),(R Z4910 u84 84),(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨(R u71 Z2019 71),(R Z5393 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2789 62),Z6895,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3784,(R Z7591 u28 28),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R Z7633 u28 28),(R u1 Z16 1)⟩,⟨Z1023,Z4936,Z1023,Z1023⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5594 u100 100),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z2865,Z6953,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4178 u56 56) u84 84) u120 120),Z7822,(R u7 Z306 7)⟩,⟨Z1203,(R (R Z5048 u56 56) u120 120),Z1203,Z1203⟩,⟨Z2295,(R (R (R Z5722 u56 56) u107 107) u120 120),Z2295,Z2295⟩,⟨Z3119,Z7090,Z3119,Z3119⟩⟩,⟨⟨(R Z515 u3 3),Z4647,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1639,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1639,Z1639⟩,⟨Z2490,(R Z5801 u107 107),Z2490,Z2490⟩,⟨Z3413,Z7241,Z3413,Z3413⟩⟩,⟨⟨Z788,(R (R Z4842 u76 76) u100 100),Z788,Z788⟩,⟨Z1897,(R (R Z5304 u56 56) u120 120),Z1897,Z1897⟩,⟨Z2666,Z6149,Z2666,Z2666⟩,⟨Z3649,Z7494,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3881,(R Z7696 u28 28),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,Z4990,Z1088,Z1088⟩,⟨(R Z2157 u34 34),Z5643,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u57 Z2942 57),Z6985,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4271 u90 90),Z7849,(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1312 u28 28),(R Z5072 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2360 62),(R (R Z5740 u56 56) u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3231,(R Z7133 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u93 (R u77 Z631 77) 93),(R Z4734 u76 76),(R u93 (R u77 Z631 77) 93),(R u93 (R u77 Z631 77) 93)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u121 Z2538 121),Z5822,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3469,Z7276,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4872 u76 76) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1949 u34 34),(R (R Z5362 u90 90) u100 100),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6394,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3710,Z7520,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),(R Z4006 u76 76),Z7732,(R u4 Z160 4)⟩,⟨Z1121,Z5011,Z1121,Z1121⟩,⟨Z2210,(R (R Z5674 u100 100) u107 107),Z2210,Z2210⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7020,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4498 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1427 91),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2417,(R Z5760 u107 107),Z2417,Z2417⟩,⟨(R u126 Z3294 126),Z7166,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u77 Z683 77),(R (R Z4761 u76 76) u84 84),(R u77 Z683 77),(R u77 Z683 77)⟩,⟨(R (R u98 Z1761 98) u100 100),Z5262,(R (R u98 Z1761 98) u100 100),(R (R u98 Z1761 98) u100 100)⟩,⟨(R u98 Z2598 98),(R (R Z5844 u56 56) u120 120),(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3524,(R Z7413 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z885,(R Z4892 u76 76),Z885,Z885⟩,⟨(R u7 Z1990 7),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2758,Z6694,Z2758,Z2758⟩,⟨Z3758,Z7559,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z285,Z4091,(R Z7761 u28 28),Z285⟩,⟨(R u7 Z1149 7),(R Z5028 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2255,(R (R (R Z5699 u56 56) u100 100) u120 120),Z2255,Z2255⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7049,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z453,Z4587,Z453,Z453⟩,⟨Z1588,(R Z5153 u84 84),Z1588,Z1588⟩,⟨Z2454,(R (R Z5783 u56 56) u120 120),Z2454,Z2454⟩,⟨Z3352,Z7202,Z3352,Z3352⟩⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R (R Z5282 u56 56) u107 107) u120 120),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2645,Z5868,Z2645,Z2645⟩,⟨Z3570,(R Z7449 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R (R Z943 u3 3) u27 27),(R Z4916 u84 84),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨Z2024,(R Z5397 u90 90),Z2024,Z2024⟩,⟨(R u126 Z2806 126),Z6899,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3801,(R Z7595 u28 28),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R Z7646 u28 28),(R u65 Z21 65)⟩,⟨(R u93 Z1051 93),(R Z4944 u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u57 Z2089 57),(R (R Z5605 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2872 u120 120),(R Z6961 u28 28),(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4191 u90 90),Z7826,(R u7 Z316 7)⟩,⟨Z1210,(R (R Z5055 u56 56) u120 120),Z1210,Z1210⟩,⟨(R Z2319 u13 13),Z5726,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7097 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z547,Z4666,Z547,Z547⟩,⟨Z1649,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1649,Z1649⟩,⟨Z2500,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2500,Z2500⟩,⟨Z3424,Z7246,Z3424,Z3424⟩⟩,⟨⟨Z800,(R Z4855 u76 76),Z800,Z800⟩,⟨Z1905,(R (R Z5310 u56 56) u120 120),Z1905,Z1905⟩,⟨Z2674,Z6158,Z2674,Z2674⟩,⟨Z3663,Z7500,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,Z7712,(R u1 Z43 1)⟩,⟨(R Z1100 u30 30),(R Z4996 u100 100),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2162 u34 34),(R (R Z5651 u56 56) u120 120),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u57 Z2946 57),Z6990,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4283 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1374 91),(R (R Z5078 u84 84) u90 90),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u62 Z2367 62),(R (R Z5747 u56 56) u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3242,Z7141,Z3242,Z3242⟩⟩,⟨⟨(R u93 (R u77 Z641 77) 93),(R Z4744 u76 76),(R u93 (R u77 Z641 77) 93),(R u93 (R u77 Z641 77) 93)⟩,⟨(R u65 Z1701 65),Z5240,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),Z5827,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3489,Z7285,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z847 65),(R Z4876 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u98 Z1956 98),(R Z5366 u90 90),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z6410 u28 28),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3716,(R Z7527 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R Z4026 u76 76),(R Z7737 u28 28),(R u4 (R Z164 u3 3) 4)⟩,⟨(R Z1127 u94 94),Z5015,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2243,(R (R Z5679 u100 100) u107 107),Z2243,Z2243⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7025,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4515,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,(R (R Z5137 u84 84) u100 100),Z1553,Z1553⟩,⟨Z2429,Z5764,Z2429,Z2429⟩,⟨(R Z3315 u120 120),Z7170,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4768 u76 76) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,Z5267,Z1765,Z1765⟩,⟨Z2613,Z5849,Z2613,Z2613⟩,⟨Z3531,Z7420,Z3531,Z3531⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4900 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),(R (R Z5383 u90 90) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2767 u125 125),Z6886,(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3763,Z7566,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z290,Z4119,(R Z7765 u28 28),Z290⟩,⟨(R u71 Z1165 71),(R (R Z5033 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2259,(R (R (R Z5705 u56 56) u100 100) u120 120),Z2259,Z2259⟩,⟨(R (R Z3093 u28 28) u64 64),Z7069,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z462,(R Z4599 u107 107),Z462,Z462⟩,⟨(R u93 (R u91 Z1592 91) 93),(R (R Z5157 u84 84) u107 107),(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨Z2469,(R (R Z5787 u56 56) u120 120),Z2469,Z2469⟩,⟨Z3359,Z7210,Z3359,Z3359⟩⟩,⟨⟨Z758,(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),Z758,Z758⟩,⟨Z1824,Z5287,Z1824,Z1824⟩,⟨Z2649,(R (R Z5872 u56 56) u120 120),Z2649,Z2649⟩,⟨Z3612,Z7469,Z3612,Z3612⟩⟩,⟨⟨(R u91 Z961 91),(R Z4921 u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2035,(R Z5404 u90 90),Z2035,Z2035⟩,⟨(R u126 Z2818 126),Z6910,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3808,Z7613,Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,Z7624,(R u1 Z5 1)⟩,⟨(R u4 Z976 4),(R Z4928 u107 107),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2054 u56 56),(R Z5410 u90 90),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z2839,Z6939,Z2839,Z2839⟩⟩,⟨⟨(R Z295 u69 69),(R Z4150 u84 84),Z7787,(R Z295 u69 69)⟩,⟨(R u71 Z1174 71),(R (R Z5039 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2280,Z5711,Z2280,Z2280⟩,⟨Z3106,Z7078,Z3106,Z3106⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4619 u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1614,(R Z5166 u84 84),Z1614,Z1614⟩,⟨(R Z2479 u64 64),(R (R (R Z5793 u56 56) u107 107) u120 120),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3380,(R Z7217 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z774,(R Z4832 u76 76),Z774,Z774⟩,⟨(R u4 Z1837 4),Z5294,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2659,Z6074,Z2659,Z2659⟩,⟨Z3618,Z7479,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3874,Z7668,(R u65 Z27 65)⟩,⟨(R u93 Z1064 93),(R Z4950 u90 90),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u121 Z2117 121),(R (R Z5629 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2934 57),Z6971,(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4218 u107 107),Z7832,(R u71 Z322 71)⟩,⟨(R Z1232 u120 120),(R (R Z5064 u84 84) u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u77 Z2336 77),Z5732,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨(R u62 Z3191 62),Z7121,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4699 u56 56) u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1655 u94 94),(R Z5195 u90 90),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2506 u110 110),(R (R (R Z5814 u56 56) u107 107) u120 120),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3437,(R Z7255 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z808,(R Z4864 u76 76),Z808,Z808⟩,⟨(R Z1920 u69 69),(R (R (R Z5349 u56 56) u90 90) u120 120),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2682,Z6322,Z2682,Z2682⟩,⟨Z3677,(R Z7512 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3947,Z7723,(R u98 (R u65 Z70 65) 98)⟩,⟨Z1106,Z5004,Z1106,Z1106⟩,⟨(R Z2185 u110 110),(R Z5659 u100 100),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z2952 121),(R Z6998 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4442,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1386 91),(R (R Z5086 u84 84) u90 90),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2406,Z5752,Z2406,Z2406⟩,⟨(R Z3258 u125 125),Z7155,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R (R Z673 u13 13) u30 30),(R Z4749 u76 76),(R (R Z673 u13 13) u30 30),(R (R Z673 u13 13) u30 30)⟩,⟨(R u98 Z1746 98),(R (R Z5249 u100 100) u107 107),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R Z2581 u34 34),Z5834,(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3501,Z7400,Z3501,Z3501⟩⟩,⟨⟨Z864,(R Z4884 u76 76),Z864,Z864⟩,⟨(R u98 Z1969 98),(R Z5371 u90 90),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2741,(R Z6549 u28 28),Z2741,Z2741⟩,⟨Z3733,Z7547,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4046 u76 76),(R Z7752 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),Z5020,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2248,(R Z5689 u100 100),Z2248,Z2248⟩,⟨(R u57 Z3029 57),Z7034,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4539,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1578 u27 27),(R Z5144 u84 84),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2441,Z5769,Z2441,Z2441⟩,⟨Z3322,Z7193,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4775 u76 76) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1787 u3 3),Z5273,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2632,(R (R Z5857 u56 56) u120 120),Z2632,Z2632⟩,⟨Z3547,Z7432,Z3547,Z3547⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4905 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2013 71),(R (R Z5388 u90 90) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2777 62),(R Z6891 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3780,Z7586,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3840,Z7628,(R u1 Z13 1)⟩,⟨Z983,Z4932,Z983,Z983⟩,⟨(R (R Z2077 u100 100) u120 120),(R (R (R Z5415 u56 56) u90 90) u120 120),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z2862,Z6947,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z302 7),(R Z4162 u84 84),Z7819,(R u7 Z302 7)⟩,⟨Z1187,(R (R Z5044 u56 56) u120 120),Z1187,Z1187⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z5715,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3116,Z7084,Z3116,Z3116⟩⟩,⟨⟨Z497,(R (R Z4638 u56 56) u120 120),Z497,Z497⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5175 u56 56) u84 84) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2487,(R Z5797 u107 107),Z2487,Z2487⟩,⟨Z3386,Z7224,Z3386,Z3386⟩⟩,⟨⟨Z780,(R Z4837 u76 76),Z780,Z780⟩,⟨Z1879,(R (R Z5300 u56 56) u120 120),Z1879,Z1879⟩,⟨Z2663,Z6127,Z2663,Z2663⟩,⟨Z3644,Z7486,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3878,(R Z7692 u28 28),(R (R u65 Z34 65) u69 69)⟩,⟨Z1077,Z4986,Z1077,Z1077⟩,⟨(R Z2131 u107 107),(R (R Z5635 u56 56) u120 120),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z2939 57),Z6978,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4231,Z7844,(R u71 Z330 71)⟩,⟨(R u57 Z1245 57),(R Z5069 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 Z2354 62),Z5737,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3204 126),Z7126,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4723 u56 56) u120 120),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u1 Z1672 1),(R (R Z5199 u90 90) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2515 57),Z5819,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3455,Z7273,Z3455,Z3455⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4868 u76 76) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,(R (R Z5359 u90 90) u100 100),Z1924,Z1924⟩,⟨(R Z2691 u56 56),Z6359,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3696,Z7517,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3986 u76 76) u90 90),Z7728,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,Z5008,Z1114,Z1114⟩,⟨Z2204,(R (R (R Z5669 u56 56) u100 100) u120 120),Z2204,Z2204⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u125 125),Z7017,(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4478 u100 100) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2411,(R Z5757 u107 107),Z2411,Z2411⟩,⟨(R Z3263 u125 125),Z7163,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4755 u76 76) u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u98 Z1758 98),(R Z5259 u107 107),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R Z2586 u34 34),(R (R Z5840 u56 56) u120 120),(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3517,Z7408,Z3517,Z3517⟩⟩,⟨⟨Z879,(R Z4888 u76 76),Z879,Z879⟩,⟨(R u7 Z1984 7),(R Z5375 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2749,Z6639,Z2749,Z2749⟩,⟨Z3739,Z7554,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z269,Z4079,(R Z7757 u28 28),Z269⟩,⟨(R u7 Z1145 7),(R Z5025 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2252,(R Z5694 u100 100),Z2252,Z2252⟩,⟨(R u121 Z3046 121),(R Z7043 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z440,Z4559,Z440,Z440⟩,⟨(R u93 Z1582 93),(R Z5149 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2451,(R (R Z5776 u56 56) u120 120),Z2451,Z2451⟩,⟨Z3337,Z7199,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z740 71),(R Z4782 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1803,(R Z5277 u107 107),Z1803,Z1803⟩,⟨Z2642,(R (R Z5863 u56 56) u120 120),Z2642,Z2642⟩,⟨Z3566,(R Z7446 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R Z940 u3 3),(R Z4911 u84 84),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u71 Z2021 71),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2790 62),Z6896,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3789,(R Z7592 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3860,Z7636,(R u1 Z17 1)⟩,⟨(R Z1044 u29 29),(R Z4939 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R (R Z5595 u56 56) u100 100) u120 120),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z2866,Z6955,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4179 u56 56) u84 84) u120 120),Z7823,(R u7 Z308 7)⟩,⟨(R Z1205 u56 56),(R (R Z5051 u56 56) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2300,(R Z5723 u107 107),Z2300,Z2300⟩,⟨Z3120,Z7091,Z3120,Z3120⟩⟩,⟨⟨(R (R Z518 u3 3) u27 27),Z4651,(R (R Z518 u3 3) u27 27),(R (R Z518 u3 3) u27 27)⟩,⟨Z1640,(R Z5181 u84 84),Z1640,Z1640⟩,⟨Z2497,(R Z5803 u107 107),Z2497,Z2497⟩,⟨Z3415,Z7243,Z3415,Z3415⟩⟩,⟨⟨Z794,(R (R Z4845 u76 76) u100 100),Z794,Z794⟩,⟨Z1899,(R (R Z5307 u56 56) u120 120),Z1899,Z1899⟩,⟨Z2668,Z6150,Z2668,Z2668⟩,⟨Z3651,Z7496,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3882,Z7698,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1089,(R Z4991 u100 100),Z1089,Z1089⟩,⟨Z2159,(R (R Z5644 u56 56) u120 120),Z2159,Z2159⟩,⟨(R u57 Z2943 57),Z6986,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z334,(R Z4274 u90 90),Z7851,Z334⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5075 u84 84) u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2362 62),Z5742,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R Z3232 u64 64),(R Z7135 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u77 Z632 77),(R (R Z4735 u76 76) u90 90),(R u77 Z632 77),(R u77 Z632 77)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5206 u90 90),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u121 Z2541 121),Z5823,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3470,Z7278,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1950 u34 34),(R Z5363 u90 90),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6395,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3712,Z7521,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),(R Z4010 u76 76),(R Z7734 u28 28),(R u4 Z161 4)⟩,⟨(R Z1123 u94 94),(R Z5012 u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2212,(R (R Z5676 u100 100) u107 107),Z2212,Z2212⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7021,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4502 u56 56) u100 100) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5134 u84 84) u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2418,Z5761,Z2418,Z2418⟩,⟨(R u126 Z3302 126),Z7167,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z689,(R (R Z4762 u76 76) u84 84),Z689,Z689⟩,⟨(R (R u98 Z1762 98) u100 100),Z5264,(R (R u98 Z1762 98) u100 100),(R (R u98 Z1762 98) u100 100)⟩,⟨(R u98 Z2602 98),Z5846,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3527,Z7416,Z3527,Z3527⟩⟩,⟨⟨Z887,(R Z4893 u76 76),Z887,Z887⟩,⟨(R u7 Z1992 7),(R Z5380 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2761,Z6695,Z2761,Z2761⟩,⟨Z3759,Z7561,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z287,Z4095,(R Z7762 u28 28),Z287⟩,⟨(R u71 Z1158 71),Z5029,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2256,(R (R (R Z5702 u56 56) u100 100) u120 120),Z2256,Z2256⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7051,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z456,(R Z4590 u107 107),Z456,Z456⟩,⟨Z1589,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1589,Z1589⟩,⟨Z2459,Z5784,Z2459,Z2459⟩,⟨Z3353,Z7204,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4792 u76 76) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5283 u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2646,(R (R Z5869 u56 56) u120 120),Z2646,Z2646⟩,⟨Z3609,(R Z7450 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u91 Z954 91),(R Z4917 u84 84),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2030,(R Z5399 u90 90),Z2030,Z2030⟩,⟨(R u126 Z2807 126),Z6900,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3803,(R Z7596 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R Z7647 u28 28),(R u65 Z22 65)⟩,⟨(R u93 Z1054 93),(R Z4945 u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u57 Z2095 57),Z5607,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2873 u120 120),Z6964,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4206 u100 100),Z7827,(R u7 (R Z317 u3 3) 7)⟩,⟨Z1222,Z5056,Z1222,Z1222⟩,⟨(R Z2320 u13 13),Z5728,(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7100,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u4 Z548 4),Z4671,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1650,(R (R (R Z5187 u56 56) u84 84) u120 120),Z1650,Z1650⟩,⟨(R Z2501 u110 110),(R Z5810 u107 107),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3425,(R Z7250 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z804,(R (R (R Z4856 u56 56) u76 76) u120 120),Z804,Z804⟩,⟨Z1909,(R (R Z5311 u56 56) u120 120),Z1909,Z1909⟩,⟨Z2675,Z6162,Z2675,Z2675⟩,⟨Z3665,(R Z7502 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,Z7713,(R u65 Z66 65)⟩,⟨(R Z1101 u30 30),(R Z4998 u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u98 Z2164 98),(R Z5653 u100 100),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u57 Z2947 57),(R Z6994 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4286 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1375 91),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u62 Z2368 62),Z5748,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3247,Z7144,Z3247,Z3247⟩⟩,⟨⟨(R u93 (R u77 Z644 77) 93),(R Z4745 u76 76),(R u93 (R u77 Z644 77) 93),(R u93 (R u77 Z644 77) 93)⟩,⟨(R u65 Z1703 65),Z5241,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),Z5828,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3491,Z7287,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u98 Z1957 98),(R Z5367 u90 90),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2719,(R Z6411 u28 28),Z2719,Z2719⟩,⟨Z3719,(R Z7529 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),(R Z4030 u76 76),(R Z7739 u28 28),(R u4 (R Z165 u3 3) 4)⟩,⟨(R Z1128 u94 94),Z5016,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2244,(R Z5680 u100 100),Z2244,Z2244⟩,⟨Z3018,Z7026,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z395 1),(R Z4519 u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1562,(R Z5138 u84 84),Z1562,Z1562⟩,⟨Z2430,(R (R Z5765 u56 56) u120 120),Z2430,Z2430⟩,⟨Z3317,Z7188,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z713 7),(R Z4771 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1770,(R Z5268 u107 107),Z1770,Z1770⟩,⟨Z2619,(R (R Z5850 u56 56) u120 120),Z2619,Z2619⟩,⟨Z3533,Z7421,Z3533,Z3533⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4901 u56 56) u76 76) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),(R (R Z5384 u90 90) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2769 u125 125),Z6887,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3764,(R Z7568 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z291,(R (R Z4127 u84 84) u90 90),(R Z7768 u28 28),Z291⟩,⟨(R u71 Z1167 71),Z5034,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2260,(R (R (R Z5706 u56 56) u100 100) u120 120),Z2260,Z2260⟩,⟨(R (R Z3094 u28 28) u64 64),Z7071,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z473,(R Z4607 u107 107),Z473,Z473⟩,⟨(R u93 Z1594 93),(R (R Z5158 u84 84) u107 107),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2472,Z5788,Z2472,Z2472⟩,⟨Z3372,Z7211,Z3372,Z3372⟩⟩,⟨⟨Z761,(R (R Z4797 u76 76) u90 90),Z761,Z761⟩,⟨(R u4 Z1825 4),Z5288,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2652,Z5939,Z2652,Z2652⟩,⟨Z3613,Z7470,Z3613,Z3613⟩⟩,⟨⟨(R Z966 u84 84),Z4924,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2041,(R (R (R Z5405 u56 56) u90 90) u120 120),Z2041,Z2041⟩,⟨(R Z2821 u120 120),Z6911,(R Z2821 u120 120),(R Z2821 u120 120)⟩,⟨Z3809,Z7614,Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,Z7625,(R u1 Z6 1)⟩,⟨Z977,Z4929,Z977,Z977⟩,⟨(R Z2055 u56 56),(R (R (R Z5412 u56 56) u90 90) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2842,Z6940,Z2842,Z2842⟩⟩,⟨⟨(R Z296 u69 69),(R Z4151 u84 84),Z7789,(R Z296 u69 69)⟩,⟨(R u71 Z1175 71),Z5040,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2289 u100 100) u107 107),Z5712,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3107,Z7080,Z3107,Z3107⟩⟩,⟨⟨(R Z491 u90 90),Z4623,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5167 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2480 u64 64),(R Z5794 u107 107),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3382,Z7220,Z3382,Z3382⟩⟩,⟨⟨Z776,(R Z4833 u76 76),Z776,Z776⟩,⟨(R u4 Z1838 4),(R (R Z5295 u56 56) u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2660,Z6083,Z2660,Z2660⟩,⟨Z3619,Z7481,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,Z7673,(R u65 Z31 65)⟩,⟨(R u93 Z1067 93),(R Z4951 u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u121 Z2119 121),Z5632,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2935 57),(R Z6972 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4219 u107 107),Z7834,(R u71 Z327 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5065 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u77 Z2339 77),Z5734,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7122,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z559,(R (R Z4710 u56 56) u120 120),Z559,Z559⟩,⟨(R Z1656 u94 94),(R (R Z5196 u90 90) u100 100),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2507,(R (R (R Z5815 u56 56) u107 107) u120 120),Z2507,Z2507⟩,⟨Z3451,Z7258,Z3451,Z3451⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4865 u56 56) u76 76) u120 120),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1921 u69 69),(R Z5351 u90 90),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2686,Z6331,Z2686,Z2686⟩,⟨Z3689,Z7513,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z3974 u76 76),Z7724,(R u98 (R u65 Z71 65) 98)⟩,⟨Z1108,Z5005,Z1108,Z1108⟩,⟨Z2194,(R (R (R Z5660 u56 56) u100 100) u120 120),Z2194,Z2194⟩,⟨(R u121 Z2955 121),(R Z6999 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4459 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1387 91),(R (R Z5087 u84 84) u90 90),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2407,(R Z5753 u107 107),Z2407,Z2407⟩,⟨(R Z3259 u125 125),Z7156,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R (R Z675 u13 13) u30 30),(R Z4750 u76 76),(R (R Z675 u13 13) u30 30),(R (R Z675 u13 13) u30 30)⟩,⟨(R u98 Z1755 98),(R Z5254 u100 100),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2582,(R (R Z5835 u56 56) u120 120),Z2582,Z2582⟩,⟨Z3503,(R Z7401 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z873,(R Z4885 u76 76),Z873,Z873⟩,⟨(R Z1974 u110 110),(R Z5372 u90 90),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2743,(R Z6551 u28 28),Z2743,Z2743⟩,⟨Z3735,Z7548,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z247,(R Z4047 u76 76),(R Z7753 u28 28),Z247⟩,⟨(R u7 Z1139 7),(R Z5022 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2249,(R (R (R Z5690 u56 56) u100 100) u120 120),Z2249,Z2249⟩,⟨(R u57 Z3030 57),Z7036,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z4542 u56 56) u120 120),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R (R Z1579 u27 27) u29 29),(R (R (R Z5145 u56 56) u84 84) u120 120),(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,⟨(R Z2448 u107 107),(R (R Z5771 u56 56) u120 120),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3323,Z7195,Z3323,Z3323⟩⟩,⟨⟨(R u77 (R u71 Z733 71) 77),(R Z4777 u76 76),(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨(R Z1788 u3 3),(R (R Z5274 u56 56) u120 120),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2634,Z5858,Z2634,Z2634⟩,⟨Z3550,Z7437,Z3550,Z3550⟩⟩,⟨⟨Z918,(R Z4908 u84 84),Z918,Z918⟩,⟨(R u71 Z2016 71),(R (R Z5389 u90 90) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2780 62),Z6892,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3782,(R Z7588 u28 28),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,Z7630,(R u1 Z14 1)⟩,⟨(R u4 Z986 4),Z4933,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2078 u100 100),(R (R (R Z5416 u56 56) u90 90) u120 120),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2863,Z6948,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z304 7),(R Z4163 u84 84),Z7820,(R u7 Z304 7)⟩,⟨Z1193,Z5046,Z1193,Z1193⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z5716,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3117,(R Z7085 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z500,(R (R Z4639 u56 56) u120 120),Z500,Z500⟩,⟨Z1637,(R Z5176 u84 84),Z1637,Z1637⟩,⟨Z2488,(R (R (R Z5799 u56 56) u107 107) u120 120),Z2488,Z2488⟩,⟨Z3388,(R Z7238 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z783,(R (R (R Z4840 u76 76) u100 100) u107 107),Z783,Z783⟩,⟨Z1893,Z5301,Z1893,Z1893⟩,⟨Z2664,Z6134,Z2664,Z2664⟩,⟨Z3645,Z7490,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,Z3879,(R Z7693 u28 28),Z35⟩,⟨Z1079,Z4987,Z1079,Z1079⟩,⟨Z2136,Z5637,Z2136,Z2136⟩,⟨(R u57 Z2940 57),Z6979,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4243 u56 56) u120 120),Z7846,(R u71 Z331 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5070 u56 56) u84 84) u120 120),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2356 62),Z5738,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z7130 u28 28),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u93 (R u77 Z628 77) 93),(R (R Z4727 u56 56) u120 120),(R u93 (R u77 Z628 77) 93),(R u93 (R u77 Z628 77) 93)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5201 u90 90),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u57 Z2518 57),(R (R Z5820 u56 56) u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3456,Z7274,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4869 u76 76) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1928,(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),Z1928,Z1928⟩,⟨Z2694,Z6366,Z2694,Z2694⟩,⟨Z3707,Z7518,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z3998 u76 76),Z7729,(R u4 Z155 4)⟩,⟨Z1115,(R (R Z5009 u56 56) u120 120),Z1115,Z1115⟩,⟨Z2207,(R (R Z5672 u100 100) u107 107),Z2207,Z2207⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7018,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4483 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R (R Z5127 u84 84) u100 100),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨Z2413,(R (R (R Z5758 u56 56) u107 107) u120 120),Z2413,Z2413⟩,⟨(R u126 Z3291 126),Z7164,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u77 Z679 77),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u77 Z679 77),(R u77 Z679 77)⟩,⟨(R (R u98 Z1759 98) u100 100),Z5260,(R (R u98 Z1759 98) u100 100),(R (R u98 Z1759 98) u100 100)⟩,⟨(R u98 Z2589 98),Z5842,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3519,Z7409,Z3519,Z3519⟩⟩,⟨⟨Z882,(R Z4889 u76 76),Z882,Z882⟩,⟨(R u7 Z1986 7),(R Z5376 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2755,Z6674,Z2755,Z2755⟩,⟨Z3756,Z7555,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z270,Z4082,(R Z7759 u28 28),Z270⟩,⟨(R u7 Z1146 7),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2253,(R (R (R Z5695 u56 56) u100 100) u120 120),Z2253,Z2253⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7046,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z446,Z4567,Z446,Z446⟩,⟨(R u93 Z1583 93),(R Z5150 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2452 u107 107),Z5778,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3341,Z7200,Z3341,Z3341⟩⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R Z4783 u76 76),(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5279 u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2643,(R (R Z5866 u56 56) u120 120),Z2643,Z2643⟩,⟨Z3568,(R Z7447 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R (R Z941 u3 3) u27 27),(R Z4914 u84 84),(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,⟨(R u71 Z2022 71),(R Z5395 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2792 62),Z6897,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3795,(R Z7593 u28 28),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3861,Z7639,(R (R u1 Z18 1) u3 3)⟩,⟨Z1046,(R Z4941 u90 90),Z1046,Z1046⟩,⟨Z2083,Z5598,Z2083,Z2083⟩,⟨Z2868,Z6957,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z314 7),(R Z4182 u84 84),Z7824,(R u7 Z314 7)⟩,⟨(R Z1207 u56 56),Z5053,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2316,(R Z5724 u107 107),Z2316,Z2316⟩,⟨Z3121,Z7093,Z3121,Z3121⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R (R Z4662 u56 56) u120 120),(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨Z1641,(R Z5182 u84 84),Z1641,Z1641⟩,⟨Z2498,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2498,Z2498⟩,⟨Z3417,Z7244,Z3417,Z3417⟩⟩,⟨⟨Z798,(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),Z798,Z798⟩,⟨Z1900,Z5308,Z1900,Z1900⟩,⟨Z2669,Z6151,Z2669,Z2669⟩,⟨Z3656,Z7497,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,Z7702,(R u1 Z40 1)⟩,⟨(R Z1097 u30 30),(R Z4994 u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2160 u34 34),(R (R Z5647 u56 56) u120 120),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u57 Z2944 57),Z6988,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4275 u90 90),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u91 Z1372 91),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u62 Z2364 62),(R (R Z5744 u56 56) u120 120),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R Z3233 u64 64),Z7138,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u93 (R u77 Z635 77) 93),(R Z4741 u76 76),(R u93 (R u77 Z635 77) 93),(R u93 (R u77 Z635 77) 93)⟩,⟨(R u65 Z1698 65),(R Z5207 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),Z5824,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3471,Z7283,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4874 u76 76) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 Z1951 98),(R (R Z5364 u90 90) u107 107),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6398,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3713,(R Z7524 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R (R Z4014 u76 76) u107 107),(R Z7735 u28 28),(R u4 (R Z162 u3 3) 4)⟩,⟨(R Z1124 u94 94),Z5013,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2213,(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),Z2213,Z2213⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7023,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z386 u68 68),(R (R (R Z4503 u56 56) u100 100) u120 120),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u93 (R u77 Z1487 77) 93),(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),(R u93 (R u77 Z1487 77) 93),(R u93 (R u77 Z1487 77) 93)⟩,⟨Z2420,Z5762,Z2420,Z2420⟩,⟨(R u126 Z3303 126),Z7168,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u98 Z1763 98),(R (R Z5265 u56 56) u120 120),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R u98 Z2605 98),(R (R Z5847 u56 56) u120 120),(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3528,Z7418,Z3528,Z3528⟩⟩,⟨⟨Z897,(R (R (R Z4895 u56 56) u76 76) u120 120),Z897,Z897⟩,⟨(R u7 Z1993 7),(R Z5381 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2764,Z6702,Z2764,Z2764⟩,⟨Z3760,Z7562,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z288,Z4099,(R Z7763 u28 28),Z288⟩,⟨(R u71 Z1161 71),Z5030,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2257,(R Z5703 u100 100),Z2257,Z2257⟩,⟨Z3071,Z7052,Z3071,Z3071⟩⟩,⟨⟨Z457,(R Z4594 u107 107),Z457,Z457⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5155 u84 84),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨Z2461,Z5785,Z2461,Z2461⟩,⟨Z3355,(R Z7205 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4793 u76 76) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1817 u107 107),(R Z5284 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2647,(R (R Z5870 u56 56) u120 120),Z2647,Z2647⟩,⟨Z3610,(R Z7451 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z956,(R (R (R Z4918 u56 56) u84 84) u120 120),Z956,Z956⟩,⟨Z2031,(R (R (R Z5400 u56 56) u90 90) u120 120),Z2031,Z2031⟩,⟨(R u126 Z2815 126),Z6905,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3805,Z7598,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R Z7648 u28 28),(R u65 Z23 65)⟩,⟨Z1056,(R Z4946 u90 90),Z1056,Z1056⟩,⟨(R u57 Z2097 57),Z5609,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2874 u120 120),Z6965,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4207 u100 100),Z7828,(R u71 Z319 71)⟩,⟨(R Z1229 u84 84),(R Z5060 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2321 u13 13),(R (R Z5729 u56 56) u120 120),(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7102,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4682 u56 56) u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1651,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1651,Z1651⟩,⟨(R Z2502 u110 110),(R (R (R Z5811 u56 56) u107 107) u120 120),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3427,(R Z7252 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z805 u76 76),(R Z4858 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1911,Z5312,Z1911,Z1911⟩,⟨Z2676,Z6166,Z2676,Z2676⟩,⟨Z3670,Z7505,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3895 u76 76),Z7714,(R u65 Z67 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z4999 u56 56) u100 100) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2166,(R (R Z5654 u100 100) u107 107),Z2166,Z2166⟩,⟨(R u57 Z2948 57),(R Z6995 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4291 u90 90),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u91 Z1376 91),(R (R Z5081 u84 84) u90 90),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2401,Z5749,Z2401,Z2401⟩,⟨Z3254,Z7152,Z3254,Z3254⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),(R Z4746 u76 76),(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨(R u65 Z1704 65),(R (R Z5244 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2550 121),(R (R Z5829 u56 56) u120 120),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3495,Z7288,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z853 65),(R Z4881 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u98 Z1962 98),(R Z5368 u90 90),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2722,Z6422,Z2722,Z2722⟩,⟨Z3722,(R Z7530 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),(R (R (R Z4038 u56 56) u76 76) u120 120),(R Z7749 u28 28),(R u4 (R Z166 u3 3) 4)⟩,⟨Z1129,Z5017,Z1129,Z1129⟩,⟨Z2245,(R Z5681 u100 100),Z2245,Z2245⟩,⟨(R u57 Z3019 57),Z7027,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4523,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1563,(R Z5141 u84 84),Z1563,Z1563⟩,⟨Z2431,Z5766,Z2431,Z2431⟩,⟨Z3318,Z7189,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4772 u76 76) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1771,Z5269,Z1771,Z1771⟩,⟨Z2620,(R (R Z5851 u56 56) u120 120),Z2620,Z2620⟩,⟨Z3534,(R Z7424 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z4902 u56 56) u76 76) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2007 71),(R (R Z5385 u90 90) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2770 u125 125),Z6888,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3775,(R Z7578 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z292,(R Z4138 u84 84),Z7777,Z292⟩,⟨(R u71 Z1169 71),Z5036,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2261,(R Z5708 u107 107),Z2261,Z2261⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7072 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z484,(R (R (R Z4610 u56 56) u107 107) u120 120),Z484,Z484⟩,⟨(R u91 Z1597 91),(R (R Z5161 u84 84) u107 107),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2475 u64 64),(R Z5789 u107 107),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3373,Z7212,Z3373,Z3373⟩⟩,⟨⟨Z770,(R (R Z4798 u76 76) u90 90),Z770,Z770⟩,⟨(R u4 Z1827 4),(R (R Z5289 u56 56) u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2655,Z6029,Z2655,Z2655⟩,⟨Z3614,Z7471,Z3614,Z3614⟩⟩,⟨⟨Z971,(R Z4925 u100 100),Z971,Z971⟩,⟨Z2045,(R Z5406 u90 90),Z2045,Z2045⟩,⟨Z2825,Z6912,Z2825,Z2825⟩,⟨Z3818,Z7615,Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,Z7626,(R u1 Z7 1)⟩,⟨(R u4 Z980 4),Z4930,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2058,(R Z5413 u90 90),Z2058,Z2058⟩,⟨(R Z2848 u56 56),Z6944,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4154 u84 84) u107 107),Z7792,(R Z297 u69 69)⟩,⟨Z1182,Z5041,Z1182,Z1182⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z5713,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3114,Z7081,Z3114,Z3114⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4627,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5169 u56 56) u84 84) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2485,(R Z5795 u107 107),Z2485,Z2485⟩,⟨Z3384,Z7222,Z3384,Z3384⟩⟩,⟨⟨Z777,(R Z4834 u76 76),Z777,Z777⟩,⟨(R Z1839 u34 34),Z5297,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2661,Z6114,Z2661,Z2661⟩,⟨Z3620,Z7483,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R Z7690 u28 28),(R u65 Z32 65)⟩,⟨(R Z1072 u69 69),(R Z4982 u107 107),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u121 Z2126 121),Z5633,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2936 57),Z6975,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4223,Z7838,(R u71 Z328 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5066 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5735 u56 56) u120 120),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R u126 Z3200 126),Z7123,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4711 u56 56) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1658 u94 94),(R Z5197 u90 90),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u57 Z2509 57),(R Z5816 u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3452,Z7260,Z3452,Z3452⟩⟩,⟨⟨(R Z810 u76 76),(R Z4866 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1922 u69 69),(R (R (R Z5354 u90 90) u100 100) u107 107),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R Z2689 u56 56),Z6335,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3690,Z7515,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3978 u76 76) u84 84),Z7725,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1109,Z5006,Z1109,Z1109⟩,⟨Z2196,(R Z5665 u100 100),Z2196,Z2196⟩,⟨(R u121 Z2956 121),Z7003,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4467,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z5120 u84 84),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2408,(R Z5754 u107 107),Z2408,Z2408⟩,⟨(R Z3260 u125 125),Z7158,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R (R Z676 u13 13) u30 30),(R (R Z4751 u76 76) u84 84),(R (R Z676 u13 13) u30 30),(R (R Z676 u13 13) u30 30)⟩,⟨(R u98 Z1756 98),(R (R (R Z5255 u56 56) u100 100) u120 120),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R Z2584 u34 34),(R (R Z5836 u56 56) u120 120),(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3505,Z7404,Z3505,Z3505⟩⟩,⟨⟨Z875,(R (R (R Z4886 u56 56) u76 76) u120 120),Z875,Z875⟩,⟨Z1977,(R (R Z5373 u90 90) u107 107),Z1977,Z1977⟩,⟨Z2744,Z6594,Z2744,Z2744⟩,⟨Z3737,Z7549,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z267,Z4055,(R Z7754 u28 28),Z267⟩,⟨(R u7 Z1141 7),(R Z5023 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2250,(R Z5691 u100 100),Z2250,Z2250⟩,⟨(R u57 Z3032 57),Z7038,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4543 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z5146 u84 84),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R Z2449 u107 107),Z5772,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3326,Z7197,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z736 71),(R Z4780 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1790 u3 3),Z5275,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2637,(R (R Z5860 u56 56) u120 120),Z2637,Z2637⟩,⟨Z3551,Z7440,Z3551,Z3551⟩⟩,⟨⟨Z921,(R (R Z4909 u84 84) u100 100),Z921,Z921⟩,⟨(R u71 Z2018 71),(R Z5391 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2781 62),Z6894,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3783,(R Z7590 u28 28),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,Z7632,(R u1 Z15 1)⟩,⟨(R u4 Z989 4),(R (R Z4934 u56 56) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5417 u90 90),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z2864,Z6952,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z305 7),(R Z4170 u84 84),Z7821,(R u7 Z305 7)⟩,⟨Z1196,Z5047,Z1196,Z1196⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5721 u107 107),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3118,Z7088,Z3118,Z3118⟩⟩,⟨⟨(R (R Z514 u3 3) u27 27),Z4646,(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨Z1638,(R Z5178 u84 84),Z1638,Z1638⟩,⟨Z2489,(R Z5800 u107 107),Z2489,Z2489⟩,⟨Z3390,Z7239,Z3390,Z3390⟩⟩,⟨⟨Z787,(R (R Z4841 u76 76) u100 100),Z787,Z787⟩,⟨Z1894,Z5302,Z1894,Z1894⟩,⟨Z2665,Z6146,Z2665,Z2665⟩,⟨Z3647,(R Z7491 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3880,(R Z7695 u28 28),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1082,(R (R Z4988 u56 56) u120 120),Z1082,Z1082⟩,⟨Z2149,(R (R Z5640 u56 56) u120 120),Z2149,Z2149⟩,⟨(R u57 Z2941 57),Z6980,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4266 u90 90) u100 100),Z7848,(R u71 Z332 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5071 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2358 62),Z5739,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3211,(R Z7132 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u77 Z629 77),(R (R Z4733 u76 76) u84 84),(R u77 Z629 77),(R u77 Z629 77)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5204 u90 90),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u121 Z2535 121),Z5821,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3458,Z7275,Z3458,Z3458⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4870 u76 76) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1945 u34 34),(R (R Z5361 u90 90) u100 100),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R (R Z2713 u100 100) u120 120),Z6390,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3708,Z7519,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),(R (R Z4002 u76 76) u100 100),Z7730,(R u4 Z159 4)⟩,⟨Z1118,Z5010,Z1118,Z1118⟩,⟨Z2209,(R (R Z5673 u100 100) u107 107),Z2209,Z2209⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7019,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4486 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R (R Z5128 u84 84) u100 100),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2415,(R Z5759 u107 107),Z2415,Z2415⟩,⟨(R u126 Z3293 126),Z7165,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u77 Z680 77),(R (R Z4758 u76 76) u84 84),(R u77 Z680 77),(R u77 Z680 77)⟩,⟨(R (R u98 Z1760 98) u100 100),Z5261,(R (R u98 Z1760 98) u100 100),(R (R u98 Z1760 98) u100 100)⟩,⟨(R u98 Z2596 98),Z5843,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3521,Z7412,Z3521,Z3521⟩⟩,⟨⟨Z884,(R (R (R Z4891 u56 56) u76 76) u120 120),Z884,Z884⟩,⟨(R u7 Z1987 7),(R Z5378 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2757,Z6675,Z2757,Z2757⟩,⟨Z3757,Z7557,Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z284,Z4083,(R Z7760 u28 28),Z284⟩,⟨(R u7 Z1148 7),(R Z5027 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2254,(R Z5697 u100 100),Z2254,Z2254⟩,⟨(R u121 Z3055 121),Z7048,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z452,(R (R Z4579 u56 56) u120 120),Z452,Z452⟩,⟨(R u91 Z1586 91),(R Z5151 u84 84),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2453 u107 107),(R (R Z5780 u56 56) u120 120),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3351,Z7201,Z3351,Z3351⟩⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R (R Z4788 u76 76) u90 90),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨(R Z1814 u100 100),(R Z5281 u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2644,(R (R Z5867 u56 56) u120 120),Z2644,Z2644⟩,⟨Z3569,(R Z7448 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R (R Z942 u3 3) u27 27),(R Z4915 u84 84),(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨(R u71 Z2023 71),(R Z5396 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2803 126),Z6898,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3799,(R Z7594 u28 28),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,Z7641,(R u65 Z19 65)⟩,⟨(R Z1047 u29 29),(R Z4942 u90 90),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u57 Z2086 57),Z5600,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2869,Z6959,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z315 7),(R Z4186 u84 84),Z7825,(R u7 Z315 7)⟩,⟨(R Z1208 u56 56),(R (R Z5054 u56 56) u120 120),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R Z2318 u13 13),Z5725,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3123,Z7096,Z3123,Z3123⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4663 u56 56) u120 120),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1642,(R Z5183 u84 84),Z1642,Z1642⟩,⟨Z2499,(R Z5806 u107 107),Z2499,Z2499⟩,⟨Z3422,Z7245,Z3422,Z3422⟩⟩,⟨⟨Z799,(R (R Z4847 u76 76) u100 100),Z799,Z799⟩,⟨Z1903,Z5309,Z1903,Z1903⟩,⟨Z2670,Z6154,Z2670,Z2670⟩,⟨Z3661,Z7499,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3884,Z7703,(R u1 Z41 1)⟩,⟨(R Z1098 u30 30),(R Z4995 u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2161 u34 34),(R (R Z5650 u56 56) u120 120),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u57 Z2945 57),Z6989,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4279 u90 90) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1373 91),(R (R Z5077 u84 84) u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u62 Z2365 62),Z5745,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R Z3234 u64 64),Z7140,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u93 (R u77 Z637 77) 93),(R (R Z4742 u76 76) u107 107),(R u93 (R u77 Z637 77) 93),(R u93 (R u77 Z637 77) 93)⟩,⟨(R u65 Z1700 65),Z5236,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2544 121),(R (R Z5825 u56 56) u120 120),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3472,Z7284,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4875 u76 76) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1954,(R Z5365 u90 90),Z1954,Z1954⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6409 u28 28),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3715,(R Z7526 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R Z4022 u76 76),(R Z7736 u28 28),(R u4 (R Z163 u3 3) 4)⟩,⟨(R Z1126 u94 94),Z5014,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2242,(R (R Z5678 u100 100) u107 107),Z2242,Z2242⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7024,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z387,(R Z4506 u100 100),Z387,Z387⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R Z5136 u84 84) u100 100),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2425,Z5763,Z2425,Z2425⟩,⟨(R u126 Z3306 126),Z7169,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z705,(R (R Z4766 u76 76) u84 84),Z705,Z705⟩,⟨(R (R u98 Z1764 98) u100 100),Z5266,(R (R u98 Z1764 98) u100 100),(R (R u98 Z1764 98) u100 100)⟩,⟨Z2608,Z5848,Z2608,Z2608⟩,⟨Z3530,Z7419,Z3530,Z3530⟩⟩,⟨⟨Z909,(R (R (R Z4898 u56 56) u76 76) u120 120),Z909,Z909⟩,⟨(R u7 Z1995 7),(R (R Z5382 u90 90) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2766 u125 125),Z6884,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3762,Z7564,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z289,(R (R Z4111 u56 56) u120 120),(R Z7764 u28 28),Z289⟩,⟨(R u71 Z1163 71),Z5032,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2258,(R Z5704 u100 100),Z2258,Z2258⟩,⟨(R Z3092 u64 64),Z7068,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z459,(R Z4595 u107 107),Z459,Z459⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z5156 u84 84),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨Z2463,(R (R Z5786 u56 56) u120 120),Z2463,Z2463⟩,⟨Z3357,Z7208,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4794 u76 76) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1823,Z5286,Z1823,Z1823⟩,⟨Z2648,Z5871,Z2648,Z2648⟩,⟨Z3611,Z7454,Z3611,Z3611⟩⟩,⟨⟨(R u91 Z958 91),(R Z4919 u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2032,(R Z5401 u90 90),Z2032,Z2032⟩,⟨(R u126 Z2816 126),(R Z6907 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3806,Z7612,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R Z7649 u28 28),(R u65 Z25 65)⟩,⟨(R u93 Z1058 93),(R Z4947 u90 90),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u57 Z2099 57),(R (R Z5614 u56 56) u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2875 u120 120),Z6969,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4211,Z7830,(R u71 Z320 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5061 u84 84) u100 100),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2332,Z5730,Z2332,Z2332⟩,⟨(R u62 Z3181 62),Z7103,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z553,(R (R Z4683 u56 56) u120 120),Z553,Z553⟩,⟨Z1652,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1652,Z1652⟩,⟨(R Z2503 u110 110),(R Z5812 u107 107),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3428,(R Z7253 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z806 u76 76),(R Z4861 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1914,(R Z5341 u90 90),Z1914,Z1914⟩,⟨Z2680,Z6206,Z2680,Z2680⟩,⟨Z3672,Z7508,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z3903 u84 84),Z7715,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1103,Z5002,Z1103,Z1103⟩,⟨(R u98 Z2171 98),(R Z5656 u100 100),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u121 Z2949 121),(R Z6996 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u91 Z1377 91),(R (R Z5082 u84 84) u90 90),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2402,(R (R Z5750 u56 56) u120 120),Z2402,Z2402⟩,⟨Z3256,Z7153,Z3256,Z3256⟩⟩,⟨⟨Z652,(R Z4747 u76 76),Z652,Z652⟩,⟨(R u98 Z1743 98),(R Z5247 u100 100),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R u121 Z2551 121),(R (R Z5832 u56 56) u120 120),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3498,Z7290,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z856 65),(R Z4882 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u98 Z1963 98),(R Z5369 u90 90),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2735,Z6442,Z2735,Z2735⟩,⟨Z3725,Z7532,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4039 u56 56) u76 76) u120 120),(R Z7750 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5018 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2246,(R (R (R Z5684 u56 56) u100 100) u120 120),Z2246,Z2246⟩,⟨(R u57 Z3020 57),Z7031,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4527,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1574 u27 27) u29 29),(R Z5142 u84 84),(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨Z2435,Z5767,Z2435,Z2435⟩,⟨Z3319,Z7191,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z722 7),(R Z4773 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1773,Z5271,Z1773,Z1773⟩,⟨Z2623,Z5852,Z2623,Z2623⟩,⟨Z3545,Z7427,Z3545,Z3545⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4903 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2010 71),(R (R Z5386 u90 90) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2771 u125 125),Z6889,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3776,Z7581,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z293,(R (R Z4142 u84 84) u100 100),Z7778,Z293⟩,⟨(R u71 Z1171 71),Z5037,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2262,Z5709,Z2262,Z2262⟩,⟨Z3104,Z7075,Z3104,Z3104⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4611 u56 56) u107 107) u120 120),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1598 91),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2477 u64 64),(R Z5790 u107 107),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3375,Z7213,Z3375,Z3375⟩⟩,⟨⟨Z771,(R Z4828 u76 76),Z771,Z771⟩,⟨(R u4 Z1828 4),Z5290,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2657,Z6030,Z2657,Z2657⟩,⟨Z3615,Z7472,Z3615,Z3615⟩⟩,⟨⟨(R u4 Z973 4),Z4926,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2052,(R Z5407 u90 90),Z2052,Z2052⟩,⟨Z2836,Z6913,Z2836,Z2836⟩,⟨Z3821,Z7616,Z3821,Z3821⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37994 ok37994)
