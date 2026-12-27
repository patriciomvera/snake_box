import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s32129 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3441021) (lf 828743704692031500) (lf 155653)) (node (lf 11476983971) (lf 1144000075715018776) (lf 11476983971) (lf 11476983971)) (node (lf 113813212455107) (lf 8043645201829859950636) (lf 113813212455107) (lf 113813212455107)) (node (lf 1007715) (lf 9150612001129799385178) (lf 1007715) (lf 1007715))) (node (node (lf 614411) (lf 1144000075715018763) (lf 828750302298767380) (lf 614411)) (node (lf 3288719403) (lf 10469408796) (lf 3288719403) (lf 3288719403)) (node (lf 12765696389844703002698) (lf 112155823800372) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2056411) (lf 1103472078591655956) (lf 2056411) (lf 2056411))) (node (node (lf 10403094675) (lf 5771788299) (lf 108861718052886) (lf 10403094675)) (node (lf 1414197357163397146) (lf 9371954881531346681884) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 1859683) (lf 9150566947541339553850) (lf 1859683) (lf 1859683)) (node (lf 3277079) (lf 1130514568150859812) (lf 3277079) (lf 3277079))) (node (node (lf 103914654638235) (lf 125351037141003) (lf 118759605190694) (lf 103914654638235)) (node (lf 14161600707) (lf 136352864600136) (lf 14161600707) (lf 14161600707)) (node (lf 7047258185) (lf 8265123241897275113548) (lf 7047258185) (lf 7047258185)) (node (lf 3490125) (lf 81372987424776) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1335435) (lf 196619) (lf 84671790792716) (lf 1335435)) (node (lf 125355869642884) (lf 94561490010136) (lf 125355869642884) (lf 125355869642884)) (node (lf 112713566560397) (lf 1026915279752036396) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056419) (lf 9372063007504822370404) (lf 2056419) (lf 2056419))) (node (node (lf 112711552835717) (lf 1106006) (lf 828759098391920660) (lf 112711552835717)) (node (lf 1450033) (lf 7379472334386467536924) (lf 1450033) (lf 1450033)) (node (lf 14832853197) (lf 139646433132596) (lf 14832853197) (lf 14832853197)) (node (lf 1941693) (lf 720658412006014998) (lf 1941693) (lf 1941693))) (node (node (lf 46732801187861) (lf 864793392365174842) (lf 972865490777276442) (lf 46732801187861)) (node (lf 12953542831) (lf 125355869110316) (lf 12953542831) (lf 12953542831)) (node (lf 107598678076773038304280644) (lf 105560230494272) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277089) (lf 16845717546) (lf 3277089) (lf 3277089))) (node (node (lf 8117414157133615890572) (lf 136347495612423) (lf 12349472816) (lf 8117414157133615890572)) (node (lf 1026932878649893058) (lf 16643981396) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 109412288176133265261412394) (lf 123151745466452) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3162463) (lf 7231844327605877866504) (lf 3162463) (lf 3162463)))) (node (node (node (lf 10000343173) (lf 9328820248) (lf 7453250294686092181516) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 981890277923356696) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198023) (lf 8412724198492798189612) (lf 13893198023) (lf 13893198023)) (node (lf 8121147479) (lf 1130500272620437512) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302673) (lf 16644104312) (lf 122055723565076) (lf 1302673)) (node (lf 3557187603) (lf 7527109337371195686940) (lf 3557187603) (lf 3557187603)) (node (lf 123710025195727) (lf 1117015860944044084) (lf 123710025195727) (lf 123710025195727)) (node (lf 17249067201) (lf 1130491477735243802) (lf 17249067201) (lf 17249067201))) (node (node (lf 18143619768329) (lf 918839882200645643) (lf 1071957877122252832) (lf 18143619768329)) (node (lf 1581121) (lf 16643981364) (lf 1581121) (lf 1581121)) (node (lf 9003074085041038983332) (lf 9150593972437638709312) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211569) (lf 2056376) (lf 3211569) (lf 3211569))) (node (node (lf 14966579351) (lf 123154362876000) (lf 1769656) (lf 14966579351)) (node (lf 927851487757353094) (lf 126458870415456) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15906480301) (lf 1117018059967332436) (lf 15906480301) (lf 15906480301)) (node (lf 3506533) (lf 828755799051681800) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1237127) (lf 85765396856843) (lf 127552744914956) (lf 1237127)) (node (lf 97318390292645) (lf 7114227736) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531287650685304852) (lf 1035930175722176564) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 136905775456473) (lf 1130491476795719692) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3288473613) (lf 1026915279751708683) (lf 6493992586751244533782) (lf 3288473613)) (node (lf 2023609) (lf 1035913683047972892) (lf 2023609) (lf 2023609)) (node (lf 193520556818464) (lf 8043681238323460374586) (lf 193520556818464) (lf 193520556818464)) (node (lf 3178761) (lf 1130500274231050272) (lf 3178761) (lf 3178761))) (node (node (lf 6862900449933387776138) (lf 1117002667811340360) (lf 828759099465662500) (lf 6862900449933387776138)) (node (lf 141300197695649) (lf 12885606464) (lf 141300197695649) (lf 141300197695649)) (node (lf 127008828350631) (lf 1026930673317609544) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408193) (lf 2007256) (lf 3408193) (lf 3408193))) (node (node (lf 1008894837821505680) (lf 1144050653854679160) (lf 130855172161606) (lf 1008894837821505680)) (node (lf 128106595147913) (lf 94563771777068) (lf 128106595147913) (lf 128106595147913)) (node (lf 1144045712428351662) (lf 1117015860944044118) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3482023) (lf 8191246156226359771144) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286739) (lf 3359103) (lf 972858892767887372) (lf 286739)) (node (lf 15235113123) (lf 12885426200) (lf 15235113123) (lf 15235113123)) (node (lf 927853687049044106) (lf 7527172396562072010796) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811059) (lf 1117012562409242714) (lf 811059) (lf 811059))) (node (node (lf 1663115) (lf 425995) (lf 87970862596116) (lf 1663115)) (node (lf 7449468971) (lf 112160655638556) (lf 7449468971) (lf 7449468971)) (node (lf 104576584825607806998102042) (lf 1026932871938015284) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2105595) (lf 134702523645972) (lf 2105595) (lf 2105595))) (node (node (lf 12013723795) (lf 123154362794036) (lf 972888580253368342) (lf 12013723795)) (node (lf 12550824091) (lf 9371981903129110954012) (lf 12550824091) (lf 12550824091)) (node (lf 7181492323) (lf 1035930175990972474) (lf 7181492323) (lf 7181492323)) (node (lf 3424537) (lf 1103478676869480486) (lf 3424537) (lf 3424537))) (node (node (lf 88521223348365) (lf 136348502523988) (lf 127554489745446) (lf 88521223348365)) (node (lf 1613893) (lf 119860458373196) (lf 1613893) (lf 1613893)) (node (lf 128108608659657) (lf 9150566957436944203852) (lf 128108608659657) (lf 128108608659657)) (node (lf 3473749) (lf 6124994647185017716744) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597603) (lf 9060122648) (lf 7231844329804901122060) (lf 1597603)) (node (lf 1324114368627269638) (lf 94565113888792) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 990904631520952460) (lf 981879282807259180) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1859763) (lf 1144050653250650218) (lf 1859763) (lf 1859763))) (node (node (lf 7527046280383705464964) (lf 15033171979) (lf 882806691967041556) (lf 7527046280383705464964)) (node (lf 11215908654132681342992) (lf 8486276978811053899804) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14832738461) (lf 126450683002932) (lf 14832738461) (lf 14832738461)) (node (lf 69826975227999) (lf 1130496975025029142) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10470203538) (lf 102263641784378) (lf 12349292570) (lf 10470203538)) (node (lf 1581215) (lf 139649520484396) (lf 1581215) (lf 1581215)) (node (lf 107598678076773038304034852) (lf 1008911876090413120) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3211559) (lf 101166881923120) (lf 3211559) (lf 3211559))) (node (node (lf 6375612447) (lf 139646433148939) (lf 108863462883376) (lf 6375612447)) (node (lf 1026932878448541828) (lf 15301640278) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 893035) (lf 136347495612500) (lf 893035) (lf 893035)) (node (lf 3342687) (lf 8560009900915381501960) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11074117765) (lf 123154631229464) (lf 7305703363693911605260) (lf 11074117765)) (node (lf 837765199679471754) (lf 109956934729752) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16040714439) (lf 9371954890327439704108) (lf 16040714439) (lf 16040714439)) (node (lf 17114800375) (lf 1130514566271811592) (lf 17114800375) (lf 17114800375))) (node (node (lf 1433739) (lf 17046790270) (lf 8560289130689348747284) (lf 1433739)) (node (lf 12550824099) (lf 9150422815860589019164) (lf 12550824099) (lf 12550824099)) (node (lf 140202833862815) (lf 1117018059967332404) (lf 140202833862815) (lf 140202833862815)) (node (lf 1157564758855778496) (lf 138001058578458) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1269787) (lf 105558888153099) (lf 108862389141536) (lf 1269787)) (node (lf 175926222913568) (lf 12482936890) (lf 175926222913568) (lf 175926222913568)) (node (lf 57731273252903) (lf 9372062987713613070400) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424565) (lf 134705745166440) (lf 3424565) (lf 3424565))) (node (node (lf 53328528777241) (lf 1144037459715145824) (lf 122060287705182) (lf 53328528777241)) (node (lf 1035941177349128326) (lf 15301689444) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8523735147) (lf 1144040757645852756) (lf 8523735147) (lf 8523735147)) (node (lf 3309929) (lf 891813890416492552) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9739988966106397196292) (lf 864776894657298443) (lf 972859992816402452) (lf 9739988966106397196292)) (node (lf 97318390243469) (lf 123151745466392) (lf 97318390243469) (lf 97318390243469)) (node (lf 65427317907527) (lf 105558753935412) (lf 65427317907527) (lf 65427317907527)) (node (lf 141303956185273) (lf 1130500272888872972) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 9731940489) (lf 102258474123275) (lf 6494019608349008805910) (lf 9731940489)) (node (lf 1466535) (lf 981870486714236956) (lf 1466535) (lf 1466535)) (node (lf 123710025212065) (lf 918836585679126586) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293449) (lf 1130514567882424352) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 981896874993221643) (lf 12349374500) (lf 1286173)) (node (lf 4765294659) (lf 126456722931776) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 1144024264971468872) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522881) (lf 15570264168) (lf 3522881) (lf 3522881))) (node (node (lf 1008911880453062800) (lf 774704900767711256) (lf 15973679214) (lf 1008911880453062800)) (node (lf 128107668906121) (lf 94565113954348) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315726385) (lf 1144039658134208598) (lf 7315726385) (lf 7315726385)) (node (lf 3375481) (lf 14496628744) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 6272568601973985820684) (lf 1138821)) (node (lf 10773132750418740527108) (lf 704536) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1679437) (lf 918828887621337132) (lf 1679437) (lf 1679437)) (node (lf 2056437) (lf 9150612004428334268512) (lf 2056437) (lf 2056437))) (node (node (lf 81000833945388945089052676) (lf 12886007872) (lf 6272631656766815633428) (lf 81000833945388945089052676)) (node (lf 1450159) (lf 123155772080156) (lf 1450159) (lf 1450159)) (node (lf 122610245001371) (lf 1144026463994478644) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105589) (lf 16442884116) (lf 2105589) (lf 2105589))) (node (node (lf 1220629) (lf 9329000500) (lf 127553416003606) (lf 1220629)) (node (lf 12953559227) (lf 11543150636) (lf 12953559227) (lf 12953559227)) (node (lf 15369789603) (lf 9372062984415078187066) (lf 15369789603) (lf 15369789603)) (node (lf 3195163) (lf 1130514568285077542) (lf 3195163) (lf 3195163))) (node (node (lf 121506840682637) (lf 139646433132555) (lf 828759099868315690) (lf 121506840682637)) (node (lf 55531042054213) (lf 136353133035596) (lf 55531042054213) (lf 55531042054213)) (node (lf 136355080093924) (lf 8486529206778466173004) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424599) (lf 972859992011096072) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409359877) (lf 102263909990424) (lf 828752500785184780) (lf 1409359877)) (node (lf 15503581351) (lf 5771788312) (lf 15503581351) (lf 15503581351)) (node (lf 1062970472097415308) (lf 1116987273641639980) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 958565) (lf 1130484879457419272) (lf 958565) (lf 958565))) (node (node (lf 253969) (lf 15301640203) (lf 999900282278887444) (lf 253969)) (node (lf 105564995961004) (lf 864776894657495068) (lf 105564995961004) (lf 105564995961004)) (node (lf 53332690001999) (lf 1008926169741606964) (lf 53332690001999) (lf 53332690001999)) (node (lf 1720444884832075870) (lf 1130511268676403222) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 1237015) (lf 981886982677020730) (lf 828752502127362080) (lf 1237015)) (node (lf 1532079) (lf 13690830900) (lf 1532079) (lf 1532079)) (node (lf 125909316706469) (lf 8265123235300205346880) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195179) (lf 16443113520) (lf 3195179) (lf 3195179))) (node (node (lf 10805829787) (lf 1026940568519524363) (lf 1071975470382039088) (lf 10805829787)) (node (lf 47834058006599) (lf 17046683734) (lf 47834058006599) (lf 47834058006599)) (node (lf 893029) (lf 1035947767908483156) (lf 893029) (lf 893029)) (node (lf 3490145) (lf 828752500516749320) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221798021) (lf 136347495104523) (lf 12349177868) (lf 13221798021)) (node (lf 24741897609229) (lf 1144024264971190296) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 1035922479409578028) (lf 5839167571) (lf 5839167571)) (node (lf 2089207) (lf 134704671031304) (lf 2089207) (lf 2089207))) (node (node (lf 1695879) (lf 864785690750451723) (lf 6493974572352735019030) (lf 1695879)) (node (lf 1387172460461703188) (lf 918820091528314908) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1008928926708908190) (lf 1144040757645852724) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3219847) (lf 909811795379175450) (lf 3219847) (lf 3219847))) (node (node (lf 85231410240267290920763402) (lf 1026926274868150283) (lf 127554087092256) (lf 85231410240267290920763402)) (node (lf 12953526433) (lf 125356808634426) (lf 12953526433) (lf 12953526433)) (node (lf 131407277777123) (lf 9371864833728054919240) (lf 131407277777123) (lf 131407277777123)) (node (lf 3359035) (lf 134704671539270) (lf 3359035) (lf 3359035))) (node (node (lf 87046200935750735069642768) (lf 1117018061242564708) (lf 108864805060676) (lf 87046200935750735069642768)) (node (lf 57729259986953) (lf 136354877866086) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438324327) (lf 1008926169741606998) (lf 69826438324327) (lf 69826438324327)) (node (lf 3457387) (lf 999900281473581064) (lf 3457387) (lf 3457387)))) (node (node (node (lf 900799099506311300) (lf 85771235786780) (lf 828747003763834900) (lf 900799099506311300)) (node (lf 130303739076749) (lf 119853881704472) (lf 130303739076749) (lf 130303739076749)) (node (lf 136904298930377) (lf 1026926274868150324) (lf 136904298930377) (lf 136904298930377)) (node (lf 9445854497302812360888) (lf 16845471756) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11879456905) (lf 105562444922932) (lf 909828289865531414) (lf 11879456905)) (node (lf 2023575) (lf 85769021210652) (lf 2023575) (lf 2023575)) (node (lf 123709890961569) (lf 1026922976333430842) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293453) (lf 134704671227936) (lf 3293453) (lf 3293453))) (node (node (lf 18143888187405) (lf 112159515033676) (lf 111061680865316) (lf 18143888187405)) (node (lf 6644359235) (lf 112163608428616) (lf 6644359235) (lf 6644359235)) (node (lf 9076870068535266164902) (lf 112157300260940) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227975) (lf 1130534363252768862) (lf 3227975) (lf 3227975))) (node (node (lf 6644080675) (lf 85767544340504) (lf 6644080675) (lf 6644080675)) (node (lf 1044953874296258696) (lf 837764094462738476) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 202317388120112) (lf 139646433312854) (lf 202317388120112) (lf 202317388120112)) (node (lf 3473785) (lf 1044953869933412360) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1204359) (lf 85770966892568) (lf 828747003226963980) (lf 1204359)) (node (lf 94569074278532) (lf 15435874328) (lf 94569074278532) (lf 94569074278532)) (node (lf 12249124496039062568972) (lf 9150503889449974857772) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056439) (lf 1144037459111002208) (lf 2056439) (lf 2056439))) (node (node (lf 112710479126669) (lf 13690830859) (lf 91269397528596) (lf 112710479126669)) (node (lf 16040452267) (lf 139648446742556) (lf 16040452267) (lf 16040452267)) (node (lf 9224371956933029609626) (lf 125351037141044) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2007277) (lf 1103509461987557396) (lf 2007277) (lf 2007277))) (node (node (lf 29139004497941) (lf 139647037456436) (lf 828750302701420570) (lf 29139004497941)) (node (lf 12953559197) (lf 112161729380396) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 9150503900445091135552) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 1103478677137915946) (lf 3490077) (lf 3490077))) (node (node (lf 8117288054694580748428) (lf 123151745466379) (lf 8191147095726255112234) (lf 8117288054694580748428)) (node (lf 125907840344261) (lf 15033172052) (lf 125907840344261) (lf 125907840344261)) (node (lf 59930564976683) (lf 9150621000632472748108) (lf 59930564976683) (lf 59930564976683)) (node (lf 3440987) (lf 828747002958528520) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483134469) (lf 109960223064088) (lf 7453232280287582666764) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 136347495333912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 8486484153190006341676) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 1103472077786349576) (lf 2007269) (lf 2007269))) (node (node (lf 385055) (lf 15436177510) (lf 972886381095862292) (lf 385055)) (node (lf 105564995944592) (lf 1035913683047710748) (lf 105564995944592) (lf 105564995944592)) (node (lf 69825364451359) (lf 1117012562409111604) (lf 69825364451359) (lf 69825364451359)) (node (lf 17114718431) (lf 134704671146006) (lf 17114718431) (lf 17114718431))) (node (node (lf 10671546515) (lf 102263910383674) (lf 96767761055776) (lf 10671546515)) (node (lf 17114292383) (lf 15033172020) (lf 17114292383) (lf 17114292383)) (node (lf 9003074085041039229124) (lf 9150566950839874437184) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440941) (lf 1130525564072607792) (lf 3440941) (lf 3440941))) (node (node (lf 10671579287) (lf 1144034161180262490) (lf 13289062470) (lf 10671579287)) (node (lf 98531217785703672605851654) (lf 14630600794) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693613) (lf 123152416637012) (lf 7315693613) (lf 7315693613)) (node (lf 3375461) (lf 91268592222216) (lf 3375461) (lf 3375461)))) (node (node (node (lf 188423) (lf 10470121500) (lf 108861046964236) (lf 188423)) (node (lf 11068532859376786292772) (lf 119852807913496) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698569875) (lf 9372062976718496792620) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264583272) (lf 1130531058946473992) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7600842271574581133446) (lf 94563771711499) (lf 87970996813846) (lf 7600842271574581133446)) (node (lf 12416606375) (lf 9150503880653881835548) (lf 12416606375) (lf 12416606375)) (node (lf 1144036915530023070) (lf 8043645209526441345082) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3449251) (lf 1130534358689366042) (lf 3449251) (lf 3449251))) (node (node (lf 102814874558611) (lf 109960223162440) (lf 828755800930730020) (lf 102814874558611)) (node (lf 106115557171361) (lf 139650460008506) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407277777063) (lf 1117002666804412488) (lf 131407277777063) (lf 131407277777063)) (node (lf 3506491) (lf 13556949066) (lf 3506491) (lf 3506491))) (node (node (lf 106113677893777) (lf 139647037456490) (lf 8781695121958818873412) (lf 106113677893777)) (node (lf 128106595147973) (lf 139654620758136) (lf 128106595147973) (lf 128106595147973)) (node (lf 139654017630414) (lf 1117012562409111638) (lf 139654017630414) (lf 139654017630414)) (node (lf 3375473) (lf 8560172030501967134728) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1138699) (lf 981870486713761803) (lf 972862191839690772) (lf 1138699)) (node (lf 8707709976289488486540) (lf 125351439925272) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16644776136) (lf 981894675969933364) (lf 16644776136) (lf 16644776136)) (node (lf 1007723) (lf 693635714730115092) (lf 1007723) (lf 1007723))) (node (node (lf 1543675923) (lf 9060384820) (lf 1071957876451164182) (lf 1543675923)) (node (lf 1531963) (lf 8412697168098940895260) (lf 1531963) (lf 1531963)) (node (lf 9445746397716005191840) (lf 1116994970223034426) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3260687) (lf 1130496975964553252) (lf 3260687) (lf 3260687))) (node (node (lf 1279038238836817932) (lf 5772050443) (lf 7305676356389798494246) (lf 1279038238836817932)) (node (lf 13624713411) (lf 123158724870216) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755045) (lf 1008918473160179788) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162443) (lf 6493884492663606050824) (lf 3162443) (lf 3162443))) (node (node (lf 11208532131) (lf 1026906483658555416) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 7379562415175108132908) (lf 58829979623499) (lf 58829979623499)) (node (lf 1007735) (lf 1008926170412744794) (lf 1007735) (lf 1007735)) (node (lf 3219847) (lf 6051198665889813790732) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 3473789) (lf 7305577262904345001996) (lf 286725)) (node (lf 12013854883) (lf 11543085080) (lf 12013854883) (lf 12013854883)) (node (lf 120410416455883) (lf 864785693569187884) (lf 120410416455883) (lf 120410416455883)) (node (lf 1007699) (lf 9371972930014716657754) (lf 1007699) (lf 1007699))) (node (node (lf 1155211) (lf 11543085067) (lf 7231844334202947633172) (lf 1155211)) (node (lf 3288719399) (lf 102265050841116) (lf 3288719399) (lf 3288719399)) (node (lf 12765696389844703002650) (lf 112155958018100) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2056379) (lf 1130496974890811412) (lf 2056379) (lf 2056379))) (node (node (lf 12013707411) (lf 9328836660) (lf 972886381230080022) (lf 12013707411)) (node (lf 11585104749883086422042) (lf 1026906484061798428) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6913040483) (lf 9371927876426256826426) (lf 6913040483) (lf 6913040483)) (node (lf 3293463) (lf 16443015204) (lf 3293463) (lf 3293463))) (node (node (lf 103914386186389) (lf 126452897726548) (lf 107763280150566) (lf 103914386186389)) (node (lf 15235342531) (lf 139651399532616) (lf 15235342531) (lf 15235342531)) (node (lf 8121032777) (lf 8412697194487219961932) (lf 8121032777) (lf 8121032777)) (node (lf 3375445) (lf 972858892499451912) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597579) (lf 1138712) (lf 972862191302819852) (lf 1597579)) (node (lf 1324083581831888902) (lf 900814488306286616) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 121509793800333) (lf 94565114216492) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056403) (lf 1117019159479009382) (lf 2056403) (lf 2056403))) (node (node (lf 112711552966797) (lf 1138774) (lf 7305703368091958116372) (lf 112711552966797)) (node (lf 4362477615) (lf 7527046286976412385308) (lf 4362477615) (lf 4362477615)) (node (lf 14832853149) (lf 119852807929908) (lf 14832853149) (lf 14832853149)) (node (lf 1810621) (lf 1130491477466808342) (lf 1810621) (lf 1810621))) (node (node (lf 46732801122309) (lf 918836583665713163) (lf 7453250302382673575962) (lf 46732801122309)) (node (lf 12953542815) (lf 126455380754476) (lf 12953542815) (lf 12953542815)) (node (lf 107598678076773038304280612) (lf 1116998268757901376) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178789) (lf 1130525563669954602) (lf 3178789) (lf 3178789))) (node (node (lf 1302559) (lf 136348502523990) (lf 118759605272624) (lf 1302559)) (node (lf 918844288368394372) (lf 17046683732) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 109412288167125515646877738) (lf 125351037157460) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3211615) (lf 7305631303900850290696) (lf 3211615) (lf 3211615)))) (node (node (node (lf 11074084997) (lf 9060401176) (lf 972870987395973132) (lf 11074084997)) (node (lf 783720904639398026) (lf 1116998268757737496) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972619) (lf 8486511174787770613804) (lf 14966972619) (lf 14966972619)) (node (lf 8523800679) (lf 134702523547656) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433745) (lf 16643981323) (lf 127553281785876) (lf 1433745)) (node (lf 1532083) (lf 837755298369716252) (lf 1532083) (lf 1532083)) (node (lf 140202833862875) (lf 1144037459110920244) (lf 140202833862875) (lf 140202833862875)) (node (lf 17249018081) (lf 1130494776270176282) (lf 17249018081) (lf 17249018081))) (node (node (lf 18143619751945) (lf 105562176651328) (lf 107762877497376) (lf 18143619751945)) (node (lf 175926222913568) (lf 17046683700) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892455) (lf 9371954901322555981888) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 16443441336) (lf 3244337) (lf 3244337))) (node (node (lf 1826975) (lf 123152416636939) (lf 14899675230) (lf 1826975)) (node (lf 8486430125394151096454) (lf 15033253984) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307430383788) (lf 1144039658134208596) (lf 130307430383788) (lf 130307430383788)) (node (lf 3539301) (lf 7305676339897124077576) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1368199) (lf 85771235524636) (lf 6272568606372032331796) (lf 1368199)) (node (lf 97318390292621) (lf 136347495596056) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544308434414017740820) (lf 102261695397940) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 136905775456441) (lf 1130493675819008012) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214731785) (lf 1026915282369413164) (lf 828752501456273430) (lf 2214731785)) (node (lf 12416508055) (lf 85769021194268) (lf 12416508055) (lf 12416508055)) (node (lf 193520556818464) (lf 918836584202731578) (lf 193520556818464) (lf 193520556818464)) (node (lf 3211529) (lf 134702523744288) (lf 3211529) (lf 3211529))) (node (node (lf 8043492070650799079562) (lf 1117002668079775816) (lf 7305703376888051138596) (lf 8043492070650799079562)) (node (lf 141300197630113) (lf 119859653066816) (lf 141300197630113) (lf 141300197630113)) (node (lf 135805726941383) (lf 9150611991234194735176) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440961) (lf 2056408) (lf 3440961) (lf 3440961))) (node (node (lf 1008911880453079196) (lf 1144050653250650123) (lf 1071975471858434118) (lf 1008911880453079196)) (node (lf 128107668906181) (lf 981879282806980652) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976937) (lf 1144037459110920278) (lf 7449976937) (lf 7449976937)) (node (lf 3359091) (lf 8781541966586139164680) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548899) (lf 3383707) (lf 8781316788803793485836) (lf 548899)) (node (lf 8338730055520019054755) (lf 13422362648) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981897982156300426) (lf 900814489246040108) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 679987) (lf 1144034160576118874) (lf 679987) (lf 679987))) (node (node (lf 1155085) (lf 1138740) (lf 972865490374623252) (lf 1155085)) (node (lf 7449468967) (lf 10469670940) (lf 7449468967) (lf 7449468967)) (node (lf 122610379350171) (lf 1035940071326974004) (lf 122610379350171) (lf 122610379350171)) (node (lf 2056429) (lf 138001058529300) (lf 2056429) (lf 2056429))) (node (node (lf 14161207443) (lf 123154631229492) (lf 8560199059796312801302) (lf 14161207443)) (node (lf 12550758555) (lf 1116978477548781596) (lf 12550758555) (lf 12550758555)) (node (lf 106993846205060452603936802) (lf 9371981919621785370682) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3490073) (lf 1130500274633703462) (lf 3490073) (lf 3490073))) (node (node (lf 103914654638229) (lf 136347495596043) (lf 130853024677926) (lf 103914654638229)) (node (lf 55530505150531) (lf 123158993305676) (lf 55530505150531) (lf 55530505150531)) (node (lf 136904835915977) (lf 1008918473831350348) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490133) (lf 6272568599774962565128) (lf 3490133) (lf 3490133)))) (node (node (node (lf 7158066364012550996100) (lf 9328558104) (lf 7305631306099873546252) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 1116987273641295896) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062962225558880396) (lf 1008900880974135340) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1728691) (lf 137998776573974) (lf 1728691) (lf 1728691))) (node (node (lf 7527046286980976582794) (lf 15033524320) (lf 891813891221798932) (lf 7527046286980976582794)) (node (lf 106114751783085) (lf 774704904928591900) (lf 106114751783085) (lf 106114751783085)) (node (lf 1826911) (lf 7114244148) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902529118) (lf 1130500273559961622) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10000416900) (lf 102260353220619) (lf 118759605092378) (lf 10000416900)) (node (lf 2089153) (lf 12482723892) (lf 2089153) (lf 2089153)) (node (lf 128108474425541) (lf 105560230510656) (lf 128108474425541) (lf 128108474425541)) (node (lf 3227943) (lf 1130512369932877872) (lf 3227943) (lf 3227943))) (node (node (lf 2080595991) (lf 1008926172358901850) (lf 14496956464) (lf 2080595991)) (node (lf 1026932878649892996) (lf 15435874390) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7315742821) (lf 139646433149012) (lf 7315742821) (lf 7315742821)) (node (lf 3375457) (lf 6125057697579801018376) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221601413) (lf 125353386082328) (lf 96766418878476) (lf 13221601413)) (node (lf 1417261) (lf 981894675969933336) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 1026915280154820652) (lf 16040845519) (lf 16040845519)) (node (lf 16712130791) (lf 16442785800) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695883) (lf 94561490010123) (lf 84672461881366) (lf 1695883)) (node (lf 12550824083) (lf 864776895999770652) (lf 12550824083) (lf 12550824083)) (node (lf 140202699612367) (lf 1144039658134208564) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162371) (lf 1130511268944838682) (lf 3162371) (lf 3162371))) (node (node (lf 32437673631771) (lf 105562445103168) (lf 111061412429856) (lf 32437673631771)) (node (lf 175926222913568) (lf 12482953274) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029808136231) (lf 8486421118188385828936) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473717) (lf 16443277380) (lf 3473717) (lf 3473717))) (node (node (lf 53330676293661) (lf 1144037459110920203) (lf 127557845844072) (lf 53330676293661)) (node (lf 1646665) (lf 136354743648356) (lf 1646665) (lf 1646665)) (node (lf 7449960527) (lf 136347495776340) (lf 7449960527) (lf 7449960527)) (node (lf 3359083) (lf 909828288926007304) (lf 3359083) (lf 3359083)))) (node (node (node (lf 79791760533807327459983364) (lf 918820090991050763) (lf 8559964871516177481748) (lf 79791760533807327459983364)) (node (lf 130304007577765) (lf 139646433148952) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232641372183) (lf 105558888153140) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303956054201) (lf 138001058463756) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10805715085) (lf 102263909990452) (lf 93468555034646) (lf 10805715085)) (node (lf 1466519) (lf 1008892084881113116) (lf 1466519) (lf 1466519)) (node (lf 141302345490649) (lf 9150503897146556252218) (lf 141302345490649) (lf 141302345490649)) (node (lf 3178765) (lf 10738376736) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236565) (lf 1008918473160097803) (lf 118759605174308) (lf 18143888236565)) (node (lf 5033730115) (lf 12885770304) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394278) (lf 1008918473160163404) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3547567) (lf 16846225512) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 864776894657298456) (lf 127558247841886) (lf 1335331)) (node (lf 1044953874296258756) (lf 1116987273641361452) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 202317522370664) (lf 1117019159478976598) (lf 202317522370664) (lf 202317522370664)) (node (lf 3408249) (lf 122054918258696) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 6493929530858903093260) (lf 1204357)) (node (lf 10773348923200854310916) (lf 14630469656) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 42336231399437) (lf 8265060173910305767468) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007267) (lf 1035951066711900256) (lf 2007267) (lf 2007267))) (node (node (lf 81000834017446539126980612) (lf 12886040640) (lf 6493992585651732906004) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 125354795368476) (lf 16040468655) (lf 16040468655)) (node (lf 120410684874907) (lf 5772050484) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105581) (lf 9933119508) (lf 2105581) (lf 2105581))) (node (node (lf 29138736029715) (lf 136348502523956) (lf 130851950936086) (lf 29138736029715)) (node (lf 12685107373) (lf 102266124582956) (lf 12685107373) (lf 12685107373)) (node (lf 15504007363) (lf 7527172407557188288576) (lf 15504007363) (lf 15504007363)) (node (lf 3375389) (lf 16443031590) (lf 3375389) (lf 3375389))) (node (node (lf 103914386137229) (lf 139647305891924) (lf 7305703380186586021930) (lf 103914386137229)) (node (lf 55531042086981) (lf 139651667968076) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108541542600) (lf 1026932872340865100) (lf 128108541542600) (lf 128108541542600)) (node (lf 3490135) (lf 8559964864919107715080) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483101701) (lf 105562176487448) (lf 7305649320498383061004) (lf 2483101701)) (node (lf 1035923583015338118) (lf 125351036878872) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 1144008871808516140) (lf 1695823) (lf 1695823)) (node (lf 958549) (lf 1130485978969063432) (lf 958549) (lf 958549))) (node (node (lf 385041) (lf 15301959780) (lf 1044936278552674324) (lf 385041)) (node (lf 97318457409680) (lf 900805692213329948) (lf 97318457409680) (lf 97318457409680)) (node (lf 69825498701911) (lf 1026940568519524404) (lf 69825498701911) (lf 69825498701911)) (node (lf 17249067247) (lf 1130512368188047382) (lf 17249067247) (lf 17249067247))) (node (node (lf 10256524826167014998022) (lf 1008908580441292858) (lf 90170691190816) (lf 10256524826167014998022)) (node (lf 1532063) (lf 688180) (lf 1532063) (lf 1532063)) (node (lf 130307766132933) (lf 8412697187890150195264) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309867) (lf 11812167728) (lf 3309867) (lf 3309867))) (node (node (lf 10805829783) (lf 119853881704459) (lf 13154844740) (lf 10805829783)) (node (lf 56630687899719) (lf 123159932829786) (lf 56630687899719) (lf 56630687899719)) (node (lf 893005) (lf 119853881704532) (lf 893005) (lf 893005)) (node (lf 3514795) (lf 7305649318299359805448) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7231862348606289805445) (lf 139647037456408) (lf 118759604977676) (lf 7231862348606289805445)) (node (lf 26941055082509) (lf 112155823800344) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 9371981911925203976236) (lf 6107603027) (lf 6107603027)) (node (lf 2023655) (lf 138003205914632) (lf 2023655) (lf 2023655))) (node (node (lf 1433759) (lf 864785695783780396) (lf 828750302432985110) (lf 1433759)) (node (lf 11363716796102272647188) (lf 918820091662532636) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1144037465621479582) (lf 136347495776308) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3252619) (lf 1130514567479771162) (lf 3252619) (lf 3252619))) (node (node (lf 85232590831888008332066826) (lf 105560230330379) (lf 130852622024736) (lf 85232590831888008332066826)) (node (lf 12953460897) (lf 126456320278586) (lf 12953460897) (lf 12953460897)) (node (lf 128108608643239) (lf 109956934828104) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391803) (lf 1130525565549002822) (lf 3391803) (lf 3391803))) (node (node (lf 87046201075363972919787536) (lf 1144039658134208523) (lf 14497120324) (lf 87046201075363972919787536)) (node (lf 57729259970569) (lf 139653412798566) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438324303) (lf 1026940568519524438) (lf 69826438324303) (lf 69826438324303)) (node (lf 3506539) (lf 1071957875511640072) (lf 3506539) (lf 3506539)))) (node (node (node (lf 109960357789828) (lf 85770967367708) (lf 7231817312605183361044) (lf 109960357789828)) (node (lf 6936768500368374268044) (lf 1144034160575987736) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 136354476007624) (lf 105560230330420) (lf 136354476007624) (lf 136354476007624)) (node (lf 9445854497302812229816) (lf 1044912087619141644) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 11879587985) (lf 109960223064116) (lf 12349259798) (lf 11879587985)) (node (lf 1107986675349635222) (lf 1116978477548617756) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 141302345441441) (lf 102261695610938) (lf 141302345441441) (lf 141302345441441)) (node (lf 3162383) (lf 1130525562998865952) (lf 3162383) (lf 3162383))) (node (node (lf 10477894764999764770828) (lf 1117004867103031372) (lf 14496858148) (lf 10477894764999764770828)) (node (lf 5570650179) (lf 13422461000) (lf 5570650179) (lf 5570650179)) (node (lf 9076870067985174806694) (lf 1117004865827668044) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260743) (lf 1103512766159634536) (lf 3260743) (lf 3260743))) (node (node (lf 2886000675) (lf 85767678558232) (lf 2886000675) (lf 2886000675)) (node (lf 1044953874296242312) (lf 8043618180232095678508) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 974965) (lf 1144050653250650198) (lf 974965) (lf 974965)) (node (lf 3506553) (lf 8781650052977196253192) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1335431) (lf 85763786211339) (lf 7231817308207136849932) (lf 1335431)) (node (lf 125355869642914) (lf 868376) (lf 125355869642914) (lf 125355869642914)) (node (lf 1495254455082844172) (lf 94563772039212) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 2023651) (lf 9372063005305799114848) (lf 2023651) (lf 2023651))) (node (node (lf 112711552868493) (lf 13691347020) (lf 6494019607249497178132) (lf 112711552868493)) (node (lf 1433767) (lf 774704901304713244) (lf 1433767) (lf 1433767)) (node (lf 9224362949183415074970) (lf 126450682986548) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2007261) (lf 1130531059751780372) (lf 2007261) (lf 2007261))) (node (node (lf 46731190542357) (lf 139646432870411) (lf 7231844337501482516506) (lf 46731190542357)) (node (lf 12684992669) (lf 11543412780) (lf 12684992669) (lf 12684992669)) (node (lf 59930430971941) (lf 981890277923520576) (lf 59930430971941) (lf 59930430971941)) (node (lf 3522845) (lf 1130500274902138922) (lf 3522845) (lf 3522845))) (node (node (lf 8117414157133615939732) (lf 123154631229526) (lf 8560081977201117233194) (lf 8117414157133615939732)) (node (lf 112713432342661) (lf 15301640276) (lf 112713432342661) (lf 112713432342661)) (node (lf 61030076604459) (lf 1117004865827848268) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473755) (lf 7305604282303086018568) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483200005) (lf 112155286503435) (lf 91268860657676) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 139646432870424) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 981879283881033772) (lf 6375989319) (lf 6375989319)) (node (lf 2023543) (lf 1130494775062216712) (lf 2023543) (lf 2023543))) (node (node (lf 81605370723245044590002182) (lf 1106026) (lf 8560181044298291658772) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 85769020932124) (lf 1466419) (lf 1466419)) (node (lf 105785658228184424664186958) (lf 1144034160575987764) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445881521099734106334) (lf 1130525562327777302) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 86871553228934) (lf 1116994970222805003) (lf 12349341728) (lf 86871553228934)) (node (lf 2089135) (lf 15301640244) (lf 2089135) (lf 2089135)) (node (lf 9003074085041039229092) (lf 9371927879724791709760) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457325) (lf 1103509463866605616) (lf 3457325) (lf 3457325))) (node (node (lf 1302683) (lf 1144034160575987723) (lf 1071965575314260038) (lf 1302683)) (node (lf 98531217821735768159698950) (lf 136354072559706) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315497005) (lf 1117015860944044116) (lf 7315497005) (lf 7315497005)) (node (lf 3391845) (lf 8191102041038283653128) (lf 3391845) (lf 3391845)))) (node (node (node (lf 319495) (lf 774704900767711243) (lf 8560181039900245147660) (lf 319495)) (node (lf 11068532859376786292748) (lf 123151745450008) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 119860928987282) (lf 102260353220660) (lf 119860928987282) (lf 119860928987282)) (node (lf 206716307161204) (lf 666609718919331852) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1187857) (lf 94567328825388) (lf 972865490508840982) (lf 1187857)) (node (lf 12416606359) (lf 85767679016988) (lf 12416606359) (lf 12416606359)) (node (lf 1843297) (lf 864793390150582330) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 1103472079396962336) (lf 3482023) (lf 3482023))) (node (node (lf 120407060603027) (lf 109960223178824) (lf 7305676355290286866468) (lf 120407060603027)) (node (lf 106115557105825) (lf 109964048269376) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108608413863) (lf 1144024264971288648) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522875) (lf 16845979722) (lf 3522875) (lf 3522875))) (node (node (lf 123705863938193) (lf 139646433312779) (lf 14497136710) (lf 123705863938193)) (node (lf 110514274869385) (lf 864785690750517292) (lf 110514274869385) (lf 110514274869385)) (node (lf 139654017630382) (lf 1026943867054456918) (lf 139654017630382) (lf 139654017630382)) (node (lf 3408241) (lf 8781532959386884407304) (lf 3408241) (lf 3408241)))) (node (node (node (lf 106507) (lf 85769020735499) (lf 8781343814799604269076) (lf 106507)) (node (lf 8707709974640019669132) (lf 1117018059967332376) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 136354476007624) (lf 1026930672914726964) (lf 136354476007624) (lf 136354476007624)) (node (lf 1007707) (lf 1103469879568367636) (lf 1007707) (lf 1007707))) (node (node (lf 1812111379) (lf 5637570571) (lf 107762206408726) (lf 1812111379)) (node (lf 32439015923739) (lf 981870487788011548) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214564941984) (lf 8412697184591615311930) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293455) (lf 1103478676735262756) (lf 3293455) (lf 3293455))) (node (node (lf 1279039888305586188) (lf 119852807913483) (lf 8781415882289246978086) (lf 1279039888305586188)) (node (lf 14161584323) (lf 125357748158536) (lf 14161584323) (lf 14161584323)) (node (lf 8121032807) (lf 112157300277324) (lf 8121032807) (lf 8121032807)) (node (lf 3195211) (lf 7305541231908302716936) (lf 3195211) (lf 3195211))) (node (node (lf 11476967587) (lf 1035913683047514136) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 7527136367765052981292) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974947) (lf 9150593986731289870426) (lf 974947) (lf 974947)) (node (lf 3375485) (lf 6124985642184786214924) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 548869) (lf 3506557) (lf 7453151215494289850380) (lf 548869)) (node (lf 15235080355) (lf 426008) (lf 15235080355) (lf 15235080355)) (node (lf 120410282221763) (lf 9150449846254446313516) (lf 120410282221763) (lf 120410282221763)) (node (lf 1007667) (lf 1035947768177016922) (lf 1007667) (lf 1007667))) (node (node (lf 1269899) (lf 11543863340) (lf 7305631310497920057364) (lf 1269899)) (node (lf 7449485359) (lf 105563585773596) (lf 7449485359) (lf 7449485359)) (node (lf 12765696389844702937114) (lf 981896874993221684) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1007725) (lf 1103478675661520916) (lf 1007725) (lf 1007725))) (node (node (lf 14161191059) (lf 119852807651339) (lf 8560181045397803286550) (lf 14161191059)) (node (lf 103916399583387) (lf 9150611967044938924060) (lf 103916399583387) (lf 103916399583387)) (node (lf 7181475939) (lf 1026922976736215098) (lf 7181475939) (lf 7181475939)) (node (lf 3326231) (lf 1103509463061299236) (lf 3326231) (lf 3326231))) (node (node (lf 103914386186381) (lf 7114227723) (lf 108862791794726) (lf 103914386186381)) (node (lf 14161633475) (lf 13690896460) (lf 14161633475) (lf 14161633475)) (node (lf 13282196222757368004680) (lf 8486484170782192386124) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3391829) (lf 8559955857719852957704) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335443) (lf 94560952975371) (lf 6272613637970259607564) (lf 1335443)) (node (lf 10847144907794593103878) (lf 94563637493784) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886822541) (lf 1116987273641623596) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056371) (lf 1144040757645885542) (lf 2056371) (lf 2056371))) (node (node (lf 6346382602072256233604) (lf 14630871130) (lf 96766955749396) (lf 6346382602072256233604)) (node (lf 4362477613) (lf 774704903452196892) (lf 4362477613) (lf 4362477613)) (node (lf 15101305037) (lf 123151745466420) (lf 15101305037) (lf 15101305037)) (node (lf 9445858999802391134396) (lf 1103472078725873686) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 85771907383428) (lf 102260219002891) (lf 93468823470106) (lf 85771907383428)) (node (lf 17114341563) (lf 11543593004) (lf 17114341563) (lf 17114341563)) (node (lf 107598678058756990325784612) (lf 1144019866924777536) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3195173) (lf 1130534359763107882) (lf 3195173) (lf 3195173))) (node (node (lf 2214846491) (lf 136348770959446) (lf 1071957878195994672) (lf 2214846491)) (node (lf 8412634141899923931268) (lf 14630469718) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 109412288176132714901618730) (lf 126450683002964) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3244383) (lf 87970057289736) (lf 3244383) (lf 3244383)))) (node (node (node (lf 13221568645) (lf 119852807421963) (lf 8560054939110678544396) (lf 13221568645)) (node (lf 837765199746654346) (lf 918844280247222296) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16040714443) (lf 1008900881645305900) (lf 16040714443) (lf 16040714443)) (node (lf 8523800663) (lf 138001058430984) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695889) (lf 16644137080) (lf 130851816718356) (lf 1695889)) (node (lf 1466531) (lf 8412553052910864777244) (lf 1466531) (lf 1466531)) (node (lf 123710025195679) (lf 1035953265466703924) (lf 123710025195679) (lf 123710025195679)) (node (lf 17249018049) (lf 1130496975293464602) (lf 17249018049) (lf 17249018049))) (node (node (lf 1261025489527685140) (lf 105558753935371) (lf 8560172043696106668064) (lf 1261025489527685140)) (node (lf 21475369008) (lf 105565599039546) (lf 21475369008) (lf 21475369008)) (node (lf 61029942616135) (lf 1116998268758081600) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375413) (lf 14497022075) (lf 3375413) (lf 3375413))) (node (node (lf 1318945) (lf 1117015860944044043) (lf 15570763880) (lf 1318945)) (node (lf 1035937878814244998) (lf 136354475212896) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1957999) (lf 126450951569492) (lf 1957999) (lf 1957999)) (node (lf 3359079) (lf 8191120055436793167880) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1630343) (lf 837755296490422283) (lf 828744804740546580) (lf 1630343)) (node (lf 95119232770189) (lf 139646433132568) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531287650685190164) (lf 1116994970222805044) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 136905775325369) (lf 1130494775330652172) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3288473609) (lf 94567328989228) (lf 90170020102166) (lf 3288473609)) (node (lf 16577405095) (lf 1116978477548601372) (lf 16577405095) (lf 16577405095)) (node (lf 23623114784) (lf 918836584336949306) (lf 23623114784) (lf 23623114784)) (node (lf 3227913) (lf 138001058627616) (lf 3227913) (lf 3227913))) (node (node (lf 8043618172539944263818) (lf 112155823800331) (lf 972874287541518372) (lf 8043618172539944263818)) (node (lf 9445602263833815416992) (lf 123158187999296) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 135805726941351) (lf 1035937872572366920) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473729) (lf 16846143582) (lf 3473729) (lf 3473729))) (node (node (lf 8265006124671624773776) (lf 1144050654123114616) (lf 8781695123058330501190) (lf 8265006124671624773776)) (node (lf 119310502109321) (lf 1008900880973856812) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449976881) (lf 125351439925334) (lf 7449976881) (lf 7449976881)) (node (lf 3391859) (lf 111059801817096) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 5903633720499123699724) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 13690830872) (lf 1351717) (lf 1351717)) (node (lf 981896882577490058) (lf 900814490588217388) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 111830139851395718072385586) (lf 9372063002007264231514) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 42334217805837) (lf 12482723851) (lf 8560009907512451268628) (lf 42334217805837)) (node (lf 11879702699) (lf 10469687324) (lf 11879702699) (lf 11879702699)) (node (lf 122610245066955) (lf 112157300195380) (lf 122610245066955) (lf 122610245066955)) (node (lf 2056413) (lf 1103489670777962516) (lf 2056413) (lf 2056413))) (node (node (lf 12013756563) (lf 125351036878859) (lf 14496743446) (lf 12013756563)) (node (lf 102816351084699) (lf 1144000075715657756) (lf 102816351084699) (lf 102816351084699)) (node (lf 15504023779) (lf 1116994970223198266) (lf 15504023779) (lf 15504023779)) (node (lf 3522841) (lf 138001058676774) (lf 3522841) (lf 3522841))) (node (node (lf 121506840682645) (lf 136348770959444) (lf 999917875672891430) (lf 121506840682645)) (node (lf 46734412161093) (lf 125358016593996) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904835899593) (lf 9150593979034708475980) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539285) (lf 828744803935240200) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1089541) (lf 102263641554968) (lf 87970325725196) (lf 1089541)) (node (lf 11745419427) (lf 1144008871808172056) (lf 11745419427) (lf 11745419427)) (node (lf 1062970472097464460) (lf 1026915279752052780) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9224480056518695862450) (lf 1130480481410842632) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7527046286980775231620) (lf 15301640199) (lf 12349243412) (lf 7527046286980775231620)) (node (lf 106114751766673) (lf 9150359765465805717532) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332690034775) (lf 136347495612468) (lf 53332690034775) (lf 53332690034775)) (node (lf 1720444884832141422) (lf 134702523662358) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 85771907383428) (lf 102263910219834) (lf 111061009776666) (lf 85771907383428)) (node (lf 17114341551) (lf 12885426228) (lf 17114341551) (lf 17114341551)) (node (lf 128108474425509) (lf 1116998268757917760) (lf 128108474425509) (lf 128108474425509)) (node (lf 3260711) (lf 1130514568956166192) (lf 3260711) (lf 3260711))) (node (node (lf 6375596059) (lf 1008926169741606923) (lf 127555160834096) (lf 6375596059)) (node (lf 1630279) (lf 868438) (lf 1630279) (lf 1630279)) (node (lf 7315742797) (lf 1008926169741606996) (lf 7315742797) (lf 7315742797)) (node (lf 3408225) (lf 6272631650169745866760) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074183301) (lf 126452897726488) (lf 972874285930905612) (lf 11074183301)) (node (lf 26941055131685) (lf 1008916274136809496) (lf 26941055131685) (lf 26941055131685)) (node (lf 1071978770998051014) (lf 9150611975841031946284) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2040055) (lf 9127813128) (lf 2040055) (lf 2040055))) (node (node (lf 1302663) (lf 94567328546860) (lf 6051252714582900473878) (lf 1302663)) (node (lf 29140480991253) (lf 9150449837458353291292) (lf 29140480991253) (lf 29140480991253)) (node (lf 140202699612319) (lf 126450951569460) (lf 140202699612319) (lf 140202699612319)) (node (lf 3187075) (lf 1130512368456482842) (lf 3187075) (lf 3187075))) (node (node (lf 50031738724379) (lf 981890277923356683) (lf 14496825376) (lf 50031738724379)) (node (lf 12953559201) (lf 119859250413626) (lf 12953559201) (lf 12953559201)) (node (lf 108203214782563847118798918) (lf 918844282260521032) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506485) (lf 134704671522884) (lf 3506485) (lf 3506485))) (node (node (lf 53330676293657) (lf 125353386131556) (lf 130856380727406) (lf 53330676293657)) (node (lf 57729259987013) (lf 139653278580836) (lf 57729259987013) (lf 57729259987013)) (node (lf 8523735143) (lf 139646433312852) (lf 8523735143) (lf 8523735143)) (node (lf 3391851) (lf 12349145096) (lf 3391851) (lf 3391851)))) (node (node (node (lf 9740205138888510980100) (lf 85770967351324) (lf 5903651739295679725588) (lf 9740205138888510980100)) (node (lf 130304007577741) (lf 1008926169741606936) (lf 130304007577741) (lf 130304007577741)) (node (lf 12618104422856248672326) (lf 981890277923356724) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 136904835801273) (lf 1130512367516958732) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11879456909) (lf 105562176487476) (lf 96767089967126) (lf 11879456909)) (node (lf 12013854871) (lf 1026906483659030556) (lf 12013854871) (lf 12013854871)) (node (lf 123710025179297) (lf 102260353433658) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195149) (lf 16845635616) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236557) (lf 1026932871938015243) (lf 107763145932836) (lf 18143888236557)) (node (lf 6644342851) (lf 136352327729216) (lf 6644342851) (lf 6644342851)) (node (lf 8781695141208057757862) (lf 1026932871938080844) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162439) (lf 16846274670) (lf 3162439) (lf 3162439))) (node (node (lf 2617548835) (lf 900805692213133336) (lf 130857453863016) (lf 2617548835)) (node (lf 972888033719779464) (lf 1144008871808237612) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1657385143260479536) (lf 1144040757645852758) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 3424633) (lf 127552476479496) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 82472767504396) (lf 1335429)) (node (lf 125905692565667) (lf 15033171992) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495254455082893380) (lf 8412634126500250615852) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 2007251) (lf 9371981940512506298464) (lf 2007251) (lf 2007251))) (node (node (lf 86321394720901) (lf 13422878792) (lf 90169885884436) (lf 86321394720901)) (node (lf 11745452199) (lf 10469851164) (lf 11745452199) (lf 11745452199)) (node (lf 9224371956933029675210) (lf 119852807913524) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105565) (lf 16845537300) (lf 2105565) (lf 2105565))) (node (node (lf 29139004465171) (lf 136347495333899) (lf 999917874599149590) (lf 29139004465171)) (node (lf 12685107357) (lf 105564659515436) (lf 12685107357) (lf 12685107357)) (node (lf 15504007331) (lf 900825484362317888) (lf 15504007331) (lf 15504007331)) (node (lf 3440925) (lf 16845684774) (lf 3440925) (lf 3440925))) (node (node (lf 121506572181645) (lf 119855827861590) (lf 7453277332776530870314) (lf 121506572181645)) (node (lf 125907571876035) (lf 704596) (lf 125907571876035) (lf 125907571876035)) (node (lf 136355080093896) (lf 9150611993433217990732) (lf 136355080093896) (lf 136355080093896)) (node (lf 3359067) (lf 6125012661583527231496) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630585349) (lf 105557411430411) (lf 972867688861040652) (lf 4630585349)) (node (lf 1400875) (lf 126450682724376) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 8265123224305089069100) (lf 5302214727) (lf 5302214727)) (node (lf 958517) (lf 1130488177992351752) (lf 958517) (lf 958517))) (node (node (lf 385035) (lf 15436144742) (lf 107762072190996) (lf 385035)) (node (lf 864788446912544912) (lf 85767544537116) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 69825364451415) (lf 1035947767908483124) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249067231) (lf 1130514567211335702) (lf 17249067231) (lf 17249067231))) (node (node (lf 84023517438318590189256710) (lf 1026922976333217803) (lf 7305658338692754096160) (lf 84023517438318590189256710)) (node (lf 2089147) (lf 704564) (lf 2089147) (lf 2089147)) (node (lf 128108474179749) (lf 8486484164185122619456) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375405) (lf 16845766704) (lf 3375405) (lf 3375405))) (node (node (lf 1319071) (lf 1117012562409111563) (lf 118760410644548) (lf 1319071)) (node (lf 56630687883331) (lf 125358956118106) (lf 56630687883331) (lf 56630687883331)) (node (lf 892973) (lf 1117012562409111636) (lf 892973) (lf 892973)) (node (lf 3539297) (lf 7231871349203642138632) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1105927) (lf 139647305891864) (lf 107761535320076) (lf 1105927)) (node (lf 59926672416781) (lf 981896874993221656) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107619411) (lf 1116987273641803820) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 1130525561388253192) (lf 2039929) (lf 2039929))) (node (node (lf 1695903) (lf 918828887084204043) (lf 7231844335302459260950) (lf 1695903)) (node (lf 1387172460461588500) (lf 8412634117704157593628) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 9371954918371161129118) (lf 139646433312820) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3293443) (lf 16845586458) (lf 3293443) (lf 3293443))) (node (node (lf 102815008792731) (lf 1116998268757737483) (lf 999917875270238240) (lf 102815008792731)) (node (lf 17248559265) (lf 12483117114) (lf 17248559265) (lf 17248559265)) (node (lf 135805726957799) (lf 981894675970031688) (lf 135805726957799) (lf 135805726957799)) (node (lf 3440955) (lf 1130531063107223622) (lf 3440955) (lf 3440955))) (node (node (lf 106113677910173) (lf 136347495776267) (lf 122058944790596) (lf 106113677910173)) (node (lf 1477237857281687620) (lf 16643981418) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 140203773452495) (lf 1035947767908483158) (lf 140203773452495) (lf 140203773452495)) (node (lf 3539307) (lf 7305793433487435923464) (lf 3539307) (lf 3539307)))) (node (node (node (lf 109960827576454) (lf 85767678558219) (lf 7305604288900155785236) (lf 109960827576454)) (node (lf 8707709976289488486564) (lf 1117015860944044056) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15034163400) (lf 1116998268757737524) (lf 15034163400) (lf 15034163400)) (node (lf 2056315) (lf 1103464382010146836) (lf 2056315) (lf 2056315))) (node (node (lf 792721505079361672) (lf 109955995041803) (lf 118759605059606) (lf 792721505079361672)) (node (lf 16711688377) (lf 1144000075715493916) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564942040) (lf 1116994970223018042) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211535) (lf 1103509462792863776) (lf 3211535) (lf 3211535))) (node (node (lf 1279039888305635348) (lf 1144026463994478603) (lf 127554355527716) (lf 1279039888305635348)) (node (lf 6644392003) (lf 13422477384) (lf 6644392003) (lf 6644392003)) (node (lf 1908841) (lf 1144026463994544204) (lf 1908841) (lf 1908841)) (node (lf 3293511) (lf 6051162634893771505672) (lf 3293511) (lf 3293511))) (node (node (lf 3422871587) (lf 981870486713761816) (lf 3422871587) (lf 3422871587)) (node (lf 1663051) (lf 837764095804915756) (lf 1663051) (lf 1663051)) (node (lf 958563) (lf 8412724223781565628506) (lf 958563) (lf 958563)) (node (lf 3539321) (lf 5682263784414951669772) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1597575) (lf 85771235328024) (lf 7305604284502109274124) (lf 1597575)) (node (lf 125355399856260) (lf 16643981336) (lf 125355399856260) (lf 125355399856260)) (node (lf 121509793849541) (lf 981879282807242796) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023635) (lf 1117018059967381604) (lf 2023635) (lf 2023635))) (node (node (lf 95118293049477) (lf 1106004) (lf 93468420816916) (lf 95118293049477)) (node (lf 16040452263) (lf 6862963500321660567580) (lf 16040452263) (lf 16040452263)) (node (lf 9224371956382669815962) (lf 7114227764) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2007229) (lf 1130488178931875862) (lf 2007229) (lf 2007229))) (node (node (lf 29138736029701) (lf 864793392096739386) (lf 7305631313796454940698) (lf 29138736029701)) (node (lf 864795044787617948) (lf 11543429164) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 57731139018789) (lf 1008911876090396736) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178785) (lf 1130512369530224682) (lf 3178785) (lf 3178785))) (node (node (lf 8117414157133615939724) (lf 9060565078) (lf 12349423658) (lf 8117414157133615939724)) (node (lf 125907571875973) (lf 15435874388) (lf 125907571875973) (lf 125907571875973)) (node (lf 109412288176133265261609034) (lf 1144026463994724428) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3490139) (lf 8781343808202534502408) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630814725) (lf 9060384792) (lf 828755799320117260) (lf 4630814725)) (node (lf 102815948431523) (lf 102261695397912) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731143) (lf 9150566939844758159404) (lf 7449731143) (lf 7449731143)) (node (lf 8523817079) (lf 1130496974085505032) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187979) (lf 868363) (lf 111060607123476) (lf 1187979)) (node (lf 3959857203) (lf 1116978477548339228) (lf 3959857203) (lf 3959857203)) (node (lf 105785658228184424664121374) (lf 1026943867054456884) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17249067257) (lf 1103509462121775126) (lf 17249067257) (lf 17249067257))) (node (node (lf 18143619768341) (lf 1116994971498381370) (lf 118759605141536) (lf 18143619768341)) (node (lf 2089119) (lf 15435874356) (lf 2089119) (lf 2089119)) (node (lf 9003056068993060733092) (lf 8486511185782886891584) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522861) (lf 1130534360165761072) (lf 3522861) (lf 3522861))) (node (node (lf 14966579355) (lf 1026943869671735392) (lf 13557497930) (lf 14966579355)) (node (lf 127007083520195) (lf 139652607492186) (lf 127007083520195) (lf 127007083520195)) (node (lf 15906676941) (lf 1144037459110920276) (lf 15906676941) (lf 15906676941)) (node (lf 3424613) (lf 8781397851398063046664) (lf 3424613) (lf 3424613)))) (node (node (node (lf 581639) (lf 774704907143184412) (lf 8781559983183671934988) (lf 581639)) (node (lf 11068532857727317475340) (lf 125351037141016) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 46734814781461) (lf 981886979388424244) (lf 46734814781461) (lf 46734814781461)) (node (lf 206716307144808) (lf 1130484879725854732) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1140957193) (lf 981879286095626284) (lf 8560009908611962896406) (lf 1140957193)) (node (lf 1515687) (lf 981870486714220572) (lf 1515687) (lf 1515687)) (node (lf 23623114846) (lf 9150449853951027707962) (lf 23623114846) (lf 23623114846)) (node (lf 3514795) (lf 1130493677161185312) (lf 3514795) (lf 3514795))) (node (node (lf 120409073885339) (lf 1026930675263766600) (lf 972870989006585892) (lf 120409073885339)) (node (lf 106115288670369) (lf 112163071557696) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526599) (lf 109958277021768) (lf 131407143526599) (lf 131407143526599)) (node (lf 3350935) (lf 1130525565817438282) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454621) (lf 139647305891946) (lf 122059079008326) (lf 123708011454621)) (node (lf 128107668906183) (lf 918828887084269612) (lf 128107668906183) (lf 128107668906183)) (node (lf 131407076245678) (lf 1035951066443415638) (lf 131407076245678) (lf 131407076245678)) (node (lf 3441009) (lf 7453376393276635529224) (lf 3441009) (lf 3441009)))) (node (node (node (lf 221195) (lf 1116978477548142603) (lf 6125039689778361270292) (lf 221195)) (node (lf 8707709976289488437388) (lf 139646433312792) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1794139) (lf 109958276907060) (lf 1794139) (lf 1794139)) (node (lf 1007675) (lf 720657312494387220) (lf 1007675) (lf 1007675))) (node (node (lf 1812127763) (lf 9328820276) (lf 8560172038198548529174) (lf 1812127763)) (node (lf 1414197357163462698) (lf 9371927859933582409756) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1153045214564909216) (lf 8486484160886587736122) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3162391) (lf 1130500274499485732) (lf 3162391) (lf 3162391))) (node (node (lf 88521223397525) (lf 123154362794068) (lf 96768163708966) (lf 88521223397525)) (node (lf 15235326147) (lf 126457259802696) (lf 15235326147) (lf 15235326147)) (node (lf 7047274569) (lf 1117004865827684428) (lf 7047274569) (lf 7047274569)) (node (lf 3375437) (lf 76974940848136) (lf 3375437) (lf 3375437))) (node (node (lf 12013838499) (lf 85769020735512) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385855918090) (lf 864785692092792876) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974931) (lf 9371954915616207143002) (lf 974931) (lf 974931)) (node (lf 3391869) (lf 6272559594774731063308) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 286731) (lf 3539325) (lf 81373255860236) (lf 286731)) (node (lf 12013887651) (lf 12482723864) (lf 12013887651) (lf 12013887651)) (node (lf 8043708269824413548682) (lf 9371810775139363586092) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811091) (lf 9371981937213971415130) (lf 811091) (lf 811091))) (node (node (lf 1400971) (lf 1105972) (lf 7453205263087864905748) (lf 1400971)) (node (lf 3154468903) (lf 109961632350236) (lf 3154468903) (lf 3154468903)) (node (lf 12765696388194831515674) (lf 1008918473160097844) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 208915397509228) (lf 792714906532446228) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10403111059) (lf 119856096297012) (lf 111060741341206) (lf 10403111059)) (node (lf 12550824107) (lf 1035913683316555804) (lf 12550824107) (lf 12550824107)) (node (lf 6778806339) (lf 9150611983537613340730) (lf 6778806339) (lf 6778806339)) (node (lf 3408153) (lf 1130496976098770982) (lf 3408153) (lf 3408153))) (node (node (lf 121506572230797) (lf 9329000532) (lf 14496874534) (lf 121506572230797)) (node (lf 15235375299) (lf 13690912844) (lf 15235375299) (lf 15235375299)) (node (lf 136904835916005) (lf 981896876067078220) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424597) (lf 5903633718300100444168) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597587) (lf 94567328481304) (lf 828750301761896460) (lf 1597587)) (node (lf 1324114368157466630) (lf 981879282806915096) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1062970472097464516) (lf 1144008871808499756) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1859795) (lf 9372063008604333998182) (lf 1859795) (lf 1859795))) (node (node (lf 7526974222789667537028) (lf 15033491552) (lf 8560081965106489327636) (lf 7526974222789667537028)) (node (lf 4362477585) (lf 774704903586414620) (lf 4362477585) (lf 4362477585)) (node (lf 15101304989) (lf 125351037157428) (lf 15101304989) (lf 15101304989)) (node (lf 2089087) (lf 1130494776001740822) (lf 2089087) (lf 2089087))) (node (node (lf 85771907383428) (lf 102263910203450) (lf 96767358402586) (lf 85771907383428)) (node (lf 1581231) (lf 136350985551916) (lf 1581231) (lf 1581231)) (node (lf 107598678076771388835266596) (lf 981890277923536960) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162407) (lf 101166881873968) (lf 3162407) (lf 3162407))) (node (node (lf 2214846487) (lf 139647037456470) (lf 107763951239216) (lf 2214846487)) (node (lf 1026930679425286276) (lf 15033172054) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941613) (lf 7114244180) (lf 1941613) (lf 1941613)) (node (lf 3318163) (lf 972865489569316872) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 119856096296984) (lf 828759097855049740) (lf 10000375941)) (node (lf 837764100167843978) (lf 109956800512024) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14966972615) (lf 9150593961442522431532) (lf 14966972615) (lf 14966972615)) (node (lf 7986798679) (lf 1130512367248523272) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302667) (lf 17046757502) (lf 999917874464931860) (lf 1302667)) (node (lf 1466515) (lf 837755299711893532) (lf 1466515) (lf 1466515)) (node (lf 140202833862863) (lf 125351439925300) (lf 140202833862863) (lf 140202833862863)) (node (lf 17248821441) (lf 1130500273828397082) (lf 17248821441) (lf 17248821441))) (node (node (lf 1261025489527668744) (lf 105562445086784) (lf 8781532972581023940640) (lf 1261025489527668744)) (node (lf 21475368992) (lf 109963645616186) (lf 21475368992) (lf 21475368992)) (node (lf 61029942616103) (lf 1144019866924957760) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391797) (lf 138003608961118) (lf 3391797) (lf 3391797))) (node (node (lf 35736342732825) (lf 1117015862219309152) (lf 15973417070) (lf 35736342732825)) (node (lf 1035941177416278150) (lf 126459138850916) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7449960551) (lf 1117019159478976596) (lf 7449960551) (lf 7449960551)) (node (lf 3408231) (lf 96766150443016) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1122313) (lf 837755301926486044) (lf 82473304375316) (lf 1122313)) (node (lf 130303739125901) (lf 119852807929880) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232641470535) (lf 918839882200645684) (lf 52232641470535) (lf 52232641470535)) (node (lf 141303956185305) (lf 1130496974353940492) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3288604689) (lf 1144008872681259052) (lf 91269531746326) (lf 3288604689)) (node (lf 16577405079) (lf 1144000075715477532) (lf 16577405079) (lf 16577405079)) (node (lf 123710025212121) (lf 8043699252721969889338) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260681) (lf 1130512368859136032) (lf 3260681) (lf 3260681))) (node (node (lf 8043618172539877081226) (lf 112155958018059) (lf 8560081973902582349860) (lf 8043618172539877081226)) (node (lf 1597507) (lf 125357211287616) (lf 1597507) (lf 1597507)) (node (lf 135805189808295) (lf 9371981927318366765128) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506497) (lf 16443572328) (lf 3506497) (lf 3506497))) (node (node (lf 1008911880453079184) (lf 10469212184) (lf 15571026024) (lf 1008911880453079184)) (node (lf 128106595131529) (lf 1035922479140732972) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944113) (lf 1117018059967332438) (lf 7449944113) (lf 7449944113)) (node (lf 3252619) (lf 8191264170624869285896) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 6051207673089068548108) (lf 1106053)) (node (lf 55528894341157) (lf 688152) (lf 55528894341157) (lf 55528894341157)) (node (lf 981897982089117834) (lf 9371846803936382615596) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023669) (lf 1026943867457142880) (lf 2023669) (lf 2023669))) (node (node (lf 80999653353768227677749252) (lf 12483387450) (lf 8781370836397368541204) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 119857237147676) (lf 11879702695) (lf 11879702695)) (node (lf 122610245066907) (lf 1117004865827602484) (lf 122610245066907) (lf 122610245066907)) (node (lf 2056381) (lf 9933070356) (lf 2056381) (lf 2056381))) (node (node (lf 14161240211) (lf 126452897726516) (lf 122055857782806) (lf 14161240211)) (node (lf 9224218816401005428890) (lf 9372062967922403770396) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15369789635) (lf 1144016568390074426) (lf 15369789635) (lf 15369789635)) (node (lf 3162395) (lf 1130512369261789222) (lf 3162395) (lf 3162395))) (node (node (lf 103914654638221) (lf 139647037456468) (lf 1044953871946678310) (lf 103914654638221)) (node (lf 55530505183301) (lf 13691076684) (lf 55530505183301) (lf 55530505183301)) (node (lf 1117020816129425608) (lf 9371954907919625748556) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359063) (lf 82472499068936) (lf 3359063) (lf 3359063)))) (node (node (node (lf 872488965) (lf 102258473893899) (lf 972865489837752332) (lf 872488965)) (node (lf 15503515811) (lf 109955995041816) (lf 15503515811) (lf 15503515811)) (node (lf 8707854107422429315212) (lf 94565114232876) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 991349) (lf 1103463281693196296) (lf 991349) (lf 991349))) (node (node (lf 139275) (lf 15301927012) (lf 118759605043220) (lf 139275)) (node (lf 864788446912544912) (lf 9371720694350722990108) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 69825498701915) (lf 139646433148980) (lf 69825498701915) (lf 69825498701915)) (node (lf 1720444884832141406) (lf 1103489670912180246) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 10470203524) (lf 981886979388424203) (lf 999917874867585050) (lf 10470203524)) (node (lf 17114341535) (lf 13422362676) (lf 17114341535) (lf 17114341535)) (node (lf 130307497681093) (lf 1144019866924793920) (lf 130307497681093) (lf 130307497681093)) (node (lf 3309863) (lf 11812118576) (lf 3309863) (lf 3309863))) (node (node (lf 6375596055) (lf 1008926172627337306) (lf 130853695766576) (lf 6375596055)) (node (lf 56629748359235) (lf 16643981398) (lf 56629748359235) (lf 56629748359235)) (node (lf 7315742765) (lf 1026940568519524436) (lf 7315742765) (lf 7315742765)) (node (lf 3440993) (lf 6493992579054663139336) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221666949) (lf 136348502523928) (lf 8560081960708442816524) (lf 13221666949)) (node (lf 26941055131661) (lf 1026930672914726936) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 9371972904725949218860) (lf 1728595) (lf 1728595)) (node (lf 17114783975) (lf 16845438984) (lf 17114783975) (lf 17114783975))) (node (node (lf 1433735) (lf 837764092583575563) (lf 6125039690877872898070) (lf 1433735)) (node (lf 1387172460461703204) (lf 8043681221830785957916) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1144037465621479630) (lf 1117019159478976564) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3195139) (lf 909811794976522266) (lf 3195139) (lf 3195139))) (node (node (lf 50031738740763) (lf 981890281211904064) (lf 122056528871456) (lf 50031738740763)) (node (lf 12953526449) (lf 123157785346106) (lf 12953526449) (lf 12953526449)) (node (lf 108203214782563847118798886) (lf 9150503904843137646664) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522869) (lf 16845946950) (lf 3522869) (lf 3522869))) (node (node (lf 87045020344130017658339344) (lf 125351439925259) (lf 1071978769453793374) (lf 87045020344130017658339344)) (node (lf 40136939708425) (lf 15435907174) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927727) (lf 1144050653250650196) (lf 7449927727) (lf 7449927727)) (node (lf 3441003) (lf 118759604944904) (lf 3441003) (lf 3441003)))) (node (node (node (lf 79174032212100) (lf 85767544340491) (lf 6272586620770541846548) (lf 79174032212100)) (node (lf 103915460010125) (lf 1026940568519524376) (lf 103915460010125) (lf 103915460010125)) (node (lf 12618104422856248672278) (lf 1008911876090232884) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445854497302812360920) (lf 1130514566540247052) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10805715081) (lf 105557411659787) (lf 891813891356016662) (lf 10805715081)) (node (lf 1368215) (lf 1035913683047989276) (lf 1368215) (lf 1368215)) (node (lf 141302345490593) (lf 981886979388637242) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244301) (lf 118757994176544) (lf 3244301) (lf 3244301))) (node (node (lf 15944730714125) (lf 112157300195339) (lf 108862657576996) (lf 15944730714125)) (node (lf 5033746499) (lf 139650862661696) (lf 5033746499) (lf 5033746499)) (node (lf 9076843046387410583718) (lf 1035940071327039564) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211591) (lf 134705745428584) (lf 3211591) (lf 3211591))) (node (node (lf 2885984291) (lf 918820090991050776) (lf 1071978771601277022) (lf 2885984291)) (node (lf 1044945627757707400) (lf 837764094328520748) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 202317522370608) (lf 136347495776342) (lf 202317522370608) (lf 202317522370608)) (node (lf 3449251) (lf 999917873659625480) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597573) (lf 1105931) (lf 6272586616372495335436) (lf 1597573)) (node (lf 125905692565637) (lf 15301640216) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495254455082893324) (lf 918828889097732140) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 2007219) (lf 1117015860944126048) (lf 2007219) (lf 2007219))) (node (node (lf 95118293082253) (lf 13422911560) (lf 6494001592850987663380) (lf 95118293082253)) (node (lf 1433771) (lf 136349911810076) (lf 1433771) (lf 1433771)) (node (lf 9224371956933029675162) (lf 123151745450036) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105533) (lf 134704671129620) (lf 2105533) (lf 2105533))) (node (node (lf 46732801122323) (lf 136348770959412) (lf 6272613645666841002010) (lf 46732801122323)) (node (lf 12953559213) (lf 109962706092076) (lf 12953559213) (lf 12953559213)) (node (lf 1035953273856082082) (lf 9371846814931498893376) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473693) (lf 1130525563401519142) (lf 3473693) (lf 3473693))) (node (node (lf 6936696433977169445004) (lf 119852807929867) (lf 972874287944171562) (lf 6936696433977169445004)) (node (lf 125907840311491) (lf 14630469716) (lf 125907840311491) (lf 125907840311491)) (node (lf 136355080077512) (lf 1035940071595622476) (lf 136355080077512) (lf 136355080077512)) (node (lf 3391835) (lf 6272586614173472079880) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409392645) (lf 105562444922904) (lf 8560027917512914272268) (lf 1409392645)) (node (lf 58827831877675) (lf 7113965592) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 8412697176895033917484) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 1130491476527284232) (lf 2040053) (lf 2040053))) (node (node (lf 253959) (lf 15435874315) (lf 108861583835156) (lf 253959)) (node (lf 105564995960976) (lf 1026906483658752028) (lf 105564995960976) (lf 105564995960976)) (node (lf 69825364451407) (lf 119853881704500) (lf 69825364451407) (lf 69825364451407)) (node (lf 17114783967) (lf 16845553686) (lf 17114783967) (lf 17114783967))) (node (node (lf 10256777031044682629126) (lf 102261695397899) (lf 91270202834976) (lf 10256777031044682629126)) (node (lf 17114292399) (lf 14630469684) (lf 17114292399) (lf 17114292399)) (node (lf 130307497435301) (lf 981890278997311552) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391789) (lf 118759067967536) (lf 3391789) (lf 3391789))) (node (node (lf 14966595743) (lf 1117012563684425818) (lf 1071964475802632260) (lf 14966595743)) (node (lf 98530627489893313900199942) (lf 126458467762266) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693645) (lf 1144034160575987796) (lf 7315693645) (lf 7315693645)) (node (lf 3309923) (lf 7453232278088559411208) (lf 3309923) (lf 3309923)))) (node (node (node (lf 73735) (lf 10469212171) (lf 7453376395475658784780) (lf 73735)) (node (lf 59926403915789) (lf 5772050456) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698569923) (lf 1144008871808679980) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988264583272) (lf 1103509461182251016) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695919) (lf 94567328809004) (lf 7305631311597431685142) (lf 1695919)) (node (lf 1515699) (lf 918820093004709916) (lf 1515699) (lf 1515699)) (node (lf 1144037465621381278) (lf 1144050653250650164) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3318163) (lf 1130525562596212762) (lf 3318163) (lf 3318163))) (node (node (lf 120407194837147) (lf 1144019866924613643) (lf 91270471270436) (lf 120407194837147)) (node (lf 106115557171377) (lf 136351925076026) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777095) (lf 1026930672914825288) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473723) (lf 1130534361642156102) (lf 3473723) (lf 3473723))) (node (node (lf 123705863954589) (lf 136348770959466) (lf 127556503011396) (lf 123705863954589)) (node (lf 119310502125765) (lf 17046683754) (lf 119310502125765) (lf 119310502125765)) (node (lf 140203773452463) (lf 119853881704534) (lf 140203773452463) (lf 140203773452463)) (node (lf 3285391) (lf 107761266884616) (lf 3285391) (lf 3285391)))) (node (node (node (lf 109960827576452) (lf 85771235803164) (lf 84672327663636) (lf 109960827576452)) (node (lf 8707655931444491223180) (lf 1144037459110920216) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16644833497) (lf 1144019866924613684) (lf 16644833497) (lf 16644833497)) (node (lf 1040507) (lf 1130485979774369812) (lf 1040507) (lf 1040507))) (node (node (lf 1204243) (lf 112155286732811) (lf 1044936278686892054) (lf 1204243)) (node (lf 16644571321) (lf 8265123215508996046876) (lf 16644571321) (lf 16644571321)) (node (lf 1013431976714764448) (lf 1144016568389894202) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244303) (lf 1130494776941264932) (lf 3244303) (lf 3244303))) (node (node (lf 1279039888305635340) (lf 9060401236) (lf 130852890460196) (lf 1279039888305635340)) (node (lf 13356277955) (lf 119860189937736) (lf 13356277955) (lf 13356277955)) (node (lf 7047274597) (lf 981896874993303628) (lf 7047274597) (lf 7047274597)) (node (lf 3408201) (lf 6272523563778688778248) (lf 3408201) (lf 3408201))) (node (node (lf 6644097059) (lf 1008892084880637976) (lf 6644097059) (lf 6644097059)) (node (lf 58829174317131) (lf 9150422824656682041388) (lf 58829174317131) (lf 58829174317131)) (node (lf 958547) (lf 8486511200076538052698) (lf 958547) (lf 958547)) (node (lf 3187075) (lf 5903624713299868942348) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204363) (lf 1105944) (lf 7453178237092054122508) (lf 1204363)) (node (lf 1026915284114751620) (lf 17046683672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886871749) (lf 1008900880974118956) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023603) (lf 1144039658134257764) (lf 2023603) (lf 2023603))) (node (node (lf 112710479093893) (lf 688139) (lf 972870987932844052) (lf 112710479093893)) (node (lf 1958063) (lf 7084324429206577840156) (lf 1958063) (lf 1958063)) (node (lf 15101305051) (lf 136347495596084) (lf 15101305051) (lf 15101305051)) (node (lf 1941725) (lf 1103469879702585366) (lf 1941725) (lf 1941725))) (node (node (lf 46732801155093) (lf 864793387331960843) (lf 87971265249306) (lf 46732801155093)) (node (lf 1581243) (lf 119858310889516) (lf 1581243) (lf 1581243)) (node (lf 59930162274341) (lf 1035933474257272896) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244321) (lf 1130514568553513002) (lf 3244321) (lf 3244321))) (node (node (lf 8117414155484147122316) (lf 7114244107) (lf 8781541985277836836906) (lf 8117414155484147122316)) (node (lf 125907840311429) (lf 868436) (lf 125907840311429) (lf 125907840311429)) (node (lf 109412288176133265261609002) (lf 9372062994310682837068) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539291) (lf 828750301493461000) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9463472261) (lf 5637341195) (lf 7305676342096147333132) (lf 9463472261)) (node (lf 102816082649251) (lf 105558753935384) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449862223) (lf 9371927868729675431980) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 1103478674856214536) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187975) (lf 1138794) (lf 14496727060) (lf 1187975)) (node (lf 3557187619) (lf 1144000075715215388) (lf 3557187619) (lf 3557187619)) (node (lf 105785658223678075989245982) (lf 123152416636980) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 17249067233) (lf 1130534358420930582) (lf 17249067233) (lf 17249067233))) (node (node (lf 13745439023113) (lf 1144016568389681163) (lf 1044936279357980704) (lf 13745439023113)) (node (lf 1144019870952046750) (lf 868404) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 9003074083391570215076) (lf 1008911876761583680) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178801) (lf 2007224) (lf 3178801) (lf 3178801))) (node (node (lf 1302679) (lf 1035951068658057312) (lf 118760813297738) (lf 1302679)) (node (lf 127007486189767) (lf 125359358771296) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906676909) (lf 125351439925332) (lf 15906676909) (lf 15906676909)) (node (lf 3457381) (lf 6494019600652427411464) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1122439) (lf 85770967089180) (lf 14496661516) (lf 1122439)) (node (lf 11068532859376786243596) (lf 126450682986520) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1531287650685304900) (lf 1026922976333217844) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 141303956300009) (lf 1130485979237498892) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 2214731789) (lf 1008900883859898412) (lf 6272631657866327261206) (lf 2214731789)) (node (lf 1515671) (lf 1026906483659014172) (lf 1515671) (lf 1515671)) (node (lf 193520556818464) (lf 7527172404258653405242) (lf 193520556818464) (lf 193520556818464)) (node (lf 3383707) (lf 1130496975696117792) (lf 3383707) (lf 3383707))) (node (node (lf 120409073868947) (lf 109960223342664) (lf 8560054952304818077732) (lf 120409073868947)) (node (lf 141300197695665) (lf 12885590080) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526567) (lf 981894677043822664) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375425) (lf 1130534361910591562) (lf 3375425) (lf 3375425))) (node (node (lf 864779649745649808) (lf 1144050653250650119) (lf 127556637229126) (lf 864779649745649808)) (node (lf 119310502125705) (lf 94563637559340) (lf 119310502125705) (lf 119310502125705)) (node (lf 139654017433774) (lf 123152416637014) (lf 139654017433774) (lf 139654017433774)) (node (lf 3457393) (lf 108860778528776) (lf 3457393) (lf 3457393)))) (node (node (node (lf 352267) (lf 1116978478823964700) (lf 6272613642368306118676) (lf 352267)) (node (lf 1433647) (lf 94568469331996) (lf 1433647) (lf 1433647)) (node (lf 52232909840411) (lf 1144024264971190324) (lf 52232909840411) (lf 52232909840411)) (node (lf 2089211) (lf 1130491477332590612) (lf 2089211) (lf 2089211))) (node (node (lf 10134659219) (lf 9060401204) (lf 8781532967083465801750) (lf 10134659219)) (node (lf 1414197357163462682) (lf 9150593952646429409308) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1153045214430691488) (lf 981886980462428218) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3227927) (lf 138001058660388) (lf 3227927) (lf 3227927))) (node (node (lf 88521223397517) (lf 123154631229524) (lf 12349390886) (lf 88521223397517)) (node (lf 13624729795) (lf 13422641224) (lf 13624729795) (lf 13624729795)) (node (lf 8121032805) (lf 1144026463994560588) (lf 8121032805) (lf 8121032805)) (node (lf 3457357) (lf 828743704423596040) (lf 3457357) (lf 3457357))) (node (node (lf 15235063971) (lf 1116978477548142616) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385788735498) (lf 864785692227010604) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974899) (lf 1026940568922259546) (lf 974899) (lf 974899)) (node (lf 3416479) (lf 6493920523659648335884) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p32129 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x152c11552f780b64b14114854b1e391b4696f829700b60a143688e491e3e039403f92f69c5b1f9c39546d182d24b7c14b80d7036a0b7c14286d125e64c149a046d1810205a40da805b050a38b405d86f70da61bfc39593431d524c5c368817d266d4d0e02d828525894cde7548e831c7a04fc0994e2d81ca03847164f01a66e3c029a0d30700b602ec37b86d30e564b1475493170da23c7a99fcb290b922c9277cc253049e3be276ec05f1dda06d41a880ef03be01bc3ba801325513986347868d002600fc021804125b64bb4730819d1dba39fc760816f04a629fa372c7e70dc94cf63408e4924a2391a999c05b26654cee97f8f149e1f3c449288f0ea61f016405d930f026d4ce6167820505fd1d4640587509ed7179c7b54f558a8e152c7aa53378496093496a8f1ea66b1a049288f4ea607039c0728e368e2318d4167929f0cb11b4604086810cfe4c0c76280bb0dea1b44388815308fe13647914e63849a398a999c03100d14cc6312861925be0bca376c7f90dd948563068687242a1f8a997c6df0d5d4cb631786df25414cae02480a4a61b4c34395532983ba0d92993c05b2639314e33f8c510b92314a992c1a502da02ec04886f30fee1baa984c083007e0292684c6830cfe342c2e48d088eeb1a3c346803f0082067a36bc7270e5e1b3436b86e10eea4c22991c6f701754c26984806ca6431f9c3b8531f85be3d1a98ec1f304490eee1b7846b07754c6e0128248a6330a5c1244ee1a5e63b82795c681087210f479692511e554b0e04292c2a62f03dc07e92db1d890006034800102651d0604782a90dda1fe43a05315808201ba989c7e70dfd4c462e48a1ea61f1bfc986c7e70ded4c2e0d581ad1d754c2600283b8a60f01f403f8ec4a60b039472753039d8a06ac75453018fee1bf297fc2dd1e814bf6144807f0d0210e42cd8c3b04761cc436886f50176039c760847f1de54bee2e68bd6a5f319fc5928b290ba22c8a927d24f05514bde05d86f725eb1b4c39592c4a5a70a0c02d92d301754b5e96b8726a5e705fc97152f18552493c11152ef8fee1c9a976c68f0d161a0c13c827d010e0a5c97452eb84fa4ba60fd8248a5cf110c26c476d8fee1db2972c1b50d0619fc1488353067d4b4e96986faa5c71a0c34092e1810a059296fc6830cfe06d41a8833ea5bb03a403752db83764aa296cc13300d21bf496bc7f70dc14b563418221810e088291ec08924794b4e11192d18dae1cba967c80d0f9b1ffc3e652cd85224b2e07682b2a5931cbc05d86d70df54b0e34186812585088614b82448437086c00a8220a58f0f9496040b9810a4b0a05bc0b9016e4b160f98222a587041c0b34f5f855202ec39f87f70de53d5e340843b086e3d5c9288f5ea583017c03952bf80c60a6c0fc8232a57b20443efc5ed0db71b6c3ef52bb8d1618843088043008a14fa95cc63d0d5a4ade9018656a56b01941bb83c4a567005c0148218a563190c957c6ad0dbf202436f87fb8ff61a1a956c0f105654aae077806ea5531a0c3409285810a059a102d2850ea1080e10182050c5949b618c84a924d91b7636e87f2a54f072426f52a5813210c2951c14d02e94a8631e8748a53f1fac3a3c7ff0e8d4a76319845108c14a6e32383b308d94a6606b84d6a52f193431b86c505ea19ca94ac4df25271ec436e92918ece0d1a947c749251b202436f87ab09b91ebe26f863308a21ebc3c38460a51707341a3528989ba4a1e3c287ff0f591d2633b86ae8db31d241a386d90ec54a164058744a5070b44921c68724861d2232dc62f0cb5478e1d991e2a5031c543c3c7ef0f0d1e563ca880b0e251c2e36e870aa4ff1e0c93ec80b0f2949ee0ee84fea4f311b43c1878f90161e3a93bc71524eb1fbc3a45273804a009c28b5271895202640ed819ca4df082414c8242a4db076404c819ca43b1884309921ca4d70c643525269852a090a933c6770d5617ac404880b0fb1499626e92638fda1fbc3d752618d7a19c292fc63308a2117a92ec013004e0e8a92dc1fd03f6493292cd24d010e07ec14b8242a4af017c92ac0f100dd494e02f83e900e548961bf9224a4a30224220837f081d36466c885770afe36626c8cd950af63642927c7270fee1cfa187c68306260c3a926c683061d492e33f86c124930c5c35243c180ca0f023b9c7730fae1c02923c0cb01a200aa922c6870f7a490e3f78800a48307f40ff862ca47f019422083c0a47b110c207523b8c92133a91cc0650cde192c1e452378896036291ac10508b548ce252842ca463009c09644e1895e1382917c0ef245b017c03747a18fee1e820f4c4a50861078e0f480c103c548ae31b86490ce548a602f80f100e1489e02f83e700e148960448441080d134e724847f1ca9133e26980d5099d488e34383450ffa1ffc3b052218b82188c30a921f89520c6c352521d8632486e25486a4a43319ec1fc85ad0902485e3438795242b202c3fd521385320912120c2010481484633d85ad07f21682907c62f0cb2148c3f587bb8ffe1eea906c6870e761f84401520b894a1a92904c67b07f2121a903c105021e066a902c62f0c7a19dc2b785730aea171432c86ad24071fa4900c80b101147fe31786410cb547f60878162a3f718bc32d85ff059d47e62da91f7854a17c28fac67b095a115424051f38b6610528f8c2a50b6a096232bc62f0cad) (ReplayFast.packedGroup 6 0x624093470181a6031c34181eb03e6092475446fd81a6177a378c7ff0fca1832004c0090262034c9988eec84571bc43974009801208ac99d46f9809a0492115c1bb034617841158ec71d920d3c77e422b834617840a080e300ae01f407e93451cba1bf4380816902da1fdc3eb8efd0dc21be4396806904560d3c732406980ae01a2732ce6b25f63bfa368c0d501a61b42004c3410282038c0dd81a300ae3d5c77e8ec300fa4d1437e87010fee1f5c37086f9001202ec7328ef700d300cc0344e6581c60304063805700d200b40178e6525f6029478582651dd100260048e6c9dfb06ec0d180c101a6178477e82b71d8d3bf60d185e11e4a05040718057268a1bf43fb86e1265639a401780688bc305040718283000108ae0d180d501a619fc77e81f3050e02ec1158f2b0a86178479e4f579e2a1a3c34681c503760674792c0570282068c7ab93450dfa1fdc37087010fae1cb40a080e30346035406980570cfe00040348283050e0a2c00180331dfa089c9a885430bc23c927abc14101c606ec0d180d300020a0c1438ec726a23b12736c1c31e2d1c0e03f8f2080131a04736400180ae00043d3872f0446002400192d88003015c3748703000110fe21f8f56a61b4c34114535b81a60ada9acd3511cbd10ee340843708763ad49288eb28e671e9c39952e980c206fc09d4efd8d063bf478d808725d14d5e03081c102754d4e03080ff26a54d560309353836604ea9a8c0830d06098c122534f81fe04aa9a6c04904ca07ec10c534b810e2aea9a4d2f7069502de02680b6a68f1b94377534581fa04ca9a1c455095a120a9a0c67f0d064cfe0dd933d85220cfa995c0d3265508e603f8238a54318bc9505339852209d299ac28d04912aee3418aba8ea71ffc3a94e5d80ae038c0d381cf02664c4c38f41658d1e0214340868302ca1a3495481010342022c73f8e5d1cee050c751532b81820ada955c05f00824aaa92ac05f0082495298ec0f3056d4c56026812a8de31e9c378530981da09a415752fd851e0ada97dc08301da09a499552f9a5ca3b1a97bc7ed0ec52aee1008295049128de97b8a37193a046c55d52f7a5ee046408f8ae2a5ef298409089fc8cb3196496fc6870fd61ffc3fe52d38182033498a52c38bbe3afa36ec6dd0f15498e93184dea5772b1c0908cf2a54318f432c5253901a1e5e3ff87968fdb1fbc3f6524f8df602ea7b5ce7f1d9120263c987b310251abe3418b550d022ee433f8bd70cea2eb432284b50d5e20343ff875310111e163ff87849eab18d415e82d09e3b0d3c76445d9a63a150c2ec4f0f8c8a12cc3574f01857a0b3a77cc0850d06091c122802501a64aa276bc1b125e539fe0dc92c29cbb050409f8e7f25e63972404c2ff057a2cfa269c80b10124a82037c67f00de4cfc7b644b989a638d20a7c14f09723b5a037c29f00de3be433f844b0bbd3be63408b1f0cfe2ca458e84b51e8d3ba614082831e0d39b621d84371e1d398e074930880df01bc99d4e61853e1b4633f85de8ba7040496d40b783f20862058c6350da101be73180b10ba60a7c96f92d505421a3c346806f002600fc0208e6125b606740738a03260e4b5405b8a7f1636046c741406f80be19fc03780c50bbd02de14f867f03e602dc9694e638ba60a7c33f8e6301aa177a731c5d3053e4b7c98180b10506016c33f8683067e0d044418f5f016f10cc2ef40b18ba60a7c96f828325aa19fc34181a301621b3419f8341249e02da629cee9034e3ad2369c35101de077a368c2bd2671174e2e98b248d9b068c76f81a5034e3b149618ea88ba73db433f85c9165101ce1508f6d25fe188430c85d318a615cc039803f00864bb496a92f90c233be47318e6680e74bfc30c86210da2174c7b6933b25ee1b3402d80e7050a020405d8c530ae61bdc369872b00be071434586830d0219fc308806f00e6030406180c501d20cfc97682f525aa3dac2c883e70a7e136410c802503d64b6c115854b1e3a39b412792fc98a7017c7b68c531e0201ca629cf6d18a63c061f08f6a98a74aec00b805f25fe1a0c33f86210c3201d406080c3018a0cfc1e182f50b2e15aa366c5d30d9a017c99d92ff1eda1a3434586810c4218642b98c531eb60224207840b002e0de496e84309dcf010c9294c5380be1a3434586830d0219fc06280cb01aa035c037833f002e00fc021804525760bd497684310b2210347aa8f0118a51b3634092511eb5174e3688f6d26760b7c2e986cd087210f499e46cd9eda4cec16f86d10ba6039c3668e3d00fe3b72366c683010e0a5c124802503d64b6c969807d1c69174e07386830ba6021c14b8249004a00a496d86cd260a01f441081411d391b3634084330872103c7ad45d38cfe3b9c3668439087a4cd475a8141143e174c50d4ee780fe20840a08ea88d9b039c02d82850cfe02ec37986f70d9a1b4c370872b1dba3aa40a08069143e286c00185d104493b760f992d28da34cec7b692ff0d0219fc31086191dba1b4498192fb1dd249442b98ee7266f152c5e785c917a54bee02d8285010210e405d86f70da61cac97d8edf260b021c14b8683049207ac96952fb80b60a1433f859b25f64c72368cedd036a4b7c1a880c303be1b4497bc439087a4cd47ad46d1a5be0a5c06b80c900b60a1434086d124a2103c982802725b64c1c05d86f70da61cac97b531783e6)) (q (ReplayFast.packedGroup 6 0x3841298039011d04ce07c813d02651bce13d86d181da0ada366c02707511abe34193348c23002472245d980b2016c75345cb836e13d221ec0c1018a1362207c04324ad0a16043921284ff017c021807083e7021c347868b0d064bac12241cf81aa1bf20d1c03f245d059e01f805f25b90596021922e829f00247274077808a01da05dc0d9003e04ea037c293056d002697f80090d0219fc341806f0112073c73f8167004e103c06b8443067e4cc41a0816480df00243408683039e02140b3802526321a0434181cf010a00240b38013004a39fc393814f0d5e068c7b6876d01764bcc976806f0432184205dc0bb029e1abc366859b18a5068e0048e7f0d0219fc341829f067e4cc41a081f302cb1a0434180850012059c07b92e302d239fc05d816506e606bc77941659d4606a475d40bb8e564bfc05d808900121a0434187270346059c013840f01ae10cc222828502c9068e05d87270d0249440a780570c4218647618ecd1d8e0a0c2ec8f6d0ae610f42a581a3116e4c1205dd2ff0175073e0a78ed48177189430c80bb039e39fc37a9341069e0bca0e7c0e501c6053c97c8ec08177002434086250c3219fc34180bb04fe0cfc1a081cf010a39fc971816726620bcc0b4802501ee0d3c1248e650e01073e34180090cfe09fc19f814f1d860a0c78e8ec6817702ec0a786af039e172c7b641cf8df602ee3688165052e02ec03f80811e3d02ee0a786af0e4e1b440b28297053e1db47b6805701761bcc3fb86e10e5e166c76e8f1082cb1a0434180850012059c07b802525c605a473f80570cfe0cfc998824906820594380807f01761bcc37b87f70fce1c7437f81cf02663a8a368c727029e3b1c7698ec3157610cc21c86d09577053c769808100ae02ec98286f725ea3b12393c14f0012189430c867f0d060a4419f834f1ed60bca2ecc68124a2053c00480570cfe111433a8731004e0de49548ecb1d8e3b347618ec5006a0f3c072806d0dc21fdc39385d88edb3cb478d859b1e791bd600480e301ca3b8437a472f8d021a0c042800902ce040473f8e831d523c1c09f93328e033aa41b98ede86eb1db43704289810a4c6c0b3414f829e039479a814f01c634220a7c14f06ea0a2437dc4331cc110ee219843a8513053c14483759eda1a0433f8bbd0b922ee2144c70115760a0437d807d1e2a0bbc1448eb71cbe397407e81ab06e91bee3808abb050219fc14f807d00ae4b1439787a70df602ec0d68e5d0bbd2aee380829f001219fc341833f0682015c790808715764b541248f15049607ac14192f08e031c0479a4285850a3db2732cee9050e3c2a72fc4491e9d39762258f649c57382c6fc84b31bad342e02781268e031a0c14880090cfe1c02684c0090cfe0a44341833f069e4b947724b09850e4b123bdc7f90ef51f96043828d01b1102e044840a8e7f03b406c46d19cc23db20a7c14f0d0219fc00486d109b11cc6340872d8112103a368c14f0da2053c2258f6d088e188430c867f25fe3c542b993368e030cfc1a78f40850b0a141458f0a8da3111c7a7443f80c60a3c06c42898cfe0a221fec0c501ae0aca1b3c44b05130a742ef41f3889613620a7c6810da210fc0a792511ea61cc4380872d1ee20ff4144843d00fa015c0f9854b06cd1cc6368843f1ee21a040a792511ea610f4791873f087e3c8c0728e2b051a3ce20a7c43f029e1c0607180e50e61053e368843f1ee23d7421c873f1e46166c0a783fd87fa3c5a0a7c6d1087e3dc439f8f2300fa052433f86830e023ce45eb8edd029e2d52380c0090cfe1a0c1488701067d1cfe03e800900ae19fc341808715760a5c96a8f1704920cfc125828b03d60d04111872f0e4e1e9c3fb86fb0e7e02ec15481a50e633ce49728ef2887f4bfc21f872b81c6039479a92e51dd910fe368843f00fa06b43f28f6d0512015c05d86f70fce1cac340873124a23d3c1448057262e3c523f2d2ff1e420a5c79086d11eda1cc4004867f0d0638ac3f2828505160cfc785834f1e191f9634080890d060924014840d08220914125861924a218842b9843f035a01f402b80bb0de61fdc3758b091ce2108405187e50b921734684814d160d1f96346867f0d161a0c21880a31a1619fc3f24e2b81ca03747908f3526a239c2685c14d1a1e171c6854b09805e024a3f2cb0d0b8e2c223b8d30d01751dbe06282b68e6311fc7ad46d18da23d92396d31f26151c061a78f468deb039406e8e688da30a7c23f867f0bbe11147ad46a9853e177a33ac683010e0a6412480290d021114207443b8cfe0a642ef413580ae050409a43ff8182034c15943fd85ba3d1a004d2ff00110dd6235930e86e7050472e423b8de602ea0d1d3071d8a07cc1b34009837e070c00481bb0346034c06380570d063a747538ebb00fa1c0421d823b1d52092401486d11d7e0a2c1b9836701ca03749ac8eaa86e7035406685430a960f247594367a592089211dc00901aa034c33f92c300123a9c14381c31d7610ec38081bb1d3a01f471581a301a6015c34086750cfe1a0c1b38eb508fe166c7058cff0d520bec9988ea301c602ec37a87f90e621dec11d83fd07fe16ec1b9837524290d9e38081bb1d3a01f40d180d5018e015c3409251081e3acc013801706ce0de42a58eb1006a0f3c1dc876f0ee21fe43f386cf0dee003405d80fb01c6037473b8ea31cbe) (ReplayFast.packedGroup 6 0x1edc36d85f0a61b1cf48f8530b8f161ff282ec5ab20b94c1e3c287bb0a42181c22f4489896a12222d0c5a90b4147f62d991fca60b05740cf52ff8f6e1f142d152fb8c4e14ec29c805106f60e8a97cc7a90e691d563aa92751ea94b8e97184608b4317242d052f789464bc297ac7a90ef94bce3d684dca5e3057424b52ed8a2200aa975c4af09094b8e3c587f30cb54b7603e80811eb6114c96cc79925a71e1c23052c98c7a196a962c39908614b0e14b833ea5731fb423085fd0cb549be0e684e4a4d316cc20b52618a22143c015525786261a9291fc6410cb648e697b8346a46f076c0eb80d8a4630a9412d522f824205e2915c7c50f6d48a63a88712a44f1a1c2fc865aa43b1fec15e8751060548563bf879aa4270af418151fd810201ec20b505d810201fc7b25057a5be196a7b8c07d00f6072c0bb4f6b8f321fb432d4f658a0a168a7aec4450bb93d6e22984869eaf1dfc38b4007a646001c1124f53810603ac06c4f4f802608627a3c4a109353cf61bb83d707813ce602580a69e6b102c396837903d11dce026821c87730374072904a86eb0ee41ba806c8777016423583bb0ee604da01bc03700b2037c79a813326021baa79ac171011d3cb631c821c9e5700d407283d300d93c9625381a09e4741742a590569e4300fc0534f1d8372041c0b04f1b8b8210ba27ec0c50186177a27bc4fd0d2a13da78bc29105653c560788045244d3c460b092e1021e1252787c04307d201c2786c04702553c2e0da81e69e0f00cc0364f0188fa134277fc027020604141e485638aba158c3164efda6b6077a16dc2db05ce3bde1c183810c593bce1be83a286b70d8c1ad86a49d3b06d474e435786ae1a92776c33f1dcb0c5476f4ee186a60a4498e4edf85864932765c1c31d953b7609d802707810bc61be83a685d70bc4175862c9dab111c1e44ecb853e48da764c447078d3b1e0df87ee9d83111c1e04ebf804a04aa75dc2bd05f93ade1d385bd246539ae73586ee9d6b155c1e44eb384e209bc3524eb18ea21fea755c37707813aa623581369d4f496c10c4ea386ee0f2274ec18903bd3a0e1bb83c29cef010c91642778ed21a1a139c2770d4209ca738c5b10ef11ace14f86b3067d39b60c780a49cd738b41114e69873216f490e85389ccb14d41d34e6186820dca72fc377074d202e34388078ed20d1a1bec37d06f618b20d6c1ad0475201635e922a90071b7c3554801808248b23ffc7fd0f6213723a0c2830e811fe6969813a8e83038401c82530e811fde3c087fc8fdf03fc09d47e3802e48c23a0c07b0e811dc602d87708fc319dc99746d781be4c9202ec05d0dad0eee21b83ba8faf19dc99647d18c6e48e2099c1a7026504d60d381348bc3069c2f040b18cfa02c225cc00909711f2e02682188f7b19dc95c406d80ae01b2035c05700d5169633c85a48b4319e42d045a38cf2168a2cfc6790b3d167633c859c891319ec24444858cf61212240c67b0901149631885248a4f18c4293415180fa0542111c05b0445024e03d809282a701f40a943b980ba0ee2047c07b011d0ede02e83b6844f016c113422580b60892114c05b045104de02c813687f702041fd409180f60242169c63505a50b4631a82d085ab18d416a44658c661192231c63308c511863198460859f18d416746ab8cee1aaa17ec67d05f9121e33d8486890719ec24143038cfa0c0a180c67d06010bfe33e82fe8cbb18bc32e445f8c66117a356c6770d591ac633b86b08a5318c429445218c621482291c6310a451e463f787908e131fbc38447b38fde1ef23bcc7ff0fc51cde3ff873684771fdc11d46cb8fee1b2a3b5c7f70ef11da63b587688eb71dac3ad474f8ed61d3a39ec76b0e791c6e3b5871a8e1b1dac38647b18f661ec23cec7b30f391e4e3d987928f171ecc3c547818f661e0238cc7b30e311f163f087d08eff1f843bf47bf8fc21efa306c80b0c191ea640587ca8f4f202c3e2475d8eba1ea2285c7a70a151f263d387c88e431f5c39046cf8ff21b3a392c7f90e491a1e40386868ffb201434347e38ffa1a1a3dbc8030d0d1b5640086868c1b1f8c306450b8f6e142a006c6d500191b3e367800c8d971b2c0064b0980b62c2272ec6351e01396633d93429cab19dc78746d3836a1b4a729c08724dd393e04392689c9318dc93044078112101a056c083015902a604180a88a7718e429d440981121022206c089081908ce03182328493021c1244243810e090a122c087048909060438240848f021c12346bb8cfe1aea337c6370cdd125e340849689331a0424c449b8d02126a24ac68109290f0e03283c280eb017c03a40a78106029a052c083014902ae04180aa8277018409d45398c7214e22a0c6390a8114f631c853c8a7f18e429f407180be01c2338c6370ce119ce31b86729c8f02148fe4163810a058a0b0c08502c11276340849c878b01941e243c780ca0f1a357c0870d5d39161bf923e9c83010c9144e3d8012395271dc0091ca538de0048e489c6b00247234e3380123902718c0091c7934260048e3a98a7002471b4abb801238ca3f3c0091c611db60048e348e77002472c472f8d7e1a92395c5bd0d491c9e3f0873a83330394999419783321a8c0cb471d8b8209d2387c5c1084d1c060db84ed03c10f2603283c88dff13b437ec1b709ad1bee2598c288def1fdc38746f580f6))) (q (q (ReplayFast.packedGroup 6 0x5216032806121ae04fc84254838c7a1aaaa40c5c1014610c2a3fc4e308e551f61b783faa8f7033400c816324364a12a3cc7eb28ef1d1c16753e9a7d21972a36c0cd017e079ca3646d9a6c201aa1bac6d91ea9000e005800306e939263248e48a8b30c54a2c546d80c2017ca365475803a003c29983a6a8e716fc92554058c9a0bd4a0253358b7e1a9294ac11f08c9138e40f84e3114e224499a929489c70bd4271547180be3fba271c4e32392034406694710d7a135aa38c0d1019a19cc32484d6a8db51aca368f7f00c2017ca37c13d1f1951b6030946b00be3e7aa35d46b0282050c832546ba10204fc86954699f1e04f47c054678032003c0955465827e43caa30c2f503cd513606680bf03ce0c640f05335914e073444844e3819a513406884d7266a138ca3053358cda470a3d5d3350f55518e2ef8570a8c3033c066806300c21934179940505860cfaa2fc5cd0d5551761a2945b8ed2205299dc31b26755166251815d0335515e0a0814320cd5156a2483a6a89b5134271c81f1142229c44e82f51122073427187ad0f0a5104443485f819e02fc15b481990be2062a29c4a30d49514608f9441289f4f0c7aa544d86565132426c84d10720ecc421544d819a02fc0f3881f00c2017c8798fcd028244eaa25c5bf0a8151260328063288f14342b75445801e006c10e544389ba1e3c3d55441823e4a729dcc69d277150fe1f4807480bb0174112543d837204eaa1dc4a3034150be01f942ea58f0114963543981aa03140f35437891e4a1290dc315243550d61c3862ca86702fc05e8379009e00aaa18c04f075150be0748070a47348e432e542d863606747928101250950ae2228387081150a61fa849895bf48dca0e4a5d8f6e1f142ce4a338f8a1e6a436c86d146627e408f8ade946704640908a5c90db28cc55b811b1931206640c883d024220a242fd42910be047c43654298236046447c40bb80c202ea3cac79502ed509e34183110d49509632786baa4931b1c924542380824b02a10c5050a41507e2fe85ff278d507625384faa83706d49b254178b5212bca0b86070bfa167496786aaa83319fc7b685db853e176aa0bc4af0b524d148f9445d8c0e117429354158d421a7c0ce819b008e02a29ffc50d27fd504e3db877f08354c5e2d885c90a0a4c5c2ce51f3895e12023fbc7f723e550462e385090b39503e18d85c1014609e2a06c395073a00aa366c0130d99502e02580aca81318d49eb47dd8f661f72a03c64b280b1b1433854038ef2180c2304eb78112020c01180111d6e10a2a00c11b25394ffe2c48538a7fb094c81e53fb811202142518498a7f3405420990faa7ef4d9c26f53f5a4021ab29f9c78b08bd4fc6041801f002202149f7c12b033d4fb61078e5ca7d712a421649718b7625c2838d08120e205b4800506f893e41ba9f4c7eb27cf1d1c7aa53e585a24f8e3a787f50cb54f862d688e4a573044495c53df8106021c13c82730b7e4eba9eec7bf0e954f3e18c8083010a4f3a9edc111033d4f6693a8e5ca6334c6434353d7a48639729eac7eb0e8e39729e9c88b041e22ca9e8c5050a4541be044808509861262812c08720de40940b6816f20fd40968378083010e3ff40b59024a79f129c0ee819ca57318bc3fe86d50f164ae24b8c5af12e14f3608f82d1278621029e5c3f909012106229846090574f2c9e6882b024221029e6c11b023223f29e5c81d10c6047c43853c987f2168a9e3c461278b0b449e1c74f0f194f06041801f002202140958196a77f00440108218a77b154431653bb8f6e1b6c2f553b99e5a09ea9dbc5af046e0c0c2cf93b58f8a1d5a3efc7df0f6d445e3db87bf0a4141be0418087010a405c88b817120dd4ece3e2859ea763032405e82b6a75f0044010821ca75b48ac2cf53ab8f6e1b6c2f753a98b5216cc4b853a78cfa1de29d2c5a90b6a23929c6c57f0a45142e33e938c801b142c00653a38b661ff29d0c2bd25054e7e25784828dbb1b74230502182e205ac810539d819202f4159539b8db61eda969d2d30da94e66985845ea72f18bc32b87eb272b1eec3bc86010a4540be0b7902ea7270a541008232a723012c054538f97362e141c78b7284af18d43a3877904ae0b52958c6770b5e1744958538d8b5e08dc3fd875105f9081e10382090c594e2e316820924994e263cb87ad09bd493e03f8281249d4e1e0fc82328d97016c0f686caa70b03cc1ae82aea707190c356538181e64dfe0da80d8883f129420f86a4836f06dc06c537d88920f1a9bdc34726f31d843b187470fda47ea999c5b126654dde26987e8a6eb1414907537388a6120a9b8c5050a4d4dbe02882f0a6db0a94911536b8bda4da636d87f0a4a7494c24153678f621ff29b2c087052e03629b1c10d25094d8636786e2a6bf0144015535d8d7e1aea289c51326b7194c31653598a7e16f42df80aca6a3035c0628233002a01c29a2c79d10261e6c3e285c90b3a17ec3555343867e0c2477642b984da03b405442b18572030c1585341a4ea1d8a99dc4a90146068299bcb410afe2cea99ad2010d554cce2818522a65b114499653318966395426f932f8f62204a996ce5508c21e1c407412f8d8a1a92094c12f002604a2992c5c90d594c8e326866ea63f16c43fd531b8f8a168298cc71b02f14c5e29087b30f9d0eae31a87b687430e8400b83aaa61f) (ReplayFast.packedGroup 6 0x171c6b4485f8b9a17246b2484d8ca614342b447418e823fa23aec0f1056d1d06a3a91da8e67048499646cb96f6163e2c18bca89630e4c1c88b70883b043ca1b43b181d23c821abc62d06fa1454015423b8c7a4adc355422b8402393a0e9c0ef287d066653f8a93041e2a02052c04b014906160f0924903bd03ee078943e80d301d496080c5002e0f02003c5b70a4100060308007221a018402f800728ca0004115806901f63e3c1e5801d001e1b2c1e583cf033206142c7806100be2aec1ab90d9084a1ccc3524199819a02fc03084a903c243620c2c3cb079e163c1e8806100be2aec06680bf00c60d5c87390d922224054815944503c219b4a5190e5068205a43a090ec81f701a4115806100be001c55d94650002074c1e58063030a00c41e783d10286163c3ae8411033203ec8739111202a19b4a5194a9268e43b207dc3cb0b1e018402f8abb0d3e1a54250947b08220f2c031806106ae439c888901521961074732807b295203ec88383b121c906663ae83cb033212c41ab419988220f2c1e7858f0286038c030805f15760344066806300aa0d5c87384250842527c352910721da020421a836f05060664370876b04760fec0d4847d221e1ad426a475d8796007400786cb87460d5a1d7c4a90341061602f800700c23e3a034d4650456018402f80070002074c7c7944d0d461a74350806100be2aec088803107a20d5c888902b21ca4364a2b80e300d21b8437186ed030a527c8764185a5de018403190e703da0a0c11283af0eba40540c290cb00fa03ec365475d82e244022c7c0611d1a3aba115c007293a0f2c000800706ae4264746806100be2aeca3281d30222033c031801d001e006c01883d12222439c336822b21b2515c07183a71cca146487281ed00d21b8c39282130496528c876824d048643aa115c66d00c2018c87390991d1a0074007902b09e643940f6885f21da0394141875d0a660e942c78411084a150c80a82250456024a3aec0e500c2018c873805f1576033405f86a506b2077c73081691cd640521abc061293a0f3c87d4007800252944268983079e3ee4003914309da1d748ea40079f725294a32800113060f3c1e8884d23ae19b41e594b100c6460c0e9813f00120154003875d234e4754a4584e706ad3ee6a5280011306074c09f83cb1f711d760e98983027e1d740004983909a5294a3280012932017c4c14fb9a8aa11ea4c1c66d29412136a52946529362132487c45308bd21361e594a528ca00040e9884d027e007400783a7121e51243328478921f018c02f94b5121e15247dc490f9306047c48754b580be3fb2a59c7850f5a1392a2ac75d09c52136a52946500020f2c00e800f29661994a2a884ca9670f2c23c94a4a6cf1ca4111473386c251121abc35705ed0ec6375836f0d9508e69b384e4826b08e4399924e800f069c07180f903320a0c37086e526024bbc09a83b30762001aa58ce8d1e9552be22d862ca94b52940e9813f103d52b637092ef0451408e0b8816b204552ae3d884e4a94b017c7f4546583a6207c02f8061294a51947c654a580be207c0e99485827e3f32258c01d001e108c1d1400180ca46e4000806523b500060e994a5000212c2735c1ed050639ac880c253011d000642f806500c6440409f8351288a13b48c291a923ba0a0c0728000a20301940309100a8ff0a941a55095a3a20f4c8ef485f86ba217a730c0cd017e51140ef84f109e620660c786a48963074ca5284b10222521440f48178b621a1a258c8191cc252940e98143079601940318061230a44048d481990506476c40b84b09cc32064a5281d300ca018488080f91cc2217a258c1a701f2050c07180550dc21b9c980823b0e4204d40e884db096251fa0c2c0cd017e00640078185212a02929a3d347033120660e98169103152a60b880df0121529e0ee82f6a94b017c0328fdea943524c7f6549d80c2017c7c744b989560344066806100be007400c868115761cc4954846b09722652049c2530125521e28685388ebb11ac42147058eba1c120e9c019001e04ac0e9949d290e5282a51d48b293d52860309066a93f217c1abc35f06ad52760329467216d526e3369499879611e2a4bc74f05a900060d78000a53f195c94f82d0a90f11ac450547587a2479a9f1c1ed04454c9e1439326a13b4ddc9505099803a003c25283a2a12b0c4c0b04f7d8c9219ba746c01d001e18e41d344eb9fca104c7be41d3a8ce074a182d3e31ea907de2ff82d083a7074c03290b683a707dc1e890c3290e229c1e581f7079e3a3402f87e7290e02fc0318061003a003c8609067213242d485f84ed09ce13ac84480e3034e515c7329475074e42543528519006607b403486e30dce1c94390821303a2074c12581690682029418e900702da094483b8305213907de02f8f8083eb07dc0fa860ca92b195c30687e8a90f136ca435493879a3f5aa43c4e3290e0f2c02f847b1fd15246286853aa91f165c2ca850d0a7d522e06780bf0b2e16fc15946d780fa1b5aa43d4870aea522c932865ca91b140c290548b89c62302a44c5350ee5521e1e58065290e51fc8ed548787a20f2c271847b23cd15c63a382d48adb15c430d856ca88b033405f81e69d1b00740078639074e3a3288ec3cf2365399600e800f1cc940ae29a9444a03b407488e816f205540760b8816b2039)) (q (ReplayFast.packedGroup 6 0x4f7416a554f8f62553aaa8c4b30fc1553e25984dc82bf0c54250815f0806057487d84970c4e18ac92c853f052e10841cf8243033a4fbc00d941aaa9b18a492c554b841a14eaaa4c4750cdd551e06981dea73318cc9cc55438c66550c3fe5545998232b472a8cd693db047c4f655378d060c540ae9536a7df02649f755438f1651029e2d3c5288155060e2834aaa7f192435d553d8d7617142ce553b8c7a19dca965539872616b431987fd0daa50f43c087b30832094473050fb89460c5487d5435870a50d2a4bd4970d0d30562d58c14a56f14242e8859c97bb16bc2d68bdca3ab475495b9099062a05749f75537892e18543524d939b2616e42db8c169b27312c2dd8d92982b16bc2d68c14aa6b113c23051d5804a009c8ea5533824253baa98c049014d53bea0f94eea11f0e4c09087fd2a5e0b443c5860b08c541ee2d685ab1b29402e83d908f02da402a0afc45902be125aa97c74d0e9e1e2c343860308c55116a228462aa5b18d482b47af89661ebaa95d30b08c9144e34182c30a2554a61bf844108110fae1f5804507e13b7e0b18edeaa4f19143f055258cf214142d59523a48a148a52ec6790a0a16ac52e552182424b7292bc68324ad547e1ae922d0c215356a6a865aaa3b12d4240551b8c8a12d43f055198cee08e2a8bc4b31ba5545618b812eaa2718bc3188cc893b300044b0495f8002257a4cec99d09662762a88d48f0a81543e1468248aa1b0094013824901ae1cb2a6dc0d301aa536aa85c1bb067d54263cb92f2a427052490954e78b62539aa83c027002e04aaa7dc3991da5007600e94faaa0b18dc36186a4a6934d2432d55038c8237a27b2c5ab1ec954063d487d8a9ff04440a4819ea9fb05540ce54fb81a21cb2a7cc3870e59509635f9424a92b19e4284863f292908161028ebaa74319f431a93a0a9ef1e2c3e054f5888a0a64a6d5121a24217d42fb85a31466121a890c7fb25fe49f489054f3841207ec29d54db849200a439654d3992a536c64e4f6b8c7a3daca6954f187324ffaa77c65b29db1fac3a38785289953ae3058460a7874f0c2305479a8f21972a6dd4db194153a63f6865ca9cf15fc96f54e58fd619720fbc7790daa1fac93a81f70cad538e25a8ddea9c351d423054878b0e521aa6fd30b08c553763ed85eaa8bf190ca2f54dba4a2325aa6cc5cd1b89535e090811f140153562b887eaa9a7114c8f9527f88a63d6c93f845e93d7048408f89eaa9a348b41f752e388a24b8aa67c0170439533630786a4a997006c067824886930ab413e412f8c6e04ba13bc2770691532606981e6a98f171c6e454c5a6ee196a2a6c3b30a99169628485d10b49530e0fd853ea983048494e54b38242072ca59929ca97f033c01554bd88e213d2971c12125c552ee1cc853ea97317243de52e38c824b8aa5bc39b086152d666a8e55195552c62d085c929531f1440886aca94b0e7c10b853ea45719dc91554a3a4ea0b42a50c62f0c66327aa4fc5cd270552763048302a9370e7c2185499841a0b5297fc67925fd524e33b87790fd64a82479c00111e5522e2fc8778a45716842d4922aa9030a3415b547b82421194a3ad3c305a925660008958852b18c4a1e420184020a5412454658ae61642a2ac0c3018209240128160a3c7171c8f1543d8cf216aca1e544d88c2511630582d0a43b19f490e543d8a0a4bfa98cc63302424c62a1bc677285b18f482b54178b62387296fd2df0cb927362d485b113995046320905698c719f433c8c62a77319dc33c8cd4a703072c11c5371894e50b29a2c69927710eee0d783ba9dff112477f4e618b563982049c03901254cce1e89492a4a31724a0b4eb7894a3ada887c5a9268940be1489380891311542444e9d81d63a7276cc4a3221d3b4e25494809d9b16ac9b84107820e50f2762c5a928213b0e2bb933282670164099467580fa1a040408ed324a23b3403f8ec526963b0c33a8ed90c42186481753e18d021a0c71ec1bb25c112e6066805f00ca38d434080d10cfe12e426c8e3c883b06f420e4f7d8d7a3df29a3c5bb27c1090614a8240a133426495b80a8a5e3102c2048029070a4bc412352b7802a005c8eac24301ae10228a1c69f0d261aec30e830b092d44863038486a21f057424c51018d421a7c87dc15d21d7125c315924ca19701f403f9212a133030c062824300521022817c54b0ae622da815c4471e79408e0bc812113093c8633b867b137525b6040899f23ea26ca20bc4171111238631a867d0f6d105e20b88bc91330774a0e44178b4e105c44c48d58b0e19c416e856a882f19e431a808100f61edc3bf8416913318d42d3808100f601fc44c85bf0b7a25bc46a8679245616842d1860911c22546906825a91c30a944a0850b1e41226644c86350b4e01ec03f896d0b8223844e786792046096c1528951245619e403e808100fe16842d189d30c121fec3a88303064a24d2811c6792419226681188830b822262811c5a700fe01ec107825d202b1ce493a873d0c6a0b3c30286869f73071415083649e43248c19289749d5f1f5439e825a9d1b0094009821c9cdb03ac7364e6b8b621482732c6290add017631582f28007000c02e4e6187264dc2727c5a90b6616c46c94d678b6a308a6b2d023205e4482549c6470c821914713458f8b02163a4c1c7990f3a1ecc40985230bf61d2242fc85f1ace) (q (ReplayFast.packedGroup 6 0x57dcaed87fd0f16114c23081112ac20e243fd87a924021e74ac095832c9605241619654ab073634aea8e1aab0357dc3fe87b11c2e38a425784dca5ff57dc31a95db0ffa1e746dd8dcb1ae60fe4ac14dbdac4636f45cb8335182e18d4add92ff0bfa415a69acc01256234d297fcc170c6a56ec36a87ed24ea4e641c4963b25fe17fc31f8e070a1a304297fd5bb2a5936f6b118dbd25fe0cd4ac04c118cba304416756618a1a14f2ac0d581182e595e16184530cf618d43fe95610f161e741c48461022259540a4939f1cb248246f85581982e0b0c229867b0c6a1ff4ab0878b0f3a0e2423081112caa0524ac05655862a595aac0d39f1cb235fa97fc335058619ec31a8d8b0ffa1e74ac08453062a59841fc92090292493411a92ff0bf6182418a9593002a18d436a87ed0cae4a0c2ba81112caa58fab30d53b1b1d5606ac08e18acbb538c24155819b1654ea6dec3352cba36f42dd867b0c6a59841fc95810c6a47cab30c6351b9a18f425787e0acbb36f431a965d066a35d2b2fc1cd0695597633d85bb0ff648046b8863d095e57826dec5bb0cf618d46b587fb24021ea4b2e83351b795976aea8db8ac3b114c1c695ab121e0fe43c2961d25e5596e2558480ab570e3422f84150efe1e22608c20d2b5516ee60885bb0b5a308a608cd710b5e3042b2cd607062a114cb29956108c205241c481112caf58c492c95930a7e0054b2ac69f2c9d581e5ee960717d1594e9cf8f5b19220fe466a565199023254a69cc9d07f2534ab27c19b033e03ac054564d889e4e62b25d39f1eb6367c1fc8e28ac93114c90456478b9217aaa61d4c30486591600a80290745590e33d86791bf159062fe9398ac7f58c492c853aa6b718e4286935a9ed70fe47b555bb8cf256eab1ed2270e9e0b3c30285ff20ad58ee60b953aa73f114c9cf4d8b9b1616b42d78c129b17362c2dd8c44ac0b14442879604ac7357743bc525b862a58c42de85390a760e5c92d9604ac6f17ac6b3c5a91acd47ee22f878d0f161d3c3f991faac6b19ec33c8db2ac6714e42a085110431526e25485bd013e526aa9fd53f1b9958c631485112b25582e095960a82bf16f40af8ed8ac5f020c044842cac5b11449cc562b800220e21abd6292c0a006422d8356ac53009422d95e8ac4f006c105823f01b10d5e31c95e906ae491c0318065019e177c2b95625810a0084ac95623866a5724b10c31f0d91007600e8426ac3f242c4849604a82706840459412ac3b33542578cb6ac37102cb0cc443088a528ab0bc5090b8e167ab0ac67b0cf232dab09cbe3196e31b465a82a50b8e46bab08c4ad1959583e22184d6ac1b583465d84ad195d583625984af1945582e18a95fb036a066ab04c583165d4b7e31792deac0f16ec6465605862a0b24015960382b2564a164c2c9059600aab00c0850106067aaffc1e703394a0e31a9282abfb19e49b655fb8336067c07581e6abf30a9462a55f78cf619e470452278fea489aafac6050bfe54b2af9cc451a7e57c61528344abdf305c6228df91a7e0a9433d9222abdb1fec93e9208abd70fe48f955e98c721a0c16485110c59579e1fc9250ab4b16a4ad25509895a54248fa55e58966578e32295e18b921aaaaefc5d1270557762d485b51875569e2d495a6abb7576c2d685af1831576e62a85bb1b35305e2d48c16abb312cc9469482abaf12cc693545da8ba1ab2aeac3f92b79553629c954d0a81574e33b95d187f21edc3fd87c5240256f2a4cc1112931573e9009562ab9b15bc2b595cb88920f02a78c5bd29e1572631c85bd2435571e2ba85eca3e719e43fd927d095e47ccae2c5fd0fc1570e9208218ab830524243551d88aa5472adfc5c90c8a1ab2adec5c90b3a17ec35653c3a7860b4aaddc6770cf6382aadcc4a3033e066c84c84031ea54f6e31a86d50f6e49d439382d327b60972adbc7270eca0d129edc08b27b556d608881c5033556261079589272d558633d9560ab671d841a555b1ab3605eaad7c5cd2b5b0a942f755ab8aea14f2ad4c4a321f647542de815eab4f16d462a55a58b6a315aa9fcdb32a7e37121abc68300560b241ab52a789664a9aad1c25305a9305e2d985b5182d54fe257945ea9471af4a9f4c4b8b6a16c462554778c8254b29f2d4a30bf218149f2520fa542483c3f5860928ed56863ce959f8b6e1ff2acecc570b72387aacdc6350e2a1c6c93a86872b3318141685517895e545aacbc6530a2a18b2acac20f164d5636313861d2b19564e92682970485528e31794a2ab2318bc82b558f841e2c7aac6c22f0ae519663178658ab17013c1d254a3aa5a1b542ff94a2ab1317fca3c52918e324a4295bc5d1256e4b3c9c155878c6e1a0c161864d0c59530ea618242ab0b083c5cd5265a4ca4a82ac1d1f51b5156063fe879d23ea36aaabfc2a12a8155f622a8da8aaf747d46495579a8424fce9f987c0aaef11446ec5575841e2c52952c4a9254955ce1c9927eaae318cc3bc556fa48a5082ab6c11f08c1530e28894c2aabb1d3caae556b87264e62ab4c39108bd486e341921aaacf16bc3fe5565829208d492655638ba2190c355556188a64e62aafc393260d55762ff82ceaab7047ca7752f1841e549251dc11b1475450e30786130ad1440634f910125e211148a15559846a3d92aabc4b30d5555560e28346aaa718242ce52ed8a8214ec1cf92eca7bb) (ReplayFast.packedGroup 6 0x1e64b0287870a720e244874d3fab761de43fe87db101a1e74a9f8d8b273e35a4712857d1a7d362e7028d371abe30ec2be91f89a7b583c24d4b6f9b16305c69e86790aea18d43bc87db1b8a2dbc8fc8b289b8b19e431a8c170ef21f6cb234d1f9a3e309a6c5cd3d1822362c0af85a9062a057425596312b92199c2de86790b0e176c2c682c32b0e493492c844f046a14fc76483891b8a4e646d58dc923c6356a6e2c67927321724358880d0f9a167c2848b9c9b5b138c25989949b17304469e85870aea04c418a8dc50b5219e431a8d8b0ffa1e746d68b29273e2c7a6d6c6790c6a1de43ed8dad23f22dba6d6c6790ffa1e74958939f176d362e31a8b1b1a3f19e43bc87db1a3e372469285c71ad5347e33c87790fb64ac42e48d1f1ad70a942f64d3d9a7a35ac18a815d2c6230442c682c32b0e530cac984590a66005409596549ad7304469e8c170b0e15d409886352b761de4406953f1ad6052418a96311b5a304269ecc110562161c18a85bd2b92199c3348d3d1b16057479b8ddd0b6a2c9279bc6771a8e315c1528f369bbb58c4161958724b2113c29f83892731362e0988c110b0e57243348d3d0aea0c546c58dc5829258c46d6c3150586564cac38da1804a00a422d4d8b8c6a35acad295dd273e12bc3ce88130b6a517c6284d6bab761de43fe87db0f3a35ac69fcd3f18ad35ae9cf8bb89a7f47e46a34d3d8bb60ac46908c231b9a371415285cd234904c619a81309a3b0e7429e4c45823e4f124e0c62b13571164ac980152c1504c618f81308f4f1e9c3ec4131862a26ac31a8c110262362c4e08d431c32312433c87790fb60a9462282c3183e58fcad49583038a09da622c57523f127060988d8b135618d4608867713821de44068c432bee56a2621c315183f0b0c3269593005258a2609c6771b1630442ba85870ef21fec3ed880d0f52304cad484ab2ac62f02609c5c90bda1e4460995d51869270633b81311b160c544d596310c6a30443bc880d138256a4255945f1c26192c161959329061ac24e0c6352bdd04c64d586351822270433c85a90ef21f6c0988d431392312440782a50aea161c2f6897d8b8e3852098cc110c6a26ac4e083150b7a16a4ae4897d02be12ac098497d862a16f44d5897d058658fa4bed49b182226ac31a89c10cf20c5425485bd0b521de43ed897d0daa1e1c343873d101a5724b1885871d4e172429f92b90712114c2318111033e4e0c2108d3d2bb6310a4bec5a912fa307c68e880f0b920a94ae349c1988a270470c8d3f054a203c33b85b50aea161c3bc8e130fb617342f6480f895216f418a954d073e58bc92d4791854a2d92098d63105861934ac3924d2c7e113c11a822b0b0e19a417985c902621ac4406880f0f9a1e442cf85fb0a1211bc6ee49ab863e0574b2181490c6a26ac6c587fd0f3a552c6b58da11b5a3744aa18a6cacbb521c1ca845a9b5b114c9048483096a35e26d0cd8f2c9237f26b5cdad1ad6482422a8da0aa9718d4b218d8b0ffa1e746dc8df91c32114cb2e49ab82ba590c31a8c11173259942d487790d0e1ff43ed873d0f3a26acaa555db854a576aaa5c15d293612a42de8149010a350c4e48c491bfa0a94b028f5b07ea576c2e3859b1c2a47c42c3954a93570574b3296430c6a16a43fe879d0daa1e1c0a485c91356114c7ad83f52ccd26fe2e484a925620a94aed850d137e5812b33c4a90b7a109c1c48463023e2852b32c15d2c8618d46228d3f2c470a942da9222abb716d42de85ed0aea10b429d808b041a097aa41c5c50b9a384c2c3822f0ad54ae661a8d31054a43aa4d5c08502ba526c4d59605186a34c415295c921d605742de81592b0e14e41cb845aa1d7161c33382b10bb646c270dc7d924021ac2608d6231b7a305c60894a11c363304669867921d5386e19a92b9062a36f40ae96231822528425195a909564ee460b94831c364ee49fb558383865054aa0c0c509ad520e9dc8c9d2906328295cd623182232fc33c94a1182e560a608c31f1821386e0e292b90335304631a8c111c360cd4aed50eb8ef21eb40ae84a3062a08e426e81c50956067487590990931500e25584dd280655043da55dbac4636f4aed95a8ac9719dc33c8e28abb7592c18a815d0956576c25182c32b260054b278111280713743d687852805598e3bc880d0d61592eaed8dcb184a373c69186792bfb0a942e493aa9c373044b1195db0c6a385c33c8779101a0cd46de8e172b52386cafbc4ab0b921ac2afac4430811530e92682972985304619a8c10aa8304443b49263aa82066a913c38d24bd304618a8dbd02ba58c425196232b5212ac9138c171822305c31a87d7184e3734afe8d24a44f18d46c592271a863864afe8c48a44f362c3eb4c118c6a57d4a77922702221d3cb27819f0336012c0e29263182156a60ae84a32b5212626ded6231b7a5284b0395f719725854a088ca2ac2350dc65d55f79b7a57dc64f9623191e3304a50845319a6584490c55f7866a57dab1dc4ab09b955eeb038c8107f21ff43ce957aaa7b12aca9e55f7ac4636f4a5095f72c0e58ec161964aa90717243fd92012905592eb118dbd2942581cb2596150ffa1e2c3ce9658aca7052490b9652ac973204af58ca0ac7750dc66a55f7ac0e5854ac1d4111949560665f8c872c0e5854ae852ff823e21026ded6231b7a2eec19a92ff0c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bee25786faa34b083c9ed50eb858619343c84f59895e12cc5334f37895e575a786c5c91d7f52a4730c5050b3d386e2e4859e84bb083c12e87c38f864f42703c6832716564a4e0c33513823772702c4a302ba475424c4ddd8946057497b849b1b8b070cb074c4b8b52312a6e1c679273136f66e18da31b6f1914aa84db18cf255ba3e1c73d0f8525465f6932d17c11ed615289508e1b1c343da4dad8fba17c26c9c67b0cf237fa6bfc1cd295535be07781a0999b1edc28293b2997f4a2c9a082d09977485c72c4cb78f3a31ba651c4cb0806126264ec0151d7d325e22184d0992b1114a1a872c98fb3d6c639ca330b39305623194f7284110561fc841498230e44ab04be581de01d25b7c3f90726243c93f878902921f14aac924c93570e4cb164909982a364a3c8c6832b2649340128790901f3bdc1e447918052116c10346678c625492294d4f70a51133633c8633248a39820afc015004a35ba098c19b1e1a067200ec15f003a05740988c1111f2327419a95a913563284255880f0b9215d42c396371936573c3ec415f8262057c00e8c1112122f9465f815d099a26ac66195c9101e1724362879121d513360af8683062a00742518c11026232fc5f2863302ba18e419286bd194a5724352845118fa1334637878b08c20444afd415f803a0574098831502be30445f485b50cce57242de86bd27723772333c13102be2fa43418315003a128c60885b50c66057431c89ab064a1af463986a5054a500c63e415f803a05740988c11192a57240af86bd0d8a12ac271880f0cd2161c33385db05622dbc2e491cc992b007419a89ab935656a460884a30d060c5409786c502ba070c26b80c50886505424d83510c3a19c43398c8d8b1a11d2643c58d1ef931f6251815d22021262637c6792acd319e32d92030d59007600e8c672b921af46de4c6b8db61d92633c01d0262305c608961518ce325c319832517ca4db46374c67864a585460b8c6717d2327463986330ef235fc3d685c52c76528a633d61b2c2a319c64a8c8107f23d64abd4c678d7a1924b0a8c170c66319c5f18c6d1afe17142e38cb511ab143446a4c67ac2a305c59884530c660fe46358c672a122f82635d50918d5319e6bf921918871714609c4ab294526fe1528b5e8bdf04f426f43578c5e50da00ec1310bde32fc00e8131137e17bc6de801d0b1a305c18f8131193a18cc5f48cd52b7631cc6bf85cd06ae33322f7c1310bde32c400e8131137e17bc60b95bb0262325465d86330b920c7c5f18d7f18d92f761528b628bdf007409885ef17ba526c6de85bd0732163429c85110a1e587a5eec5ef0262325c66186332b0117be00e81310bde26fe1cc949b0b7a36f418a858d2a9a14e404296052c1a138a2f7cdbd026259443198bdd2b76594c621401d9b7a0c7c00e8587026217bcae48667137d1f7e15287de937f0ac44df8b6f8bb633545f68c7719a20a942e391b0937f0ac42ed89bf17d231cc66682a50b9a46c24dfc5db0b9247a22f7c01d0b0e15d409885ef197e325c6618633182517be60b82b10bb6584c63e8c67190232343198b6e803b56ec0989405190e12a4a4d85bd2c5e00746618cbf18de325c5f28909196216a4319880f0ff61de4343814924fa1f6c39e8f5b07ea26fa00ed405026200745ef8c9d194232546348d670b920a942578e1b0bdd0076a028c870b7a12a4b17801d071256ec0988633194632dc65d8be318da5774afe4d7f854a4eaa651c45308be1e0c93e8ca3095e4e7c2718149101d328ead29560990f328c0988d7f190d362e93e84829aff328c0988c81194604c464286332b7604c4b0387fb0ffa49f43c582c32cb1328e09884112b76581c6518cc3197e325c65886332ba1328e20896072b76328c63ed4d30822581cb0e8d7f18f9328e65d8c950c661ff4aa78ca29aff0fe4319845323e656ac63f4d6f8256593a6adc67b0cf2361a69ac4b328bd04c618f8130938305742518315138104c619a81309a3f593c60fc04b033d2dbe33c87fb0f521de43ed8b6f07f23b148fc8b2296df47e458c4131826226ae0ae83151822128cb1882c31356561a098cb6f06ae04c24cec38d273104c64ce81310c6a304468f8c1e9873503429c4c1fab76305c3fe879d0ef220343ed8315183e05246ad8c391c0e30fc69d85c72b5930e669a95df18721724ad64d5b9afe47cc257939f07f2558c6b74d1fa93616f44ce8b6f026230442d48d1f073258ca68fc3150586589400e8389293616f4add86351b16347c6db89b92c0a371268fd5611a3d0076a4d84a90b7a0074b0285389a3f37246ad857d1a3d362e18a85bd058658fc0a49625293656ec31a8d8b1b6237146d696049b8b14e4ac383892c9936c660e92b11b61362e18a82c32c4a12bc3fe84e30f3a5814241844f2b0d35fe72c8d7f2c9236aa4cecb6f026230441ab899c9a7f1184ada93f686af3044325850d062a18e434182c32b0e0d5c60f81591a7e5974349867108b60b7477b856e9a7f1434ac3864b25f61a4caa44357862a0b0cb12850d0b7a526c29c839706ad2676add8635062a267460b8c1f0ef21ff40a487db101a1e74a9f8d3f1b3a595c7054d3f982e4e7c7028d372b5e30ea4cec315058658942de949b1a7e0e6429c9605133a138a69fc315058616f4b1f81492936589469f8d672b4a5774257939f09c6) (ReplayFast.packedGroup 6 0xce476c9537066e006c880927119460362104ca3324110076266801d0412383c33c8c410b5e137c6ed8e108413007426f84cd0412387419a8e1f0c7a379425994c484130b0c19a82090cf2133400e873d138216bc627863d0df653124e0c9c12a5a54eca81473d803a133419a831502ba128c39e85af1842313c616932d2b6a4cc239ec31502ba564c00d833306620cd46ee844f249a128c00e84cd041218bc33c87fd1b7a1e2c2308111033656e40e2873d1db12706317942d199525463179410899b0b0c26648098cf257b2266c4cd178613344048209066a16ac4a885ab2a7525463188ecd189120262668b388faf12d4615451b901211ba266c4cd0fae146c104801d0cf625446178c4b28ed254631885b91d99205611a87cd1cc11f5e28d82090c6213345f485b90cf650b419a8cd48f8718f4a6244cd8b56082431894370999146e18f8209099a18f433b87c30a361f5c61d85ab2a591f5e2dc88148a37082431e831502ba128c92682350fae54ec2d58c2f180612cc4a8851b213925469bd95b529a91f5e10785b90946057433b8631062a469436a86090f664e323e1c4cd0d4e082431887c317c616e4b0847c38d4e082418a815d09461f0c5f08bdf266256d44a847c3862a05749268235094616e435386770c621de43db87d7101a1f1425594b528523d9239ec4ab27ed17462d59374899b0c7c104862f066a1334add94e6899b08243178335003a133462b959d1d9a3352266c209066a133418a815d249a08d4251862f0cf216ac36a943d0f0e0fd424d8ed9089e12ac69f44cd862a057492682351a4a309c6e68df91942083c3e142098412137c00e83352c9638847088dc10c66387462685af21d6379a104c2c3063e137c1048c471982083c70b8335240647dc318964b062a35042668dfb13821a1c3fd84a90e7a49f48f882351c0a4932266c4df0412311c660820f1c2e480c8fb85d1099a3632104c31f09be480c31883352c9646c416184df17aa18c426f83352c96480c8fb87fb24fa1de44068deb062a2f64aef92b124b636246478d991a5e4e7c69d92f10ca617140a4822b0aea15ac1049592a4b7137c8fb9203066a37ac5ec86312c961fec3bc880d24fa496c0a4939f1caa37628f8c20f23e1496e26f83351bd62f64901964b24b54ac631895eb099a083c65c525b8c620c5492682350ef2203472a84a91bb212bc3f085ff234a5512702c149198e3d6a6f5c4df066a480c318964b1c0a37ac8d8cc590ef2203472a8c309c0b0cd43158ddc9bd7137c5ea815d062a4934ac98015046a137c9018631066a592c8fb86d50f0e128c92d85d11c0a593c2558111265a35f41c987e10bfa118a2e8c4df066a592c90183152c4a34a40ae924d046a564c00a801b24b608241159259094618c49f783332c4e100c7a38ed909563b2c22391b12b1a1744a938deaa4b718c466b8d49041e4c3434352038b7216ac62a51f789be37e46dd83351b9e18c4b2590eb1b51376e31794111bb53cde2dc86310ef21f6c2bf91f68f8715fc3e191f09d9b083cb1e42818b7218c43bc87fb2a4a1f6c3d485ed049a398209ac281026937f60e2947e9bf316e42d58c229b1f18c4a7349c19c2e37ec6238d8f1b19205631890568f57362c3a244df89be00743d58bbe8fb34fd43ec47ab863e137c3d589c1066a38646fc8ddf0c8a12d43a488150ed257ca6c7c6791e6d35e62d586790c62331c52e47ab863e1eaa6a1c64508aa12d492987488f57480c26f8315066a1eac1618d430b5619e431887fb2402496ca8d95d31af1350e2d586790c6237f46f18d8f08aa1fec1fc927d1a851eae26f833524061eaa694c315004a580a3d5c31509520b0c2d586310f5634a4766951b185616ac33c926d8c624db2766c6310cf216ac3fd927d1892378c93684551a87121cab2943c9a5332c461a8dfd24b6083c15285c90e6d1eae6a18d312a3634a239bc5050b5620343dd87370f9a3b3412f87ab0b3949b62d586791986083c663525b9ba256fc6fe521788ea3df2901c31f138125f62e4897ca3e7083c59444df863e137a8f1c1490335475693682b2a363398496786b0a1d71de44068e549e6f0fe4a9c4d3b895e49340a48d3a89bf007462584de9a5f18cc6974d37823e1b54941878729d534be25796629a57047ca4b4cc787ea0a9431886870e7a097c04587b70f7e3b3465dc389085130063bc8a2d8ec251fa26fc4df003a270419a95bb21d605245168c01003a545c19a95bb1976379465385c90c6a598a65dc6451cb21e7440987fd0d5618d42e48cc698030074a8b83352b7637fc6e98cb30b92191431a8802945b37a47018e590f3a1ff431a8cca8f57022c1c483f50851137e8758149138228b46958c010df6137c65d8c2f0b921ac44068797273e306a26fc6fb144e30a461d81cd0c8a17243d584de98032ffc65d8c009a5728b431890eb02920cd44e095bb1a5656ec3fd927d0ef21d846978d371a7757142414d37854a1de440687612cbe299caf18a709a5f0a94b2f8f589a573cdc31887790ff6203493e8d2f1976120c69585fd2bc134be69395e31a6d32ee72c879d10263952516d0eb0c62052419a89c12b7628b465d95bb1a5d28b66198c3f180e28b472c84ad039a4e22697c7790ff61d8493e947f039a29cc72c8a6a997734ec65d8d2ea1d7270418a863721d5)) (q (ReplayFast.packedGroup 6 0x456615682ab01b13e7e35f849f1f3d44062d386d4a1eb192414f86baa1d7497463f50db808201c2834c1211ea9413602783a2a06b132427d4fa7a546300e93b8f54865f15ec601432d865e0cb406c4f9f898613ea7c8c5a90b66366a7c1d0af1f9e04fc87a4f7f84fa09ec15582488693025c1a44e19808a4b026c5c0850106362a705c0850112126a6f8cdf11c3212b47054eed810a021c06380c91dd93d6607480a89e9f150429d850f07453cde06494be8acb15943164f2f863207747924f0d88a6118a766c4ab09f13abe0e1833e9c2f194c2b74e11a58606d40dd819c9c1b144410a853a9c0b04140cf4dfba9e609226fcc0c3299137b60d8928497d306840ce810126292a4e5498be885cf0b9c3164259846e09626f5d46b1f3e51bc7bf4ddd857a0bfa6edcb33165e0e345984dd98cfa19e46874d038cf619f46814dc9846a3aea6dec085010e49326dad19127fa45626c5c0bd018e57fa6a3c0891a8d36266c49197209a09448b24d899b12093412990429b1340d4127915c9af302f406482ae980f056c6034d6989ae12626afc23705f9357602885389aa706ec9424d4f804a3d3a2e9c19d0ba606826a3c3790055351631794929a7f103428783790a7d34ee69d908b1f0605048344d3b9a763e440a190da9a7704f409f8fa69a5f0a5c1244cab99562faa696c02525b534a697482f29a3718d4a504d17853608ca1e1c447078530b6251845902b630b4afa849a985b128c61684970812056c9234d15938255dc6da415782ae125a66bd0f51f9e468c8c085e12279335630e95cc99a7194c624862c98ef31dc5964cc7857a142a660c2f31977042c3164cb78186030419f4cab98ca08dc6694c49858a32aa608c0cf182130fe31794949867312461f84ad186532ae163802a98cf000444a49c98c7a319a4dcc9c9137212b44d34ca381464faa539c635243929a67ac8a6d096a29a2535ca73095a29aa63fc04f025531f6253950498ef39745a24c6f820604143164c578b66550a3d7c11f0f5d315625492c4987712a478d4c2d89461252615c66d23653086797930e9823033419f4c0f812e0672605d23701b2025c9b84c0788b2125a601c5b30cb12fa631f8dec97c7115c2044b6f888e0fc2200d2331e6a100491e43eb87e20fac9164a33841e483a4d5c23507ea168a4c1c2f705e5133627a84ff098e48da0aac5050b39006e18f82c302aa0cd400d95bb1b1d097633c8d8e82ab0c5400d815d099a493411a81550116312c12e47b58ca615aa12ec63104ba260c4d586772a761ed45f449ab8c6233547668c56930715fc33c94b91e6e30cc40ac6410cb109762bf863104ba524c6a3425d8afe52e463b825d180d1e4633b86791b991cde1c98c2a80370b0c00d46ab802204acb00454d841e2c6a28dc5c70a990a063dd94dc82ab34a400e84a7062a564c0cf80150255006e19a801b12122f8cb25831502aa057c4d589c12c9618c41408b6f18410a066cf951b1af9057e18a815d2b260074253815e82ab18c46d48dcf02aa546c6da41559b96373c6d48645062a057492682351e19006e19a81550036007436381dd2c96480c6948631094e0c5414089c1113212ac09881490647362c3fd428186462eea12dc6450a361aaa00dd2030c620a046f78d451c52546c70495f918aa480c00e84a7062a0574ac9924d047e08d400d81d7033a022cadb825a85031e44b259203003a129c18a8ba109061cdc4e085c90502191440a428198620a046964737803a129c69c8c3d1bb20a9432285c91972083c39b86ac850335e49cc851d05011e466f98dcf08a231646a4964b240618c400e84a7054a1e447068c6f0ef21e2c3ce876108c204445198149090e331c1078cd68f230074253831502ba493411a8297003613140eb8ed9033a0fd40458eaf1ec918ee3258ca289070cc4199801a82ab0c7c6168c4b02aa193418a8631003a129c31d847d0c6e1e440a48c03090618c4608951b1ab9120e00e84a71806114c3618471297a19bc25585750906350c4c18c2f041e32aa601c4530cf61b0c31887fb2ac249f41c88483187635a231dcda72a3637320aacc4b185a193431d8453196e141433d847d0c6e007425383150f2205240aa8c7f1806172463e8c4f1a2a302c66382810a3a5582601c453196e300c6074c7f8d86129c23894bd188219bc26c817f0aea110c65d95789807114c65b86c30c6231fca5e84ab180532de1c885812af131fe229867b0c62345c637879d090e331c1078c7e99471b0c2388c1b8b1619ba31dc67b062a328c31d864b196e172440a8c1b0e7a369240ac4b5189e1aac0a4880d102a493265bcc270e7a3722651c67b08fa00743618637062a1e440a48ba30b92313c60d82810aea160433784711aa5313e32284b508aa494c3554c2d863e30b2620c6c308e213fa191c3210646006a616c01d094e312c3618631185a0cc4199801b2b762d8c6208dd71c16191422887e1273212ac1c894bd1abd3106318926d187e30a42e48645255d30ee25594bc985b18c41988333003656ec60e936d1a35006e18a9625003a0574ac992710036036420184c11db130ae1c88d4e9843372cab58d9a980732dc24149ab9bb226ac6c44be3862a007425386830b865412519c31524c52706229957c8e7b15dc2e38280899b007435f83152c4a129c0ae84c32b26) (ReplayFast.packedGroup 6 0x3f0c0448fdd0b363f8c7d9c0cb0192177a7bdc083019202f40088087004215d4a02821d1f663dec15b82729ef7020c7bd80871f860944442520f917215dc45951f7804600441d44fd587263f528d2c499123a26da8cbc5bd25d93d1e2de85388fcb09ec13e94cb0fc923b601384571e8e23b424a518d8626098c148924d03760362397c67f0e5d44d6218842d07120fd498b511b8806130424a40a784f603b405351198cf216a4ac844678b02119a86bc2c1022a0b42866c639219943468688c9ea1a715fc2bd8cc4a1a30e4c64750cf81ca3cc221fc43f0ad5089e0f68226a19b09a410d50c98c120b3a85dcb1b0c725612842c6390c6e165a83cc5b92b1113e60ee84f89cbf07b4112c2830449371e2d88503222d36c62d58db094d718e472f4a5795ca047c55e4a319b8215dc6e349f3946227cc0908a5694d329a45358a7686070af411b8302a0e719f49115029867a04ea246c385091a1cb2660c2f3037e330409d4c2b9856474a813c23d061d406e93a93eca03319ec36a500d8b7e14ea214c6bd0851146e2be851aa01318e40c884250b7e4e4215fc2bf05a1401634f86a10339400e0fc8772946718f42dc8a329eb3127c2538162999b1a7c3518278979700fc7ac4811a4be114493c450788aa4f2a1c5c44b0d51002e4088bcb19990016129800b000a1ca437687250126084c2d885070716445a7fdc5bd0a8120460b88ccc85330a6412446df8cf216a440887c50b3a56f42fa86de902320443db85f30d593fd62bf8db09fc33f840b7816b20513f8680d817122353a8675090029fa33ffc7fd8ff51fee400c802805b16120694073843525a2493a7d1c01700e13e1e804907902da422a754d07302da420a750d08502da41d2666d02702d640625e5c16f2231269e4d38bcb0aee2f425c7cbcb2b2a2d024f0d1f70be1269e2bf857b178d265602195c285cb08cc1728202931f49043b9415381fa054a4a1c319033924a623f8fd0923b3f8423f8fdc9233432423590ba91f3081c12340038a92000a476c1bd02c1231e03f807d202d1d8e2988762914f010c10e8219114316fc29c48738d8613fa429c50d0b0e14ea425c0f125f920b6020812a903303bc0f3437f88820dfc1e447dd86f257d23e1c49f0986125a3bbd27725451d8e028821e8e1308bc10c460d8c9a19c22f0c57f09c716c431893970bf617e4a9144698c4e125c24d83872be9119e1c785eb0fba001a230c6c308e219ba1dac761068d0dc63188ccc859b16a42d98b8e83eb16dc6cd41b1836205820c8c19110310516043808304e6221208ec355069a1a92089c1af1d5103369298760816b1e143bb405580aa2282057c0e500d9015623080cd017e015425584e3016a079c23b8113066a02ba089c06100be0064007884a816b0cac23040af9052213c3e1882c80ab118419584610bc2207c42988a7019a02fc0f3887300aa07340574055914e11842f0881f10a602fc06681e710e60154057c335123a51444a140558bc202fc06681e7103e019402f8019001e23e42f080bf019a079c032806121ae119c234805f1f0e3a844538461103e214c43988c70c6a000402a928b0ec61d7c38481f5028a047408980af00da1b849778223044e02d41da91a4815f18d40308ea103ea017c7c3806521ae033c02a80b3015e039406e822321a2403439493090d9e43341b882cd0c1921ce03088ed039a24648698873068d24660e6806500be006400788f988d63e8c09f812b2109231e032806300c2433c235913490e723cc032805f0ec21d8c3c287ed23fe244c33688f9232e497a429c32b019a02fc030805f0032003c0f3884b825634ea419c64106091f0e15e867d0c6a19048ff87eb0e8e1e1472e883d041a1144a08925f0de2169c28f83890a0214fc42545e188c2033405f84e30f86213c8ff832b0fea079c419876908ee018c0309471231a44548aa85e106891f0e06680bf00c21f0c8e49471222a05048aa835103cd1f0e271847688c311843e1865508ed1f0e45088a70f86244c48c84b309c51f0e90788a709c612cc463446181a2033426b88a728ce1184030805f1f0648748e44461914e214c49492c90fd2480472a892910a64b243f587850c7a519c06880cd09ae02fc030805f11fe1f0c4ca8977108634ec08f81e1060a11840b4844f10e524a6429946701a2033426b806100be24a44d188431a76033405f94609253229c03084b309c651c488a90c7027e213a429d4671232269c06680bf00c2017c4298d3b03ce0bd44c789e08fef16cc3fb46b78c3a1adc97b487390e64bdc49452538ea637724c7d1ff0fd61e14a20898ea48b1144236520f914e483c06880cd09ae262400c800f109e04ac23b811f218d26e61e791d6932b229c4dc84b3095e265290ec8530966210a907c9e10966268a904d245000d47de9b486569f5304fc09e8fa8a3e3018c03086290c360bca8d8c67d057a18328d2d36100d91b7636e8656a32f0e241f75191894a52f261dc0a3187531062528c4082ab16ac0aa4e618b56398244cc6c7113143d62e094a49d3b16aca10409381c2024a706c3511d39376635e90f4980f128c6034d038b7e383246ac6771a051a1633b8dd8885718d4a8944298c96235212bc42b0d3e10a212ad1910d0a095412b95b2a3231de436a876124ea568c1a551658c6654aa8aec6312729))) (q (q (ReplayFast.packedGroup 6 0x216444d8823110a04640469000862325c49a38b18824f031c05e83b703be049c18b835327bd049e06380bd076e077c042808903c2127c24d862b062220ac24c8701003e0044093802109be0d7410c8f9b010e427a26fc0bd076e031c0f0849f010a022424c801f10561c040088127215d0ede1db81dd20de3bb21dbc4a3018e007c05e81e706321aaa0a5c14b11890dbe1fc85ad18e6120217dc08901060e6412b41e58196031c04480851ad1052e0a580cb004607941e442b587a642d20f2c0cb0046052c1e08575280a07941b780c7017a079c04180850022007c0958197105602243bd82b50b32137c15e873312660edc49c42b58ef6031c05e81e70022007c0958083010a065c415881d056a20c415e890b10c6072c81282fb20d920c6475892d124e550c418481d810602140cb867d1cf2396c73e816d10cd1dee478894b106e251ca2889208b33020c0428011003e04ac0cb882b09be0b443a387610e661664424893312fe51444cd4733903a21dc438945110cd16660e5834689bf020c04281970112242c4318911076f072c8128599210d0ad606380bd03ce020c0428011003e04ac0cb882b2506240c47e8287a53a18cc98541e5850e079423e814b0046007c15a855d08b6561a15ac0c701960dbc0f2847d09a20224041801f010e528c7768edf0d421a8c189842d11b907961b78287056a1e9406380bd0112020c00f8011010a233446988df09be23940f2812d10ba235c0e58121204a421c2cd900a856b0a1c1b780c7017a020c00f8011010a079c095819710560ad446688d311be236c46b94b310b90ad606580c90112021c042830f0bbe1ae431582bb093a241c4a789af197e211a143c24b06de052c06480c7017a15d426f81e5056a239c12580cb018e008c00f801100421a8434b87d107be3cf4096813b10564ffc10f8733076e0a1c3b8c251049e424a1b7c14b0196008c46283c10c760f22188c3111b790d0e3188a5c85df170490f42af8aea0f4484a414b85de052c4624287810e409483f9063028220720a5c64d06de18dc00480c9018e02f40448083003e00440428575112621fc16e82d71116208c31a891d0686052c4478315066a1e9442c812503be23241578885038e0464812867704aa3f420a5c0090c6e0dbc326857510fe0b7416b891d0686208c4458893018e02f4044808300f2007c008808505f2228c18d8859024a077c0e381190ef640948368ff7210e41f421a814b01ba1524143877091471a8c35080c9018e02f40448083002200842ba82af110a086418e893d2782079c230842d1e9d0d0e06580c9017a004404380210aea36f44478343056e24a44428219127a511c7cd88b90bba228a49ec88b111e0af49e982cf0e8a1d447cd8eba9253020c0088087004216fc10e82728687222c15e88931046032404180870d4a24a413d8ccd041a0a8498e82cf27821d1c42c8761038e0d0a494c88b057a18d4442850b117d247606480c70d2e1af46de833e90ff193406480c71c9219c419f869711cd0dbe2ba940485df0bbc1b780cb0192177443f49178b7a58ba43fc021019208cc45c88e310fe3ef2473c2c31b79237647288e711be2374af38b1891c7151c2a291849147228c2a3854522f1228e8cf854922f521fe2a48fe28f4b021c04282c3061d0bbe17780c9017a15d4286884d1c2e1e9415b940511891e961b780cb019215d42ef87a5274a004401082190e662394466882711b6235c33c95428f4b0cd4041808704e608343d282dd1c911e964eb893d122e19e42d494088ef7407475047338106021c1fdcf7707f63dd41268f7887f7093c1288fae8777187c73243b78106021c7fe8ff9049a3ffa1d2c49f09350bbe177836f817a004491642ef874a0bbc48e88b9118a15142a480c9004215d472482331f7a1a9c16f86b91f120dbc7dd43a5874a15d446280c9018e501419f43a585de24740648011010e008404282c3061e087c45c8549074a238c9e982331f550e9648e85490022008410f82ef01920084119888b110a083c7d5436f810a3e540d580891f6e0dbc21a8023002211ac23f84bf0f4a1e8c990877b076e0fec1e583cd08220e947da42ef8e6625cc1778543123a022443f88bf07763f9c23588a287770214494859b1fe60eec7ce4929810e02147df8f9690ff24a47d94733925202240428575136e258c24c849d27f61a5430e86270ade0b7433889e5134a271c4c6887f0e66245a4b1c92912c626de04480850aea127c24d861d0c4e3ecc2b449739252493a177cf8f1252032c06485750ca60bbca3149638196031c26b43bb81fa0eea494c5751ef639244eb8089010e3f047e589290b363f4a494cf7b01123f2c0428f990aea39244e886b90b02258c4b98929136d3dee48e88c505ea15d40438f7b1f5a02147cb854305ba0b7c2b68f8b0d723efe07e83bb1f893eb606480bd0022008415b8335043a3e6e45f8145046e223a7bdc0891fc925ce044808512e612627bbcf771f5a094c7df49738046004425083a907dd24760448087010a15d47ee8fc31f36483c7bd89d11f923f544eb859b243a3f8c35c891d136e12844b9898c9fab46948fb86b91fa947de8d291f71c16493e06580c709b147de30e862705ba15ba8d2c0851f3602248d24fd5810e3f0c0448fdd1fc6166c4eb497392e647dc7ea521d810e) (ReplayFast.packedGroup 6 0xd2618c834899ab189c66a4c558b7a315200dc51900353dfe21a947c9cf3184c73c44f98d8e13e2490c67f12411bfe22386fe8ec7127c88d41ff83fe1d8a549c6551525231e36191908bab1afc2ea473f80f6231a05cc1b9017115be33f86190c42176c2b784490d5112e695481010d1e4f8434684b9010a40bc0d082910e7d3dee33d91209ef30c5c7bf4ebf8b563afa7bbc6352c793dd62d495bc9edb18cca974f438b5655e2616c0131859335622b8cd48ba71a3c2e9473d8cf21cf2549c63d15253b7e722842c9d4703ac79c4cb98c5e18d465c4ea183764d9202ec61d00b9228e45191da9cf3186c31486211325399625285ed8b7a0e64213432f8c7e0cba2e7c2a30b9e17b272dc4b3251d388e00e871f8b82486a099c71f262604ca6eac5cd2775361e0fd82989573173455c4d69812e03d26b2c3f31d460fc269bc58b280d15a68a8866d22750d9e286944706ce15a2695c22f0415347622195070e5932ee252872e864705341914ca3a6d6195a639c4a724f5305608891e2925318cc49446dd82361b7227cc4a709f117962f28344978f170492b4b7b8c724cd2394c587280910be090846482eb04840ba42c18b92173471141159c4e171c7144093a28243e40a08fd2807312842de8405072e10ba002c1ed00b6094c01c807b0e52001437687250d9e1bd40498211058216cc08a928295c3194481482f2959714541244abf84fa09cc1898298850316c42e482811d392ae63ec85ea93f7013c1d3489b93f6226c80841e781e6079a169c2bd05a52a6e9ee8ec285370bcc14d8202952314cc2c9420987f208242ce4a6b8c664b4a291c6350f6e1a1c3df874f2192148a532c6351a55297e9ea92c894bb18d469b4a3ba57a1ac251ac6772a850e2e35c838a944b046408f8aca8bab193c26385d50d75275e1cc8ffa896312c44eb8b8c9443013ca8383a693f7022c44d90df04a643a24f4c08b049e36d24f2cef707812776061954693af4e3c258838d16f512c6258938e906320c44eb811b024228d24ebca5f0232326a4e8c43109421cb412b49c78d8e509a4dec5c91cc126de0ce8047033526be0268049033d269611b8910933b1b54300852093370e4c60a49939dee0f124c6c98d0aee15f45bd498d96fa16045e34157898a055a4c3c043258125fe1c3840c92e716dc2d58d8686e316ac1b849718c6a488a4b1cbb90a0a2ed2003c393000d253e28685891a39252e18d819a928f1704139827d0d460c4ca7a842c927b10c421683790e5924e62d9899c926717e496f49318c8218fc6ea492d8c822e92494c11b25a506de0448443036d239e473904f206e09348224927a1e65214856448587f2443c242492187163db245cc06311712476090944f08c924462d49616921716fc29f490788a20e4c22f49038b82007247ec5c1194523c614f937e91d704a46f548e791ce466c128916691cf094c127915e91cb11ac860442188424e4245cc1f91171237e11380331189080e1018232808b01149164567802e4b021f0c3e10ab64d441e3410d821a043c2b348dd8e5a102425084968acf15842b3862c8acb157c2b248db804a092246bc2c52b1a565a469c29306560ada173c2c702160b9a466c2930bb9232610382488213042465d48c5a5ae01b245fc05f01e2036245cc37d26bd22ce14193e2891b110c24648ab8eaa37722aac5552779229618d80970341228e8e983cf1fd1222e33c888a8017002c838489b9136094412690129137403c12790e0912f20ac53248939126225c552811f1535225e08c811b17bd224e51289e9024228820abc4a302ad223e22a836e911719ec33e8cfe910b12a4213487fa17a104c803487188ee3d0a433c0510751218e31b82f71d1121765028a0f0242279a42cc4490791215631b82f71c8521260258a6a908f0de41d3483783760c3a418c9fb15c2047c55c448b837a122c970482ba9ae28ec55f44d590461352413c45325b21202411c823039a0724542482396ca071c54844d5942a28240e589e683cb13540f280d8903b04340b04809965a55d45b3477b863204a203bc0f100ed1cce07880748d57013c9a745998b5a202226fc5df10990ede33b867913b90c46046812102f5052e0909282803f007c44541279aca3e1a00fc1270296004400f812b010602140cb882b27ca53bc2d4898685f704649f241e1894e1cba093c127029615fc2c188b305f6225a093c88b03c2049c0e2814b018e02f41db81df094e16640889601062a0c6c3bd83110d56137c41b811f128d1aae413811f11ad137e15284de8b33049c2cc88a511360fe445f4599824e229444d867b076e22fc2d6814b038a166426f88928b33052c31785e70f6e4a0c3e29552876f07840ee882b0022007c0f081dd024a020c0438021076e0c7c1ac835d27be08647cd909b21223ff41298884876f07840ee834d06a64f7c1db41e1824e07140a5862f0e661dec0f0857f275208e44de41e1818e02f40f386ab1116049c399877b03c20c6404180870b7e09ec106814b27521662399c0c7017a0c7c0f346ab818e02f40f0801d0622049c0a580c7017a079c0e286ab0ef61ccc455477b8cf619f449847338c5e1de43d68733108e138419588548e670d5c9f2811f0656264a355c62f1216241c33d82388b3318bc9eb888e89bf18bc13b43b78022007c09280831116)) (q (ReplayFast.packedGroup 6 0x48da633c0011d95036600080d8805700040154c1198224422621d475288128be090811b145d237e19a88de948b0e4c5224c11a21619b487849d987f20d0a4e6c1cb134716cc11c44cd80021afc2664989978e006a4bbc4c30f862f8c24c4919923241aa46fcb7311be2d1a4b0c5b30ffd257e788849892bb000406a8ade92b7550c63d49598b82492a489c345046a0a84a074907a73217f4ac848ff8b825452479c31b014630ec0cf83f52b81237e5978b7528a2282a460c04b1cd922ee2d48d608f131704051827a82ab0fe41c98453121e1e243c187c524fa05546218480916b3e24a7248af862e0d9244ec63f0cb122562d88a729123161c90b47379ab21cdc6b14887862a4c12427c1cb09c9210e2618ff2907b179c1a2483989864d72003c00729ee241a414d47f18d635aa40fc4ed29451ed633c8b7e8db34a4c2724035806a038c36c4701847a12a4051870106f60e1478d470180020c54015830b1c09174600090fb25ee08f41de42fd8c9e1aec2e282fd0c12167a2b6cded0341146e2de81e8860b0c2c9704109804a08f46f6406581e65202031c22f0f69003e084813a8003019403182f50002019494b8062800300040329029001e20e205fc5090a3501964608887103e556c44e40618d8e0c64994405f823e0c1202ac471252d0066a7b8e6a801f2564000895b00c602fc032806100be0064007812b11e601548188f83023e077438089888a0707440ef40e78b8e35aa068c57b0a05033e23e840680c7000444a805501ce018c23888c080c7018c0008829116a039c460858b1129018e414800100ca018c02f883d0ada1714067864f2892273406883f112b6257c4ae86410afe17448c78ff11946039446f40d1907a033c7be805f00ca00041f88960819f033c03280630ada03442ef483d916a20a64148c67107a22bc2ba88bb0c62019402f867907da0e246e3483d81ce000441488950b1a2302414cc6700ca017c1f847218c9a1182073c0e70caa0bda281c63f0a051b9e2d98f768a0716a42e38ca288df0c6c05185c104f9074618d85bf18f904ce2db85032411039e47f883d01ce23fc41440e791fe276460888911226015409181210796136c42788430c8247fc22887f50ed2039c09981d101c603949a441d180d61b9c390834703520742099c06500c2017c7c6846b1f91039e8ff87f50ed21fa43c7864109b611bc1a38345034e039c09981d0922753bc608884f11ff3044448806500c2017c00c800f12ee04ac7c18deb28da13b447f89131346047c4c4d065215611ac85848ffaab6017c030800f003204ac6f581c511fd25de448806100be00640078989025637ac0e2923f12ed23fe91f88fe931330444c449d9a08a40c40888c1113b223cca778958a08b07144488c1113b2000491f895aa06f11e47c1503180c2017c6f5962a9823018c030805d23e2561c6088805205258ac000889500c2018c02e91f12b0e3044402946708e251b2814c47100a917ae2d485c70bd5303e0ec8c0e983f013c60f49b99fda26e48ef5025876647927b6cf6d05a2181430594dea03f16cc2f54cb18a2207e429d4b01875e12a4350843082db2c040b7816d21112c06803816b20592bde57b8aeb096a2c02652d60d194a32c280ec49f08b5038682880e123411b2e80e857f0d9540762c78b80a02709348185011874e0e8c2de9490a01f0f348ed43e187c2261a805c07b0102407a36fc5c90dbd3ff61fc9572998716cc83948a7840209e22b0c6810c5a0ef622c8457005504361de810d0055157e9fc910687c3010c91680c3270e3ff40fc83e10ab2157c45343e199860f842b04cc3808648b4061938703f2330c10e4561808648b406193871ffa07e42b088a6a00317040f44fff95b225445694ffd87ca0b748e04ff98bce46827fbcb27054a2db23fcc0ff0ff11be608286f88b97172c27f436f8a12171c1b74ff38d7e13d2685c6f91a1614fa7f3c04904393f9633b867d1a213f8e2db8a729fbb18d409094969987162442641ad80fa06b240ec1bb06122072652ccc3096a32927ead1f316851dc63b890069c4f47a42f391aa989b389c2bb8e20817302e40cb42c1832e06842518d52817350ec05c411585820452398c1bd08864aa40138730814b10b4052842687ab480c62685af1c3902d692f80b507a93f4e18d8a969fa316cc3fd47498c8a1d22066c1490199317633d867d18b936c63188db0927b1a8c350893c9f97047c52b41f78c5e07da7e2c58929213f0e3b0928a9f83143448540cd819a0d1a7dfc08304e52b9e14f833e912f16a459f482b9056225c573811919413ef69f38760980704846014c399a0630e23d5c14d0f563d527ddc3cb00d93b360e28ecc8eef3d540e387769f6f03ac0ef4a57a89e21020bac1212b3605d251cca3914ae046c08c8c9e9473298c4ff812114713ed633e92de9f670464494860b25053ebe8468fa921b93eb689c85e722a53eae314829a9477172451d4f9d8c6618d45994f9b838e0dd27ccc5a91ae13e5e31482c7187131c665e8ab7039631c2601cc0302e93e5695d8b3e9f1f16a45864a798b6216a453c40b1841a02c27c5c16b068d187e30f86170c4a18ac46442e98c52187c174856a88db115425a846c9ad716d46b54f898b6e557a7c3c6452aad23b620288ec9c3716a470d42598b5e0962616c0251859) (q (ReplayFast.packedGroup 6 0x1a341b38e3a89a7007c006850d0ca618e46698c6f021637ac50f8a0f1426284448784b509a61e0a1bcc01f27fe0e540288c490a1a194c31c85751962018c179856f11590bb6458800d0a1a043431c8655003e582451182ed05ee1b1c1bc85a70d161a7c35085bf14924acc6a781dd17d204c402484fb063e10746694379821a195417682f70d8e288c458800d0a1a18e42ba853900a20de497d96450746144c10c8a69062e1a0424f8b7a86f322c400685750a1a14e4028865505da0bdc5118653021a18e400f84a5072e271c6248a6914a20002176d609001a14342ba82ed114e14e2176ca231162261c308800d0a1a194c08686390caa15d4526837b06f20ddca83837d0a26511c1768a691bd63e0c24f84ed092929a6b04858316e62ddc7e58b4694a314343298f6a949b007c0288c490ca615d43088cd313ea293445c810b206d293632995cc93eb041463f48b1801a15d4b308389292216f4350869f0d16169c286900d0ca618e400f88b1129e0e546698c4913ea00046b19235021e347cac9912086cf0d9c27d48a78b4e229a524c58305f62a1a511c583141527de34f869309fd27d61178063053e385a458c5a72c12229e2c1953b170511ee2c18b5a821b043423d436180520d82426c5bf187114f62bd8b3c8537186c31486210c4e18e4763829a89bf15ec5b4447b8af62f4c5e08bab0cee00ea211c57b179d0f6e33c8bd686c3009c00b92b30b7e27da0e7c0c31e7105ae119828f04e904360e7800d0aea108c1ce810d245a0f6c885410d801a14340e7865508ee15d41f883bf021a194c354856a821b003431c81cf08460e7400f850d072a195423b8e3b19a615d41f88c4929e2194c117802b0002043407b8c6f021611ec2df8a6905ee0d0418b831f02d60d741b088a703223a8a23dc00d039e195423b857507e253c4329850d0c72108c1ce801f072a31241178001182e08c412195bb1c76334c015810b18de03dc086844f0712353c29d869f0d42347c85e89f5068205ac53493852235108e2ba800d0a1a14e429e8373841a169c7bb83571161073e00685750a1a073c2df85390ca618e432a847321be38ec1b9950706ee0df442694470e820b6417685c51f06292452895d914990dce32a84730aea00340e785bf21be38ec286900d042e14e468186530c72007cae6802b0746312466980f718de0004085810f14d20bdc1a08317063e05ac1b0835d0d4a108c453416b899e41cc8aa912f218e44547f7816b06e50d9e8158366839f003428686530aea073c10692b32b9a08bc10c80510a724504b0441cf8caa11ec006850d0ca618e42ba853b2cc21a2c0e782f709be0ddc1be82d9288d137e00685752cc20e24286853b0d16169c32984df2b9a404406b80c504560b6402582b3063e4d6c342844f2235073e2ba96610a1a14ec2de925d0ca643ac70c8e27109a511c3a084fd039e08c411582b3272204ec6c48f831445389e2ba966106ee137cae580d7018a0acc71351418b4e3dda26fc50d0ca657341e0823109bd44861ab8b58a2370d5c6c49399184d443e28686531962018c2249446a21713f44264b5996862e8c54c891d16b13dae65895cc94030f447c049f7803e15d46b18e050a7127d60f1850d0ca618e471d935b18de042c0878d3b024e28044f789fd13e227dc7b589f494d3133c7c18a69239144261ed83e1288d22c69dc88b0a20f0dfc12b4ae783762b9a87dca872a662dca878d53104f1432631490c8a1c33f3c85781432279437e4c38e190a81432630d90c89c2b12b470a50c9a1920bca86ec28f05c943266588d16a17b502c5e583f2a1630484535488f8a0a223a84ac49f0d4915e62bc8bcca08b19f482245798af22f4a849cc7f105a0fca846d58f166d421e0609540a0ff08bc0318285041538aea718e2aa0fb0cec06c5073a46a34ec534507186620ccc06c506d86ee572a831d0f302823f327f3c2751fce09e2458c951195d00362bf800c915b06fc0074843aaaa5162419c4550f55178e24f884286db16cc80c41f180be0c7c5a841178982226201dc4b30c5e178a006d0630caa4cdc5d48b51057a19f445888ad0af647fc41987eb0e8e39745cd803b23fe1fac3c286410c5e114408b925f22321bc41b681f1001941969bc8344a0c70c7c5b38335179a4b243fa8769107a27222f1d2f30bc61de2827c677255d387e33b86791c3d411633c8d049c2f194c2b58e17077e177a2f1c5e32bb140c619480d8a05f114409093c2908f23f47698051108d3b364058ecd0fc140a625284fe9fe30c6c7e4c0a3095206727cbc5b11a8923ce25488f29f1b18c488b47958f2a121a7c4c0c501aa077a15cc04b057113ae2758fd69ea741448de8413236515b62b6819e9e374a144a14f11822227b2765c7791f85244611b85c7122254046b549eda67655fc237478986361e22379c6f304e92576069895c925328bc4f6456188a224a2266c4a7099902ae07680aa800300042b0410d800204321dec001077930e60008c389d4300047cb4e6d80023a820dbc001036d2b7e0008ade91e300044784e6b80024632669c00119a53816000926083cb00040f24ded80024562196c0010659351e0008d46989300046244c0b8002302a164c0010591371e00091969ac70004a064d618002506a6acc00126c9328e000902e98f700047a94c6b8002) (ReplayFast.packedGroup 6 0x1efe340945288bb1edc8b293990f7e11728aad4c71b99200e33b8802a01f479c80791d2a28b17246e740a7814e09d2626cc4d1b820e341c88d94989b0e3c1c88d728af315e462650fd8392071c6a050958b6616c46ca4a7594ea072c52146738d8619ca835c6812129160e2c192de9cff19ec33e8cfa9573190c55c4d3d822a506255dcd3d092d0d8e34a836312851db64648272834f165c83541a5834a069c3b68e7f157541ae365873a9f5f3ebc0a1814120d521fe43f90b4874f009c1d34fd9a28a3f640a090fca2a7454c50d429b8a1a0a6a7d4d1d31fd20f4c8f34f939f523e4a8a9ca15141a284caf38a1ea2830e844514a298b6a28a2897cd451745448677b924713c926e6018802f200d0abe15789b89c43379c70084b51c41292652491c4a23b46e488e8fcca237471c8de859b2339445623591baa21f3b249be94a292ef127c4bb510b8b0e501a878c237184942f633e8a6aa13f47147e683d323651c363868146a0ff18cc3db87bf072214843039398816b0e3405a50738d02128c5bd5065867a194424f8335098620e44af8445081225dc0138160a06f194441c4f8b9bba3e2c7aa499d8cae1fac3f687bb1339383e2d88e0e921f0e343da48f39082243c08888f29783005c39642bb85762f02805d42f1e2a09f220cc3f90831402626194249ce719e47394ffb8b521de27fac491037a4b9a7f7c5bd291e3fea7e5c5a9145d3e6629a8ed29f074cec7b5c46f00ca1e22751c77502ba04c26b7c27b2a1e09f2634c075285e508c6b74a25aae231a24f5c9eb144a28fa750c5af25bd2ace7698d4711f928be33c92de925328bc4948ab2987f114461f4e738b5e1de24f4c63113d12da68378b689cd718d48d845d1a7f617424c4c4a91311303e18b8c0e88db191423643878c4e0e1a6e3c16b1b8d31ce3638c72860b06ec18248878946221a616c679167d23b625088ec8eeb009c61645d38d1a174a0b5c50f02d51abe03e900a807f00fc3ba418d831a04a22b6c68f0d1609f4357827a807f004c9f0868f0d1a1a0c340803f008215b212ac63504a938ee33c93ac933b18c44ce499b8b6e266a713c0831cd527a62d58ff480070f4400142098b5a08221b8c67906e1237615089e8870f0e1c46e44678b6e119a70bc0eb2011365e96a88f89a3f19f4a0440bf8c8e02fa4d5c789135630ea5f8d25f17e1336e2de853a98a3028402784309873222c96f453d8a7a4b7a40ec62b103a1f0a586c37d2861294e1c8838f14a529f62e48ebe8dbb180c33c8791161a1b7453e4c0d8d0a4b7a1d7c099075d2f8623b91ca8a7b003433e85f90c0619e45638cf30dba28f2046c67d0cf214f47398ac7011a33a25e9c1dd094e3cbc080894291e70e244794bc1846a0c3a5bbc31503412da626185d50d7e50942eb8ade8647115425a8322937f26fc58d420b847a082a1edc67707b52d660ac802a960714249db4a898cfa19e45aa4a699b7e54cc5814a5f88a64f2a528ca890b5a2a52526d0f104e90abe15793331fbd29267e683d12371288e31c85bd1975241e4588906929f16a42da8c0c9163180c22f48ad846e4e6430393ac914f588c588453d8cfa19e45fa44dfa47a1aea23dc31b16f50de6320863f19510bb642c8ed50d7505ae1cb8f46821b4e4c0b540638b7e18e41cc8cbb04de4002006c0630656043410683790aea00341768d030b7e018c19a810d041a19fc00f850d0a720e2423d8b3f2c12318c75085a926b6113c453447b8aea00341768d0300c616fc286853907120434106867f003e137c23d94f11d4220449ad844f23f511ee031832b021a083423d85e920c9137e086820d1eed0bb6031832b021a083417683798a7a137c83285e91eed0bb60868379043207e400f800d1a9e38149598063066a0cac10686510aea5734a788c1705d90de6086820d001a085c45683790a7922b60068575021a0144031832b042e0cd4106850d0a72169c176c62f1eee318c59682ed0bce488a1bccf770af60de2453cf772b224e643208c92902316cc7cc42fb809201340d042ed8c5e3ddc59f8c632b2217ec32093ad18b608dc5f0410d821a15d400680630ca219fc31c801f0a1a5244b30900d0b4e1a7c35085bd07120bb44a7839519a6312419a907f1ac60ef4637810f1a3e222c408888b05f6241c59942fb920e0becac8864115b520464a88a1085db00342ba9661292216f4286900d00c65824b22833b05d915be286944706ee5732176c2430aea0034286900d00c6524419a82ed0b7a598432a847921d6427c511811f0b062dca269c67d0cf2336a211c4a70d8e49aa1d6c5bf24910de62d485b518a10dce2d485b31b2d0d9e29883f285db160c58b8b7f046e2d1a031c063021b108c33c85a90af625445d5406380c60dcc45840638ca622c400682ed27fe014431c801f072a14342ba810d0caa0d9c17b806322120e2410683791c760f5c16e944686f3334c924844f094e0c7c5ac92c90fd61e1422f8b3314be2d22031d3ff00a2143410c8063221e1aa21b3c6531162003417693ff00a218e400f8395189214341bc80011ac608642ba91090c2200349ff8367003e0e541c4850d0ca6043431c857519a631bc08584d31f060fc450f8a0f142628441d6863d096a2042269c1b509e613c4352924924ae0c6c65b81de86cf00341ca83890ca604342ba84d30d12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x196006808d00c9043660b80aa80cb305c3c880648157195c08640658cba1fac3f887850db64724692403586be098c18d85bf011a00d403280ab1216144410540ab8caa0234055800d18b60a6c197420b867634bc13d8275012e0ada086ca5125bd01963ee8035866a098c3d2835f0caa0234055831b0b7e316c1e585db0d9241cc69f820b021a0bdc23b890b0d0611ec18d85bf0c7246d48b591bf230247341b581ed010210e402d828b00ca02740c8819502ce381489e90e11f9e03dc01a4065a2d600f413d827d20a60c2c032841322561b5c89e420b86be0234131831b0712195405586c920e656ec105432f85ee2f82131c0ab06be003429e40ab86be129c055867f0d7e11ec60b800d066a30e4046835f094e02ac33f86bf08f6003419a8c171f3e071491c84d325bd057e35f941c81570d7c04686390caa02ac0af85bf0636098c48586290c36144408682f7109e34a409c893285370f8c116c2f723810436116810c84c702ac1c486850417003432e87eb0f0a0cbc96f415f801a02ac342890e81570d7c253808d001a18e432a8eed02be16fc92b80ab12160bdc14d8aef09e64702055c35f05860234776800d18b6057c05585bf1a7e18e425392570bb60cc410584f309de11341ec91e684170d7c161808d1dda003462d815f062a082c0128159061e0ccc32a84a7033a252c04b82630fde0e742df82f7245a043486483e319ad082e2df82c3073a358c702822d0415057e161815f1585316e0468c0d801a1954458c479116102ae18d84a702ba11a4187890b047a02ac60f83bc95df0c544a581a102b202747024ac3982e56ec96f490f982e4b7a458c59505ee472a427c2f70db9195e31783730fd6195c2fc964086e71e14458435f811a00341af83731022243c2fc86792c6a195c5718d2120ca1fcc6dc87b1109d294633e867919e50dce1af800d066a0dcc528864123f24b7c8f4867d0cf22b1a528cfb514a1241e32e87eb0f0a497c48385b315852b4e2d485b31af50d7e006837306bd2b0e641953315a52a4e2288e6a94a32b0c8f48c5a926734bc99e827486e7204444b837323d218fc2d9911915ad243e32c86410c7e32a457791bb1b491e4696f85f90cae1fac32c919f121e1e423eec00d0d0a0b3496f453d803a19743f58c170c5e522c8fb432f90220dcc92f832f0b5235ea046c08d0a7a3f142d3832b063e34aa36ec6270c423eaa1afc93306bd14f618f832b001a2a4c34286570fd2480432c83730b5216cca4f8d9c8a27204444b84f994a2048429e435fa5be351436e408d865602320e7c34f0c210236006831f0d0a4b7c32a81cf09f202342df95110c7249742898811112e556c8a983190f7e0d7c23991c08a7b20448f188968a2716fc18c8639094e077421192db026113e60468c17001a303432a91ff011b13e42df8317011a143448581cf055a3ce413d82ab2c8a0c7c12444f98656485a1d2cc6f1a1502360e78655011a16fc18b82ab2406165413d831f1bf502ae1d287dd092d023660b81cf063e02ac00686550b2a023496f41cf8c723da428681cf063213e42df827504fa242c04e837b8ca659141d1837b06ee144c10082990ae513e619581cf0caa3da429e951109f2007490744f98d3e1a2c18c806103ba0b5c18f832926b6481c0989285091e11e427c453d9ed2305c0e78653001a18e429e8c0d803a303229ed25d0632129c03081dd02620b5c18f8c7f25b60b040258ef2839f3da428686390a7a16fc18b827504fa242c02596450746073c1bd8512a42f0c7c907cc171a570034606453d863e14f2162c2c51a55482631c853b0c421a927b4c6551ed216fc18b827d24071654a88804b1e9d4326864853a9ed319542ca8f68a3ff11e46394f1b83ba129c5e98f1aa3f70f8c27f51f18b5247c28fccc630cb147de60b8a890cb147ce1f184f4a3e316cc67451e98242478ea0f94ed0cad472630192dea37704840fb4fcb9f962cfa8d9c5892cc146c6078827c9ed3003460b8f6925bd4696255929aa33f18bc3bc8d450cf236728cec6a304f93de660b8907225d349622f85bb1a8a3492458c8b10ef108b69c9822d0de5113627b844d18d5073e7bc81cf0491349669291f9184d14f660b853ca337286c5018a19134a281a70ec49f092d28a62d48a289c0319fc2aa8563055e0fbc46f4d95892623f2283cde71c0238742838d94828b020c0a25191810e46420a2cd890289464600f80832321465e0b38256a323239c0a2453d801a14f283ec33d20f9463e0b3840f04f1463623b83ea95432a8c5539227154146161cb8fee840f19fc1038d2e95bb45e456d845515b945ee11b8370841314240a68208a2f3114c2288ae882670e4c099515f888a20e25f9c67b0cfa2fca3efc5b50fbd45662d49416a1fb4a04a0050918b52171c71d4b6f96de359283dcdd90bb9313605e80708e6f313439b4fe1888a1aea754cfe11d52401a7d7d45728d1343633e86791a193e4e3b890909ebb0df4a574eafaa163abc24b4aff801a4b7a521c33d098640dc24f833b1eba257a36cc1cd0db1157e87e855f039a2bfa0fad07b03e9157e52190fd1599055e0ab80d889d721fc275813f0abd226e44d813f07f53e161c78fd894eb588c52149ff94ea27fa523cfaf1f263e12522ca47148a293a40cc1b5103143c66e590f119e945568aa85c929b1) (ReplayFast.packedGroup 6 0x40d62d485b31a992b3e6aa8c7902422b3a3b1c4711fe5185626185c1094a185434e860f092e20e40dd829f0ec6026ca2a8f9f01e609e27c3c4b3251a3e1a7c9d1050cda440a5b7c47116de231a576caed1991226e44d87718ee23e4a810d15122920f447d24f479c0a3d1a800c47d099d0d3636386a3069a13ea7ffc44b09f507660ec80d89fc3086c5c78f049f9f19548c280349f7f48a49174fb5863218e433f86c10e553eae11e949b15653e8e343955d0cb13e361028f548f5f07343d74e55a516516c72a4f8b823e3f0c7bcc7470f0a0b44305956c9ed3194c31c868305863bca384c6530a1a05ac7a3839f2b9a1c248084b2196422d9a7a2c5d520f931360088c4c9e671da43a7875b1f153b3610b82150055159632682f6853b0a7417282d90ac93a8e0d0819d020220b21f3c3e71c310f661ec93fe9b63161c80649ab846e096497c8e609273130c44c46678b5618c46d886670f6e0e2410687c5135517be228893884b712cc2288f8704b6203440987850f6217bc94e4e798b7a52ea738ce45256a109a735c20d1a3d396e8cc90e908d6464a701c6391c05389e31a94969c4b155c9be400381ca0a0c001430986124d8a70ecda124810bb677b82ec836313b40d88e1c8edf035c3b741e783ce034c98e43a780260e9a70fd435080d32f63188cbc9c17059c8d880749c0716f49054dfb940620a45044de9a1123e9409f90d89bcb0f1c1e280c51f4519ce32686729b9f0a0c6e74dd59d924df435d4dcf800a4f8a55dc4a315752f8630e8be09b7718d46634b21854a2c826dccb250da9369650182a51411368e11e82c49b3b41eca51416d82da447c0b6902120ed0a2e257828a9b37340c01582171b8d36662c694049af717246a64d718b7e144410a853e8daf112436b4d6d895e4a244204d478d02128447f44e19a8e13826b5c5cd0c8612ac9334d47a50e210269ac6370cfe1af41774a3ba54e4cbc69a443d97b228ec5ea40a5887a0292675c64d0d8619c2442c37f256a2212581cc8f19d6366460c8d9b057a2c0a69fc67b095a2582695c5b517d5349611783bc98433ccc6104d218b922e7a05fc57d017d1e4e12891928a4f16d431987df0ffa17143c9852689bb12bc26e4d0b89661372679ce79256a14e226ec4dd265e517a678c6770cf6380a652c4ab180e329266bcd2d02611cae254872a840708cc6d08202964b16d42d48b24999f0e5c1cf8c48997b18cc31a8c98885b351c2164a65841e2992654c67718e1322e19392ca99134a7494392a698e34e643038f8c98bf026c07a4c5b8c8619145d5445d8c621172621d2bf1a5130e659f820f16491dc6803877104a6426a56bca0d0726283a531cad7140507265318dbb03922b92611c00f24e604ea2bcd43508190cbe2bc832e982b1a4c3508364947b19f433c8a3c97e7193431b8be18c4e18ac66041338c6204ca577c645096a200a576c577199d1f661d082ae8f4f1f646b545eb8cee375205fc0bf0bd5180632385cd15d9149ea5184512349117622e86010c064fcc29340198c02180c3da95690b02006205fc7a7017d2bb6259880295d3367c1c98dce95af083c50240a5a5ce029256ac5c9167d0e6e043808304f10286050839b20011d8e2528e0b0ec60362562c0871f7d2b0e34b95fa94d3028c18d84a9267629140ce409f8952027ca5b415982b24932529c1b71fc129160808c7e945f31fc21849e987c63b4a4cec6192999257607f813092a300a4a6745e1841a1782499cf55182a3772496ceb317d1243e0de895c920f086c08648ad8c6216c436a4815955647a461147918ef2457462e820f17e517f63188e70851712cc57442318cf62ef2055c0ab006a1e4456a8231191102ae2d98791021a00d4145800d015617f432086590cf229a2055c00d197a31c405545fd806a1e445768ca72a66368a145c28b001a16cc40a85fc85171e4401a867d0516387a2fec00d0b6635143c880350c5e37a46f286790ff619643d485fb0bf90a2e0068791006a0cd41458c5e909f0e4c23147918f22003432a884f115a2b5c33c85ab1ffd22b645681f702422e12456c5ab1ae24b8c6bd484f967e19e42d589511905147e09082d50a3e51123c8c00d0b6e1e441c98b9f0cf22bfa3eec00d145e2cfa2fec5fd0ca218bc35f9065125a0fe4a9e92188f2318bc4ce85fb0bf2445a380c6770da91b5e1d88f3907d914f65298a4483ef07dc2fc8605253d145608f8c42889b1afc81a41f58a3207d2162c51505890e1e2228386887319dc76644138c6622b21ecc3e722110e76043870086f7191472d435f81da389a197ce9d291a3892086c32b02190a6e0d081011aa50a2e56291e919e10436006828b021a2e4c5d18bd7072627a2145c10d006a2f320abc4a31d45045e9e7811702ad043601a810c84c7556c6df4231aa6635b2086c63d0cee393c32c40ab8cba52ac3f940a78db6591a046c5cd191501be18c87be806b00d4286806512160e2404685bf1f8a003431c810d00de0c6c4838811015501beb2286531ade012c1bd83a3014e09d41bb8097056e01bc118857284170c6c839410d806a1434032890b001a1a0c161935b066a113c1c4865d0fd61e1422f8811225d019600680350416019419a91b307120432105c00d0caa023417b8c1708f23d1496f4065806a01948d9800d071219743f587851ef1)) (q (ReplayFast.packedGroup 6 0xcd45218c07027610cc238910f065615d43368d2901c208049c382730122170c2998c69223a3d4c66f8c091a26352c4888d4c8123127c26184950c5605a423886370d4e136c340847d0822288c12b82f12386414401680910dd61dac3d084bd035e30447bf90ee934b27ac5584977947224e67fb90a08d6f0e6428d42fd9a361a0424f86bf1576130c61686870f6e1d6c3e28939199211ec17e815d0d6e3b64ae4915f12ed0bf65f58b3f18ca32ac4d282fd17a124e668d86bf185a1a0424f8abb0daa1e1c3bc8761193e32b492f838921a224e47698c751f3e37f45f54abb9a5616c423d8cc8956717247c3425584aa05ea53dc5db23c929e656a8f8694d330b436a45498b0e01c438441f38b0e07ca214c4a5178d0b661588a0b162e2d6c5b98b2f16fa0a9408f90a7212e1524851429d8c92118472486370cfe14342148a690e120a74b30856f24ba0b647ae429d9a9e4acc22d829d2b9929a632484611c9216fca4382dd0add298e00a8abe94b7008400893df043127ce0908f6c83af075c41883b313e528be94e9295071a2dd24f0cd5d0a75272632186471be524b6287853e82df4144894816f215924a67ea8bcc923b298c50b46898952170434447e18c8a12cc31987e091e750bc75143ad8c720eb2241c0390586120a229c45311e5098e44b85a90b62098c53c4789801a197229cc4a90636028c29c87888bcb00342f24917a1a62bb2489c4a52a09242e4c38e0a8bcb272495087f50ed21792271c91d122e244c271890a923b202449482a5122e242c58e8641123924a649489171216244c59a9079163924a64858913122e16c432089e0923b446461c491796420ac417b91a092270034485cff704362e3c15882f722c120e6635829f853e20e242fd0e31f62050489847e59e2e30522a5d18923da152c8ef4739a31615248f0472d8b9a17245e7472b9406588c504443f81860a4c21f46b3861634ba14cc47d0e5909160438c67113206ec185824505321acc18d801500522dec1d4470f84ae1c3c731457b8aee15ec53d47078e0e051a38eca5b039627c235ac631263d1a3e74d8e990d491a2605191348cbf18dc35e8e228c4b4acc6a7845a847b161c11e46198c721caa12cc25927b21ce22b6c6c50b1a39a20dbc1b711f914e60cf82352425142615e865d27d251e448987f489e735c4681858d2c890c362378d87281d0a362be902484c3086c1589166847b16f432686370d02521ca78850d073e333c3168001196233520f9c64b0cdd075e494816b95162ccc08c8a0e823b36a467c891d19590216284909080e3188487a85bf010a14e41cc8071285e053a038c68f029e01c403b80c303e609e2042c68d0b7e021408e853504ca10c208ec68f0c4a188430c86230b7e24b41cc900b029d021631090f50d1e00e42df808504f64d6438e8f15029d021634685bf0a6a10c404d8084821306946294085829e3c3c7b140398c720c6c084933b1f92040401c871f0416354a01cc10926760c6c7e4810100721e2410b816a8073075c344810926760c6c7e48101010a028c31c811d1d9a0e5c01c8c3b286a0c34a6d9362823b042499d831b1f920404042811d08de0a34a4d8e0512160e5c015823d04c10a36237828d063604247e481d70d1218e40ae8d951191075e344810926760c6c7e48101010a18e430e861b21ea075c6e3890b0cbe0e641cb8cd30b290986995928483af075c084933b06363f24080808501463b341cb803918760984a6d928484c3042499d831b1f9204047d581d78c3643d4084933b06363f24080878902d708545594109821200a401380171565042605185bf27d605aca4d84a92c5e075c22084450806035ca7d81db00e23b4c31c831b03c2047408482610a6a14c43b7940f03e6543439581d1073a13cc17b8cd30e82217c8e34261823a3daa084c0a30b7e4fac0b5949b095258bc0eb840306363b349238a2f0f1204240cf41d783b6075c18d85bf0c723cd43df84ef180e174476687e482d70474254831b0c72245ca1c88fd02d619fc39582610e5a29a46cd86b5180d09861cb8ed282d723f4534816b0952245c2b6811d287209843964a69823a3e647b5456d823a3b347b54261823a50e437e8c06823b04747cc826086b71a0ca6d92a884c312a4051846f04c24cec18d8fc90202028c25485bf145d098618d85bf0c720d6c31186190c4218942b68d2d125a009463f819e823b0984254831b0b7e04742a0920906aa29a2130c08911f904760b5831b1b36047499d81011f91047625486390b7e0474a0792e506b504760ea80a302d6366c5e982171a0612a431c89590b7e098408e80d711fa1cb41de815b1575047631c81f30239426e3018605278d41ee0e382552b6141de11e801aa0e70fe436f4f118c6a202c4b88687038a0a843a7933b293211ba489c20d0ed23c42066c0cd02223d543a287470ea21d844898eba819b12a4051831b2676067c0e280cc9267071449940b1814602c43b087470ea63d54a7f8ddc81630d1c1a281c505423f24237814901613db63198f6ca0a707144d14cd7a39e445487c492d8c7214fc345862c85f73a3417d892d19ae0872496c92d0435277629a83a08da71b4c36184f5094e13dc94b8f8913ba177a369c6c309ea129425384f71efa20146ec8e2506a21b4c82985871f121772829d14111bd) (ReplayFast.packedGroup 6 0x104c13c87fe8a2b283c31984c3143619e428a8a0909aa202a28ad4050975134e50a8a0f0c6612ec50685b309a6279c50d86792702501450444d3942a28442698a1f1566286a269ca0f142228342d98a150c66134c50d867912c1134e25d86bd142a283c31984ab095a528c50985c50416280c50d801d140e08dc28586091c7509e62e28c13262102fe05f84bd142a283c50886330976134c2c38f7d1b6e287a05fca150976279c05f8a0d09a6192c2c3866f1efa1b1450f8a0903c619dc13c44d3942a284425d8a191a16287c643910f050a0ecc8ed40bf93ce28545078a110976134c50c80bf050a321c2c68399143e275c39685db09660fcc8f78043210e48b205fc0bf1435134e2de8853290e08341c4947b1409130e2d48a1a897b16cc2da8a0d0072280a25dca1d0976283401a820d0b6628747bb8a04897712ec50f8a1d142a4b243f9954f142112ee5028a1d141e54cc4f380391f6a0bdc23b82b11b4a468a1adc68106b5125631d8b6e87b30f647e243bd8c360ef2249c3e7232d0d861b0895088d7014c6a944598c7e272220fc50d1b61054e0d58152861306ec18444138cf2104a1b9c63306e505160438144864719ec19143bd8c261b72186c5ad08290bf62da923085b304840d842d388e22012162c5872cc10a7e2da8582850b2cbc5058285168e2dd4a288b72850b282c5ba831f16b60cd45c182851caa2de2142c0a7165e0a1418a868316ea1ed463e85a72a862dca14ec58705390a165058b7316ea2a1c1428b5b038e5004403878c850b2cbc5b98b751416514418f8b4684f3072c77789cc814f08f45b88b7f0b5a2e0400688df17064b2405387f084bf18bc7d1423d847a2e04597825f007243ea12fcb81162e16d43da8afe847b08f428c88df17062e043658f96848b0c546de8b592b2508f652787b511762dd44ad8d56843f47a45cc42058b5a4f220d8c14d1155060631a85b50ff905c60c085b9041e0a9412f863524860b540b88c008303083c2dc901482ff083c11b82051cb905d631c947282c316d4610411d85be291a07cd42f1c3210c2050cc450c0a550a048c45129c10196856866d217d017628a8b9880a705fc19580a1001a0cd47cf865d038a1fac91c84d300a628dc4f585a91449014e032832b0302014c2f180910f8611e4a7884e300a60cac17b805c8123028419584c300ca003432e87eb0e8e1eec0bf906f03023e7c0e29239067a175480485d718f63d14048833511da127c4af881d01f2193c34081490926058478e945526b60094009811d0b82185413989d10c5a15542b1820d0712140448c82d50a4a329a08ecc4b043e1dc45ed8a9f02ea2ff2050c18102fe03e40298065201217142eb86bf0bc61754195906f0d0202843e18149037603640488f9f038a31ec51c811d066a06c418e8221004a004c701821f047a1dc45fb8beb1806309208ec3350302127c26180a1092a101403290090bae41bc3e181bb0baa3e7c63d85c113a20e240bf805314720364048881d01f21a0478e94550c2a09e42b18fd3023a080685b88e520cd028602985e30402091423c805d83021164032906f01423e7c9aa805c848b08040bf80f900a6019480485d70baa0cac8378245067203640488976848b113c0bf80530656060435f806520121714340831d1c0608f451c8d0d2b4e0a1412290b118490a1663290bd193d09166868285048a083c8588dc0850b42c467a4245857a0b4c3a287511abe372c8178dee847b2b245668abd16162c1455682a5041e26aa100c053035f0cac17b4181a0ca05fe5b4806480bb349402e40f980ca2da4094405380ca1754327906f1f3e20e4094868100ca193c80485d50c6e178c238906f0bae0cf406c80911f3e31ec41c881d20ca08f419a88ed00a617044e882f126de298a029c06520de193c2ea8f9f1072130c35f9065047a127c19e833512be207480485d701b203bc63d863706561a04110831d04360b1420f8e0100a60ef2070c8e70ee21604436409181e63e7a032cf9f20de130c35f849f00ca02440ed817d0f86126430e829f14a620e2048c12900cb41bc328806510720382032c0f9012240dc2e285e309861afc19a86510656127c34084451f12126424a8c0708f205240bf862b23e6095c17b859118863d4c23d8065160503e6048903709861944837849f01c220e40ed8433088a112424c817f11a6127c26186bf0932041c19a832b0d0203e423d8221035e060417b8938835f003417b91c483030cac68d84c31a1a044c17e818121e2348c6d482a51cb5060608f8a74822728ac5f5811f184903e624f84c30932041c35384db08fa060412b80f9001a245c6c881af17a221fc08f857a81f3477c86191eb222203e423581130e0a12ea0d7c00d1461060624f84c309321254328829f206e0cd4195868103020a1418682448303115c271830d10ce09ca070c3351485024624f8651053e40dc2618335038a290c2ee81db088a12640c0817f11a6127c3409505098640dc328829f0bba111424a844f067a178c35f83351486301c09d84710b8a0cac0488ceb05ba31a40708d351446088410d898d035e239c6fd90c3023e2c42070d10f01c21f6446f40e18b4e11ec11080e1071214dc5449399035f2c6c44d8a0e81c30abc16c4091893e1a04a8284c3206e194414f85dd088a1254315833d0bc6))) (q (q (ReplayFast.packedGroup 6 0x1e7c3ad90cb063e2d3a395c32b0ef60c7c36286370e5624fc33b87a1124a23a403e807b2632105c03788648f4316d42d988cf1a8e248a395c6c50c6e1e8420b806f111201f403d807f21961d5c3ac877f0e3248bc8fe8a730b6a1caa3d0c08100fe222486587570f8a26142d089908ef70cac040807f13c624544ea831f1276432c98d87568ee31e049d1476b810201ec03f926925ea16823a0c31f10c91cae4358d4710b51c7694e892a8e0b105c3df46fb801a16e483c87dc8dcf0c9c81846dd9f724c3a333cfaf1bd1193e90087a90d5a3984714463f80560b248134207866a081a30ec00d213a569496f4617947242022afc55f13fd178696f86050bc1185694182bd16ad178e6b3955b145117861678fca8baf45647c880392b4d172e0b5891c8b6f3a2474586a483bf2bdc25981de8b07160c7604413894a104c2de80f885db18dc33f864905d9160e2238ed50b161f422bfc12902ce4aac751457b82524c546a78e8d00e20bba2b1cc690d3e242a294c5291c32379480745298e824ad47d4449382ce39dc13e43eb9d1a4c521acc635211d0b4e1c98529109d0a362e491b6835f0034317828d25421fac0d782d31a8a16bc71542d38fae30d2146d5bb001a30cc7508df083bf12b457e41af896612bc37d8e731bad063e87f8fdb0282451a075c65101d6063c46382d7134e16448e2418f81d6131c0c786bf205206bc2c882d705a506be6b2816701de011488383ea831f13b40758471094a185c246867f0c52003c4d3859105ae42cc87b913f027a05c2075c1af051a310446380eb0d42014c0c7840081d70a3416981af18820d6425286a1118e123402981df01d61002146c4a5035e1a74246867f1846014c33f833b0656080c4c141af851a06bc65d85c10656138a0d7c28d134e16440d78f48891b06d4226428d894a1afc029867f0c6e118423888c70b96131c611848d0c5a53e4146448d8cfe18dc25286bf08e2172c61188c708c21234146c493051a05c2275cd8909d62c622abc5571d82528a2aaca4702e115260be812881bb3e9406e902c8a7b43547d0813f210514de38e8a3e8a4f047c7b645259cba2d3a28ac58b280900ee259867700764992269c97d1c25130e3258c1a897b00d410686e6897719e47fd449585ea18421c7c63512e2347c34382a1041a1d6c6e4827482d705ac08d811f15010c8e43683cb071e0e4429e8ad102323202146cfe9221a04fc0324125809e1f8c092958b0a5631ba0b8c495016a285c0b88a0d0b6e18c41468a1f0c9a12ec13c8323142912ee1468a1f016a285c0b88a0d0b6e283c56b8ca8851b0a3408880b5142e05c450685b70c62283c56b885d2ac20dcc22e8a130f5a247402984a3063628542728a1b038a19e4a094495816a285c0b88a0d143a15fc45a8a0e864736dc508428d816a285c0b88a0d0b6e28145078ad71ed905c650280b5142e05c450e828d02224f942d58a1a851b0a345048171143a02d450b800d0cba1fd43b48a0520f2280c19185e113d90c8e0b88a1d016a12ec50b4171851a282450280b5142e18c431b8495142a12943618171143e19dc1918bc7140e03344f38f33102d0c8e0b88a1f0cee125450a86c30c6e281405a8a170c62280c48e85b91a3e1b5450392751312217416a4171892a28543618637140a02d450b81710646279a0b8c495142a014c50984a50d8618dc5028171178e281c16c8a0e82e3125450a8053142619ec1468a09140a02d40b88a16892b125425e417182e2280a25ec28d097a279c50f8677141202d450b86310b624e0225ec0b5142e16c450f8677051a28245028f11016a285c318872a892b18dc50280b5142e1af424a8323931234d45038a03123a0c8a24ac28d09b6135426184950cf2286a24ac28d141202d450b863110150a36146832b143d0c8e2dc8d1e851b02d450b828d140624742dc8a05063e1252146c4bd143a0a344f380b5142e18c46a38a13143616ac18f8a070646284225ec0b5142e0a3425dca1b0b560034502885d03ed0a3650280b5142e286c2d5828d123a006c24acd1f140d0a3605a8a171436141433c86670aea0034a028a1c84f315d42c08461050902fe253847a816b284405a8a1d0c82446450d40b5817e09e450f80b5029b11c464340b5851a28640a68a0d14220a141d9857d016a283a146c14d141a02fc13c8a1f00a6284c33d8a110c760a142f78a0e829b02fc13c8a1f00a6053414e8a18829b02fc13c8a1f00a6284c20982850b7a12942a18e71141e28442be83b30c7232ec33d867f0d8628140a68a090a4e280c0e8925710ba295c503414d94260c64a13877b13ce21745038e3d029a41d213cc279141a16f405f84a508260a1450886450cee1b0c31c8a0f0c66114414685750b0e286473883b30b9a281425d8a030b6a42c457789e7142601bc24a44bb8b7a02fc252841301f238d40e8812910ba42e433690aa892b1e9c504428d817e104c2de828d041a12542de9487071202fc2098a050a921c24a3d81d113cd125650882850b7a1a9c50c8cf3076615f42e68a7a851b0a143538a110a82214c95a872d0bb60a3450c44138b1a31044eb8165092909e605f86770d86284450785ef050a16342389322817f12ec13c8c8d017d09e650d84d30a2a00e450184bd0b7a28545078633097619e400e8a070f6e1f148cd94870712) (ReplayFast.packedGroup 6 0x25bc7b88f5723f9061e040807f1ee21c5c38d87c5030d132e1d5835b12a61dac4a043ab8cee0d6c040807f0996254c2d485a10f8a0eac47744cb894201e43eb831306121704a8280810dbe21ec4e1840d83964a447b8430993aa0c241ad895500f221f4040807f0cf216a420687fd0ff61c643d48f710b42271402989e2881b18d448a439d8b523dea184c9b5131601e443e807d00f61dec03e80810e2649f4395429786620362144c6331fa101e6461835b0b4a01e2042c11f173101e6042807900390216042807d00fe223418087530ec222a49458820810b01e4468891f00fa01fc04241878b4617d4343408591de16d45394079810201ec03f808500f20a5c0c3830920821abc1448dd9067f236c6a942898512021418486af00f6020403f9041052e32dc73643378b7e521a144c079052e021418486af010201ec03f904101ae03541444309852e0c2406b80d52c320cfa184c29700f2021431b807b00fe0cdc733873f073a10343248d350612387a206cae70e7d0e76042873f00f601fc7338187052e01e431b94a3267e0c24a07864d0af10cde0c3829700f253d4a5192c3052e01e4a6d4187838601e414b8085192e48ec31b808100f639bc357928526c61074012862d09a201ec040807f2082035c22584471596061c45b4297810a01e414b831b066e12a4481807d00f601fc20690171fe2067c628839d2b0e50e4a7c440d852e18dc711808500f601fc185903d0cd6410a19bc90327d50a5e03c829712fe10341c29586852f021403d808100fe410418586ae830f3c8c119903880f3021418d84a3030e05740ce943900f20574357833700f2221c0ae86af082e541cafa8296866f128c18d815d033a240c32f84030dfa0a5e251831b02ba06744438c07262a328c13e4187830e34d401c8cbd052e061c01c833700fa01fc4e78937112a2cfa19bc08100fe48aa14bc08100fe274c14a89da830f0c6c31b81870d7a1c120c3c4a3010a0c6c03e807b00fe061c7089016830f1cd403e807f12d6272c5a78b990b6619dc18086331d61021618d8637052e1af438280850146061c03e807f09960cdc4b4892f1fc6241219bc07d010219ec19b8f5a899701f403f8965124a3f8c47d43378c621e7419b959f11ed0cde3cf875b0f3a18c4865959f1245061e042807d0102061c49a89b1121a432c3ac879d1eb626020c3c085052e061c05184f300fa020403f961b1a5e448a042c297030e028c03c807d010201fc19b961b22463b3c76882650996107c45b808512de1dc48fe44cb80f2061c14b8337014601f4040807f1c9e19d44d88f7b139d0cde04b809d06721744265833701b119d6051863100fa020403f8e4f2c363b443fd829524fa26147ad89b2890b432c48d4469923e432c477429781460a5c23489cb0eaa25d2234c297014611a44d68485096a2662234c0810e8225a4928896e852f061c251809d014601f4040807f08d244b4892829725863abc06a8be288d3128c03c877508d218fc22b9586830f01f4040807f030e1af43ab815d0cea270c4e58b4f0b424ed4180467582ba028c3598674890b01f44b589c3139612144d64757830e1af403e87571386272c4d685c9189e26623abc0a30cea1d043aac07d010201ec4dd89a924d2485472c4741810201ec934876b0efa49f44b647358cea0574359c07d010201ec03f92690efa1d443598301126d1ace040807b24d21df43d487510b6601f403f876b0b46527449f467580fa020403f897512de168492887d512d21d6c0ae83011245061e0c3831b0c6e19d420b86a48b4b1acc2d2470380a6586a359c67506361efa33ac6751a5a1acc38145a58d86020403d807f0b4a19d477c8e671e3e3b5c398941c8b4b0d6c3df8315113e169447788cb11d219f4319807b00fe0bf42da920c8b4b020403d807f0b4a047c96e8755125e233c48f8053127e0bf439a87a90b4224da2d2c07b00fe20d4412882f21961d5c39382fc86b71694461929708e21d0418c81dd094e23cc040807f0f7e1a0c34086751c6238dca86835a8e83169446187a711121f5c3a0929708e21b1c3da83170f861f443dd47b580fa01ec42d88250f6a23623ebd3e10ce91f4631b841720d61f4440d952110891f4603e807b023e4b7451788790f1a1c6c91747c3894a23fa3ddc07d00f621ac41d89670f6b43f491747a791f61ed441f47418e8223ec41f87a70f6b21bc08c87550f691e9e94b847104961eea3a0c889252e11c43d3824b0e821eec40d4741a52e11c43d3824b023e1d543a087bb8632077425388f30f761efe20b8c7c8f7701fc33a8ef91c611e9e0bc871524ea1e1c3d3812128991e9e5029401120105e603e807b245e05e408d8a048ef748bc48a472b9eb6262a2d2c72b0ef61694428877b0e5616944da891513161e8608f92dc8b4b1e9c2d288fb0f421e7c3ad90cb0f6b0c7c492479988ea4a5a2d2c41700fa020403f8f5b24fe4b743cd83890f8a1e64502811b10c20c643da88f7095204bc59f867f20ba246c48685a5290e22da3dac08100fa49fc1c6957311ea36644864799810201f47ad879f0eb61e6c3bf87990f0e4b74362863700f64bfc09090cb105e206c711926910751e9e3d389968eab1d5486547a7908a24144bd9451063e24ba3d0c07d01023d6c8fa89788ef71cac4d6899908aa01f404084871672)) (q (ReplayFast.packedGroup 6 0x1624286855b11420e2428782890f121fac3a3820d059e182c30294f10f0a18bc3bc845f1021156e287850d051253c42a9c20d001a305c12f4523930e386429f42318f121fac006862f0ef23514118450f801a3f2a284c21721ea00d21dbc20d0b6a3dda12fc25f0bf2181438843a58c720e9203cd36700f21b3a117c0791ebd08ae6f58170835f249c0b840a58ca6143416186830c723302015c2850a1e0cd4284857500564e941db92de8057165c28480351fde0e7c2a98fcf0d060b0c32990850c5a08bc2ba802b0002043c6378333006a0e7c2de8335063e0ac411782c304560914ac9865d0d2e1a8c3f587e90f9a48040d78523014a230427d41afab7606bc30e4523a46641440b783f504a22aac7ba8aae8a1f156c842865305861a0c6a793bf07c222e488e4509863e3fdc1588b27063e3c9c794962316d913f679b823289e735e48c844df898e3562268c5b90a4500663538018899719b488e4249919236841244469866a10965098b37172e2e94a288b4c80332e5c05383910b6216041e5801918e1096659f8dd71b6629c4a288cfe81a336bca998af8814f2ef4068825908d20cd459b80a70072132c21240a7966e04cc65c80a7006a0834268865b0fd61d1c72e8b4c89a316fc2fc864109a21d3c5698686899716fc006865d0fd61d1c26584d18bfe24c4167820d1f89132e88c8afb2a6636ca244c6bf0c7219fc14480350c52186c2878e65192a137a234cbbd01a211a412c44878186031460544858b665642234c32b166e11a469983351cfe33ec6d7953315f212146c185b315fd1216006850888d30cd44458d8e884b355456794ee882f047c0b84259977a04cc5dd40d1977a109419a8133166e105c2718259177600d420694f1177203445db4259841a11a461e8d011a720a9412c8e0888d35774106800d1116097a212c32b177904ce59b88df084a05c43248b97023e3e2c5d9863b08c205345db8575176a2a6c2d8908d066a2d3433e82bd0266052c5c48d35151d10961958a41084a0cac6934425972e0caca28833519b1105e63c8d5514962dd4a28833519c110365ee8b1e8757597c6bf8766873b047c7bc435b849e094c8ad42519b6a23741289160869704c4094430987962312180c477215d027e04f8167062e1ccc4c38c1504f9027ea0291c506120ab42078301245a010499b90ad02e2047c04f810d1741027e2e0809f02d50c268e2831706ca305424986c109fa0bf2180c2ad081e0114a2542fd9ff2471a14ac5911cf21652144ce790069061e0e68b9882f3077425386c71286243c78d417781463cba040c2f7010105ce0888538810304a40f1855f0c2d01fe319868680fb0d440f1407b8d4210948028a45034101e645e8079001a01eca7487ce80f719e403c862f010201fc2d485a30bf6415a03cc07b02f20d6c03d80790e2a1e1c47789452982252203dc07b00fa220a03dc07900f601fc15282fd0e4e1d941a581c7104101e603c885680fb01f404081770e2649f43a88295051205cc48290cb066a24ba0bbc17300f201f403d817902ee21e4482922f12f505e603c835b00fa01ec434818711dd05de03c807d00f60c040bb8179038e20fa180c86110de1e8440d42959eb6121c22a8978851305cc03c807d010201ec14489bb110226447ad879f0e36132a144c3ab051210340b98b99135a01f4040807b1eb61e7c38d922f16710a260b98f2100fa020403f82890fa61e7420b8301073a05cc040807f052a26c2180c17306121b0c79082890fa61e043ea875b00f21f5c03e807f08d20c048fe892f12d20c4c701446982e63c8414487d30f3a105c3d4807d0102121c2fb85a90ff50a260b9808100fe0a242d0841780fa02044d98489133d0a26040807f24fa0a242d086b5139d0a263cf875b24fa0c2436180790fae01f403f8417060224dc1898e0312de0a244c24417810201fc2d0440d80f2020403f840d0f361f142d0887a881b05cc03c887900fa02042448874875701e4206888110f601e40b983ab10f110361ad817300fa020403d840d1376255c0e5879508aa26a2206c1731e4201f4040840d1ee21c4c38d927d25d6241431a86870b5226ca206c17306b601f4040807b11de2534975879f0e36061a1d5c08124a105ce0b983ab12360eac03c835b00a62184477840d16710eae0b9848506b6255c23483ab13963dc438a89910f0e048494e89a887570eac0b9893f06260c2403c87d7082d12161d58053090a0cd45a7448588d20eac1ad8335123e24947b881210e2a1e1c38e4469875605cc03c8881066a21921d5c0790cfa0eac430863521961d6c34380790b5221ea1d5c3ab00fa01ec2428053167211a45cc448582e601f403d8991090a1d6438c84cba45e246a242c17309090eae1d5807d00fe3dc4389875106010eae03c835b00fa01ec1d5886888d33efc86543ab91de432c3ac8719030f48bc4a24173830e0eac040807f0b421f543ad807900fa11a4180817310c911a61ad846882e7020403f85a10faa1d6c38d807d00f60c044748171038e05ca1d5c18700f201f403d807f10f624dc18087590e32408c59f4187861201e43eb83130756132c0c384d11386105e24f84172a091346040807f0b421f543e9871b0f0247f403c807d00f621ac41d81c7111205ce08c8172830f19dc26885a90ed6061c43544d190f6) (q (ReplayFast.packedGroup 6 0x4632281c6370c72030406280f101e603b428482ad0a06143c0b88b8f1db638e4289c50102861fbc740450f8d3618e434c810d0862143c48e800d0d361a7434886991cae3bd40a181410d1e1aac75e450f801a3c12284c0f301e203040b8863705ee3b8c42a8143099e1fbc43144f98c72184c307863707fe0ff415984f9087e269a268c9a709a1140e31c93af1bda086a280c6390286050473a83eb1d49133e2678eac89f318e431b8fe089a318dc2ed81151ee5133e72181411dc5132e5c78e80897b0b8c74f44898236322210fc4a7043d121e029829c86f316e453243318b9a190c82742638cfe06d42818f0a843f1a0c10f425d854a51720fbd0c3140242da0afc66d2159029600687890fd61d1c3c280a504c6057c12e8b3f0242147c0fb425d84ba02920afc00102be19e454a415f9b1e02960af8263014a0a5600695331f95098e243800d173e2e7433c85a9113902960008a81151600043c487eb0e8e0034243862f014a0cd413183790ef1029600087890fd21fac24383350e8e18bc13194ef0ef2029410682950a0212242d48b0706622bc2244c5a91f29029672e80a50ab5121e01580010f121fac3a38487066a098a243c7890fd617f40af42638cfa181433c8c631f2a0b420afc62f066a1e243f5826302bd121659c8ebb169d057e822877881a316d42d48bf480030004068801d001a3f2c3c487eb0f0a00342f192df0c062944ab68a3c81a30cd406882630f121fac006862f0ef23f2c528839d147903463c487eb0e8e003401c8035041a018c2f040018656194433f80530d7e00042538485063611ec244800d0f120cf43f58335090e0cec06c84c70d76057c22281c511fa034491c8b5e81a3393c0684489894e4fc2242c3350f121fac029862f090a317444b8778890b1e243f5862f090a19ec2f18778890b1e243f580530c5e222cb1c447395be5074222819127d5034631787790cae364c1c98d5a80031afc19580010cfe11cc0688e03066a0c72068c2630f121fac029862f090a1de433d80d119651216000800d0f121fac029862f066a1e42239c47300021e243f6862f2c0e29a2239c0010aa602aa005c00b1ea623ac4f7425f8c5e1de412f8c5c80c7225c72e91f080030cac19a805311161e243f6800d0caa11cc00084851162014c0318488890b18bc28986d488e70cd4029888b0f121fb431782630da9117e1d083e189960aba128cdb504a2404c82343b7825205c40b590ac85ab0b542a542958caa00d414a900c85370c6414d8942873f11e4814432d855a0cb21bcc379158e16bc54e4379857a0de42d78a9486f320545538aa5187e2aa21b9cb9928a22d3a199c66702e10cc63238a9285ab238c39c429f8a4a2ce2145c63911464704295925d05ae3d72144d45116bd09fe59e8e5d16a508f62c68460845b1b744d1421f862a541210ac20f09a1077e31a8eca821f4a0c3058a6a814b17fc167837880ef390403b85408057143c052802b076e00d2052c0a5005700041448709047a0c7c32a82f70055029600082890a1e194c11e831f0d0618e428682c30c5a1e243fa87690fd61e143a3800d006a083405282d502223ddc2dd91e92566353c22d8843154102965fd8bfd17fe489c5fc402b8caa00ac05240018ca61434284823d0f4a18e4161821500020c4c2df86830c5a113c144850f0f121fac3c2800d021e00e40ef8cbb04fe0a2c199822d1c8e087c9268389269a07a2145d5bb25be3e3c8f485a91b9909fe01c82c30b7e1a0c31c862d089e1e243f58785001a14fc1c4821f0c8208b488c845f1b9908b684e87bd096a08b48f48a8e845b17246d9421f845a117c31e827f15b5085610a8da283bf195423980390f12003419a81df045a18f410f827f05164dda13fd1e92232369a10fc21f15d508b657a95331b55077e26785bf0d0600e41d2800d045a2ef40ef882b218d077e25681de845b00e4006822d0966077e10f81de845b1904a62410f821e08f418f823d066a143c01a934d0ca61434284823d0f4a18e4161821500020a24189800d0caa09fc32982c300021a0c316830b053e11cc116429f894e067ca83923484ff56ec96f84f91021043e329850d047a0b0c3d286390d06142401a8215000215e410682891de618b428787890fe21b6c0068335061e20dc0878e4722420a7c062827f0662447416e92050ae6171480f8b92866340d47bb429f86620cd43d286530bbe41c42b9809707c20b7488e91c71ea635ec6a8423d8a1e0a24242839f00720dcc33e87890fd61d1c72e823d0b7a1434106853f07121e143f6862f0daa16a46b3925f185d08f632a829f04790dce1cf8485007216f428687890fd61e1425e820d0a7e0e242ca8b490b6a0dca2cacbf117dd12f63c487eb0e8e143c144839f090a00e416785ff0c0a003432c894f053e44645fa44858a1e1e243f58747090a00d41068e5d19ca190488c8ce8890b12f4287439f8a1e1e243f58747001a0e7c01a820d1cba165416786050bfe12122cacce323d22b022c4c4a500e20eb21cfc39f1692143c3c487eb073e1d1c3178589274e16a47aa811914c116261cf8adb0c824464571439f8b7a14342c4820d0a7e0e7c1c482891f9e143c3c487eb0f0a00348f4850d0c72117c92f844f22f221dc3408cd28b13143c3c487eb0e8e397416782d50bfe156e88c8f948513) (ReplayFast.packedGroup 6 0x6430c822d280a15d4642832b0b662ae45de422d80da000405380af007e50142ba82f50d8a0ca418f8319003218642c38d85196a33f42d986350cfa08b46fb822580c23c6c0e88c8a80332ed400080a7015e50142ba831f050a00642d888d520fe2e5a01fc495007e4b02058c52317ca1a7c05841338636158a053c001014e11c494b80af815e2d8a053c171174a0f2c05380af026634c46368b5f023e4cb2099c3cb014e000418f82f51a6e2e5c099825b06e62ce2099c13328a2173465a41338b9a33f205ac4710ce502be59b80af02e204cc05a867706f22e5a0f8c57d050904ce0998bb3016a05c45cb87af174904ce58f813303e20a1405780b500da2ee44b185810b921a242338b8883e30004361806d015e07c44b984710c76129c05a863518b610e20f8c0a30b82100446341338a3202ba05acbbd003202ba058c6a111e502be0578b1f016a02c4000806d03a21a0c326823d007211a45de8677050a04cc0f8822519ce17bc67742258b7e0c6c33b838e83e316a412c4133816201b401c8ad300da02c401c8001016a193411e8285172e05c45c4838d0a4d02c66e980b5015e30dc6ff80b11b0616b46c98a6f2a8636ba058c06d0636000436184a7016202ac67d40b5815e01b40f88133177a19dc1128039016a36042d98a6d1732550c6e840b5977a01b401c823b14b229542d980b4847701b401c86770c6a07345cb87af134635da112cbbd186a289c60e87af185104ce0f880af068204cc61a840d0756289a099c00102660f2c03688910c9a1af46ea8039063619fc23a85290ac60a2a0f8c0af000201b461b81f11a6a04cc6c183351ba639fc2f78b9a83e337d45de8cf103e216a46ff41f18c6a1fec9008dff2bca374a05ac7e114cd02be2348bbd176a02d42da8ba5146a2e5a000cbb903e200045dd87890fd24804aef802b176d00065dd80af000201b2057d5bb17761e2405787ea83e32ef40368001177507ae18a81d529f901b6036817083830e4414241b98b1a1c820abc5b10c620cc209fc1c7101504e62d4810e80db01b409c8a8f038e2d8a09ccb3700da2d8c5cb839d076903be2d8880a815f18bc2fe84bb1bfd02ae003842880db0c7c212405f8e8a1d1c9008761107a1ab2003cf61000e18e431b805f00da450c09f406d80da0fa4842405f80da18dc1ef8478800f01b431c869d0d32001c021821b1e5a07ec8c7400780be01b400386390d3a18dc34c816704fa2e3c781405f9e7e01b402f80ef000e1a6c31c869d0c6e1a642498167008a0bdc218890680bf02942e280ab095602bc006823b00be20aa057ce910252017e036869b0d3a017a055c0ab0c6e11dc7b040ab8d361a4427d408388923ad2036c139000e18e431b81570a86020c0558e3f1e323c24867932725de1b8403683cb0b1e165c79d406d800e18e4783806d1df600b40188e8d02563a12055c6370106055c2a18139000e18e434e8699015e086c746824b1fce00540f58e4b219e3c4c14182251c5a4bbc3a186e105520d04055806d006204ac431408383724d340fd8f2d00a200b40ab81390382392c34c869b0862150c31c8f131e9612c41e580828383001c79841b9800e3cc4057ce4b02723c4c0ab86371e0600cc2a186391cbe4bbc37080af0157163c05541578c7218dc2c8813f934e3d9a055c6390c6e0f2c055413985ba3cfa05dc00d0b09027e8a28dca810f25441e04083850652b4057402187262e42003c0210106001c31c86370e661b2c72b4083800e027c722869b0d32021c0418ede810f008400386390742021a055c5971ecd027e0039085000e18dc04f84791edd027e00382850c6e0f4423c8f50810f001c142863708f23d341e98f6e810721242134021a10a001e0038011010e008404193452739001e003809f06a603cc77e409f800e027c31b82f71e7d027e31b835d0371001e34d869d0156001c02fc1671d45001e055813f000e38e40b88edb0272144a003c09f015618dc05d863900be2e3c0b881c1013e02ac31b82f702ae15d40f88c9f195a323c0038505167d07c631b8ba1175e2e4408f845113362f520abc6390d3a18dc6f38dc119925104a2887831a0e49f419281571c42141a02fc13f0c6e02ec17b81710c72029408681c100be24a431e8639167607c45cd405f8c720294494863d0aea0b8c85d8a3300be0c7c58942e38df62c420e0c9e926763bc472884cf02823ae205dc0bb02e104fe34d869d219a2fa205dc509077d02ae04f80bb025218dc0558a391c5e03c4a1f8e96815704a434d869902e205ac71780f1081e059c0228431015502ee05d817102521a6c34e86910d3204fc73d85b702820b8c73a413f827e050c25e8ee2817705c403381290c6e070405d84771de2050c74b41c18c6e0d2c6f540bb813e1a6c348812909fe0f7427d91fb0c7218dc34c81c126ae0efc01280131e5a0bdc2688293089602ec6f680ed03d2043451c84ca89a318e4309860f0c6e5192267c69b0d3a041c4ae43bf9dc61a6c34e86910d32390c26781430fde16da0dcc1dd10e1027e04f81b90c6e0d2e1a782f6837300347a4409f877e4cac1a9809e82733b6c34d869d0286140474081b902720d2a04fc3bf265605c428184f909a2027c284c1bf099d13461a7932a877f18dc28186390522036415b835306561344281869b0d2218dc1df91431ffe))))) (q (q (q (ReplayFast.packedGroup 6 0x2c6494b82b123562c8458d81551871020e02981bb1eb211ac5bb816280931b0c8148873094e13dc024808300162f2c09483350916049a041c013001601440cc814d2581014601191728093002c4fb8873094e1b0c8148bcb067a008c7ac882d0092049c4968050809321cc4168f7d067a3d64253800b0d8640a45e580230092163409380508093014c43984f708b61b0c814833d1eb212ac25386a300162f2c4fb80232846049c0248051833245ca024c05315ba002c5e58023252e000432486c303e614fc15886290a220ca41238d8915562a8c1b78aa880473df400586490cfe353c959821b0a6a0144043816506ba4074439400b8092008c0058f7d00a225440798083294503d60b5885c81e71b0c2c140518d8607cc0a6910e8093008c0248087001601440118f7d0a6a087402986490cfe132a04dc6c320520ea2043c8a307da0a12024c00b00a6192433f8043099608740a689868047002c2388987004500de18d8be8804711c4011910f0baa3aac19b800b08e2008c88785d5010d008e005867f00a619242658471050a1b0c01184f109da0a2c024834d06363e241f08037090e3672024c0230cfe002c36184f10516014c32484cb08e20a145bd809a8047002c33f86c30046129c18d828b17d1008e005867f08e20a14361802304e20a2c024826f04d2099425284e7149a031422f864908e20a14005867f07c205dc4ee835305ba0eec6ce4023801619fc0298649099611c4142802307c20a7401b4023801619fc0298649099611c4142802301370f8401bc3a100a20e9c25285c10859008e094800b08e20a1412583e10a6a14c4724902103ee20c42be8011148e075c7c9803720b50046324867f067a003a005c0530136004406280ed001612942e0893d06f9002e01184710136004407680f301e2031406080f5221e3aac72283c11dba107c01395070016129c452400b88e20a140298163049219b4005424980a6000415a886d064616047ec8ea905d103d60118471050a026c00880f301e203041f0925d18fe04ec19940238136004407680f3052221cc4fb86a3067209ea008c09b0522004494b82b68023026c00884e711a6528a008c0110196131c07a401188e20a1414882490022008c62683c104c60e8c1f04263884e0ada124c29101b20cb499540f59bb2528c07a80d911e2113207ad4a30d863b847ff409b80a6192433f86c3013609cc28480f506b21d8c7f994a31bb20a141d88449049213ec4a3832506260c2c7c48263033e0e8486d83e08763026c284827301ea35646b0844c86b3132426f430597522a345c38b9506b22cd207ac0f5158a030c266850681eb026c02983b707620edc23880c5013609cc029800101ea13b40ed83050e060efc21cd1c3225211fc8de43bf82520a14324867f0cda0b5c0b8816b077e07da07ac3b7013603d21dbc05308e24b0400b809b0026116c06186490cfe0cd421c40f98b8203e21d8cc5f128e207a174c9fd13f227c40aa89ee81370ba404d869f0d4609d425384a5067a0ec46ac84c729461b5c28143b181361a7c351827501860ce602986490cfe0cd412442e98136129c252869f09e20ba4238828502520ec432486c31baa0f840258f39074249747a780c10276057e336815f11d62172174c09b09ce3764324847109e2129c25283b10d3e1a8c13a80530cfe175420f83a104920ce417442b5a1860ad47c041859d820f8204dc50f158a19fc3618513076e170404d848d030a13ec28fc4c720f90ede562850f0a2611c4a1786c3091a146427d84c705d2012c1d0925d0b7e3d3c09d866d11d605c2174c28507c23b7419d828507c2443c33f8649077e147c174866d076d147e09485dd083e12c40b8816b1f5e420a28cc32b1f6d144e238942f0cfe1b0c05f80971a6a0e8423886490d863d1414285931baa0aba287cac51fe61324263850f018641f2287cc7b10e5141e2838f7c8a131a7c8ce4507825205c40b580648a071b4ca514125a0520492280c5bf0a1a161ca4389e11ed113e6000868105dd05ce72e8f55041a05ca268c63b175511ce0298000827319e409c4007800e11ca124c0070491133e003857a840f001c1034125800e049217dc00705f5132e0038e1c897b001c5f044a1800e308a101c007040501be003806e892b001c7ae4493800e2c32234c0072869119e00389928873001c3b641e1800e0782173c00705cd108e00384228863001c47c400f800e003a214c0071975109e003895885d7001c1754425800e388a207c007178d1036003871e85b7001c16d43bf800e27921dac007138d0eae00388d68723001c86e437d800e1cba1bcc007131d0b9600382e486e7001c6cb435d800e2652177c00705dd0646003819085e3001c1784353800e3bca1a5c00718dd0cc6003880e8653001c7034317800e486a17bc00724ad0616003818485c7001c92442a9800e3bda145c0071d6509660038efe8477001c1be422d800e1a92112c0070c5905de88e8535149102be2508000814f001c21181dd00f501b600384a703ba1b1c18b85c1015605dc17780a31fe23144696821d1add006688e8284800301b400080a7015e00fc18c86c50032186418f82f506520894116823b1b020cac5de8d0b1aed08ee11d8635000208b405794050aea16cc19585eb177908ee0368001014e02bc01f83190d8a) (ReplayFast.packedGroup 6 0x314c0d2804904d201440304049894e00841d686210b7e14fc01c8037076a4f3c363820b02f250bc18c81dd0c220d3c13a8327067e43ac0cd4037804200e42538175075a16fc02a80371f8a00d469e40378042129c1d681dd006e059c1348082804300840b38bd3105a3cba010c06d00920434010404983ba1b1c253831905f5008644c80ad098200040248055094e0774025832b00c2035c36391fb0aea0e2c255806d1c9e0b7c0b880171a2a03840108dcb1ae636a404f888e81c3063c04f93071e86203471487491bdd035e024889903ba01b42538319015a130422383ef0d9a0c7c6a98130815b07740258d6901374f3c373408380c2077462981a500a338cc039838b1131012e0e78049055a0aac25381dd06320b8c136819d009600040a4826b00aa01b4086801717422f547fe8b908097045c24788988093129c18c8c690092012c17a84a7063231a4024804b050a01b40ee86c705be069c14586cb0b2e04342aa8171002e2e445108f848097129c030861104da0b8a024c06d094e077418c8049252e31a414283a1000d01260368319094e077436382fb021a0e849e7819d121e2f4c63481710d96165c39b813b1fb1008e0e3811904a9005e6f38171199245640508dc0802319dc4b8400b8b821294171400787c2008c33686c3000e13ec252868d283a0044002800b079638947228129002e161c1e3846701ae42b430f911b146d005e1e58e25002d008e3618007283a012a008c6610cca427a005c3cb0d86001c27d84a50d3e5074002800b078a572ca4380110cda005e09490ad105628dc191828c80231b0c00384fb0d3e521c252941d000a04a415a882b146e21b419185810b924762005c3810706561a003c3cb0016001c1578ec12a0e0cca005c3cb26ae009c0c240078cda0f2c1f08ec12a0e08aa002c00508e20a14011804907c201240118011000a001c27684c7099211c40058ec91d823b7401480172a0e0864162817109623ebc29e4049800e131c264800508e231340248291117d01260028471285e002c028866d1dce012403a92c104a2030c00a824280930014028866d000a11c4a17800709da002c9609423215a004c024889280a30014238942f0046004400384ed098e0a140058053130e026c02892c12846004c00b8083080e065c0b6889310fe2a8a04dc00508e201a2028c05101360f348d3916d04a6415204dd1ad22ea094c8304051a0b246a4129916e8093020c0cb4023800a001c238801124ba4d5c87584ed258e0cca008c011018600142388eb70a3e001a008c00508e23adc00384e709da131c264805301b2004404c802300f61002011c09904ae347458040118022008c002866d0016086c09491690b9642b2011c0050252001c27384c708e20a14011804b20560122025c12901ea0ad2011c053258e4b045e0870e802316f40118011000a001c815812908e20a14209804981ea07da008c005000e04a427684710a560044291815e804716f4002800708e20a14005851b290e398c76483e0800f528c0028471050a002c36180510092394c011866d000e0f84a1794230e66261c9608be5002613eca0e808302da1a7c86f80e114fd001e3248023000a19b4024862908e2528c0288335050a19fc963800714420e841d382f103ee1294235804b070e48cc350819f01e9001e0028023258e0cac336800b009207fc27982df2946394c23880511bb219fc361852f0562026c094800721d5026e0b8828503ee0ccc07a8e1711362c4408f8b1a8047012419e8dd92946014c324867f1c9215441de80230fde026c29580ac81370124314833d000a11c432482f315c21fbc1d380ac8093001423886492946002c029867f0022012404d80eb258e06ba075c66d05ae089424a862524ba336c1d3409b8cfe1924002847129460124028828500a60f8404d80ad05ae0894960801308b502b60028471050a1924a51805107c250bc00586c3066a19fc72490ad1dce03ec05682511126074ca0e40ad84822fcc1b9409b800a11c414294a300a2159c1f040518c9219fc71295cb1c920b5c1544049850a541c1a595cb18fe20b41f040238ab2080a002c8051efa01241f3833d00464a5c00580530c9219fc16f833b05ae0cd411d80512946131c002858d056205c404d81c518f602b46c482471b420dca056cc4b197a014c000867b10162c5204dcd3b009e026a002c05129460cd440282dd06763df402482df00464a5c00586490d860cf415883e722e6461c0b884c70aea014c000867b0cfe46ac0a288b3099a0c7405684e918f60df482f8533197a0012056c1251a75014602886b90a05014635c800b252e01247be857500a6000433d86c30b1a47cc463890909ee129c0e28cbd060a202c22a80ac8093012440286c300a2129404384f505ae03aa028c0490d8601440f9814d221e021a028c80500a21714a51804905ae021c075c6490cfe0aa407940518092008c40292970016014c33f86c300a2129c0b882b1067a3fcc263808709fe489407981db002e541c16d8d59015213aa028ccbd00a102b65af80f510122d9c1698b5c80a301247be8575252e002c02980010cf6021c912833d00a2146405684f7002e03ca028c12901ea21fc58c87df16b901267be8023252e002c02980010d8601240d18be52556163426180eb066a0ac411080511b12)) (q (ReplayFast.packedGroup 6 0x10920dec4af03a64dcc3ce881300c60c7435841b787f24baca8e820282ff10941aa8ff081b312a405181eb02ba3fc41908c0f036e03641658144813705fc19a831f00c600e402d83150136172419a81748137035c2df809b07f218d433c90190ff649d43d4859d2422182411a82cf041a4ce4379419b862a49340e1934282ff0cd418f8eed062a1a0c0ae829d02fe2dec36482ad055e13bc0ce8097052d05fe14e815d062a051401d80010112189c1c285bf0c7e3b3460f853e828b057414e82e281d31034051831b095205740cf8ff109de00044fa8ed28137057c0e98273034d02560a482e2806b005c2d380350b6a06140a288330211005e07a86c7094e077427d811103ba0c6479786c7013603b41b282f5004204440ee84a70632066c3638f2f013603b41b2832b01d20c8c2118099012a03140de93cf063e0b8416b841d044a05fc176801682ff38142e1409b822207742538319033631cc797826d08f205c41958ff5004206f404d82af063e044c1748013015217b4006806301ae05fc08f813085d7110c17543239df21cc44908e311c6e166c031426d8632077479784a70d8e015463482f50c220d9411680ed04da1f9218ec5c902bd04f6879813d2275093e1fd830b049d0c4e2ba8721134d01ae1e5806a81770f2c05d4285879e0a12185c3d105090c161e6828485e70f4c14242f187660a12176c47d09b10bae23e840a85d311f49424001892e0002171c49900010b6e24d800085a7127400042cb8806000215ac40500010abe2608000855b131400042ab892200020aec15d00010aa622b8000853b128c000429b893e000214ac68100010a362c58556851716a4b2342078ca2081a13ac0d304e909fe35e82ec805719fc0154159862a056213ec5b1195109d6064843e84e718cc577425d84ba17cc2ff850a84e3057caf28062849f093c138903f049a4122138c35b0f2509be2c0828484d7331c073424fa2b640cc1279162834b17042144159859605620adc80b0349005e0ad8000801b003400b4081801a0202134c00d0c9d09960068614822700340894263801a157a12fc00d17a10956006843c84a7003457441c9801a07220fac00d03e909460069094849300341ea4247801a3f92122c00d1fed090e0068a38848300347e94115801a045211dc00d138108c6006964a845f0034ad3422b801a456210ec00d1341086600689de842f00346d4420b801a33e2101c00d1bc107fe0068cac83ef003466e41d7801a35020e9c00d1ae5073e0068c18835f003464741a7801a35f20d2c00d1a31068e0068d8c8333003454b418f801a2b620c2c00d155905e60068c7482ef00345e24175801a2f620b9c00d184905b60068c4682d700346024165801a31620b1c00d1a91057e0068d9e82ab0034688414d801a37ca0a2c00d17ed04c60068cf4824f00345644125801a2d5a08bc00d161d04360068b908213003461840f3801a2eba075c00d17d5039e0068b2681c3003455e40d7801a2d02056c00d16d9029e0068af2814b00345d0409f801a2b92041c00d1f2101ce36a87fb24ea1d440b9406f823e4e82036c00d0036572400b4063801a2f5202dc00d0bad014e2de8397125900ee6038000806b12941da402b8d0632da006c00d014a0f6c5eb85a915fd0036015800d29722e7a015d2c90fda18bc01582cd0e0100ae96487eb0cee00aca9988972ae100ae01a802b00724b243f5862f00a500ae01583570b6a00ec58e404980de2a02015c02b0f121fac317804900a712ec54a4049852a1e243f5862f09762e7a01ac7890fd601b431784bb179100ae3c487e924021fb403686550c5e020c015803509c6016c5c6836d0002014c024405b8636129c3c487e9240201b42e0837d00932f3431e9325179100d6036802b001a0cac5e694b9179100ae04187890fda18bc015832b00420f6c6dc402b8106129c015831b0b7e00e401a821700b60b0c17b804902ba174492684ef269a0672024c001005600e4166804880b700ac18d8083094e16fc1be8685007200d410687890fd61d1c3f6862f00c61b52015c02b0106027c60b803500b600d41068c170f121fac3a3827f014e014c0398c76814f1e243f5800d04bd016e04184a70f121fb431780a702ba016a053c315135e3a9a04fc0830f121fac3cb80a5013e3bb418a82c30906029ca7883991cca526c06b8d4f015a3d1a06bc5bd0a7e24b42888244815b0dfc1fa80010d064acc3128ea7043214b40a495e91eb6176c17082eb247a2e548aa8cd6814f00ac606409f8d0a18bc3c487ed0daa16d458a85e51651020e3c487eb0c5e12ec5e140738f121fa4900949f0f121fc436d800d1652039c5eb406f9eaa2a0a036c0a50f121fac1ed85fc80b74064000405180de0002025c62309790126052847d0461001e94b82850d421a7c34581dd014e23cc0034037871a0a1200ac0370d160c6400a827d02ce00dc3458319002a09d49a5824b068238cc3088d0900b60a0c1a88109260601cc21d822e802b1a2c01b834906321a0c0258d6f00920054a8f404b82ce073a024c68d0d161a0c6b78d2d033900de01b868d0d021a0c0b28167053500de308868d0d021a0c125835105360d3c16e82df021209947198ee900e64c0c2ec867f06821aa4219822e8043129c36381dd279e00842df83ad04160ed401b8179285e) (q (ReplayFast.packedGroup 6 0x20c35f867f05de032412480a1038a07741778b5f02e651fc3b087470192003400d820f1cba04c2064c5bd03223152041c32b021a03240708d1b010634fc10b4083829619f468d80830daa49d406b8e5d041a032406587b70f8a1dfc031830d07f20e241c98ec502da0032064c14b01ae0af4041867d0192090c94140c981c2052c041867d1a361ff43d8963b01060324070814b01ae0af433e8d1b0ff61d443db877f2506044406f81491bb9037e33e82e307ea49a40459053032d032e06b814b1a36020c07086a700c60434052867d0ff61d4436a87870f6e1dfc0658037134625848b2842f0fee106c92f93990352037c255812307ea0fdc25f844f0f460b4c37681490606023a070c0eb02ee018c070800d0856052c086847307f219f47e8834324fa171408a40e18d7e052c041867f017e03840d7816b2741038633f86bf017e11cc0a580630106038412f8d1b01ae14342df867d0f6e39ac3bf853f07120c32070c47307f2052c33e80830b8e3b143e288e10f6e03842fb820881d705340a5808301d605e408993a082f303ac0318dbb029503ae0bc814b01d619f468d9622829b05dc031814d00c6035c0a58237002e3e320a6c01708e6052c04180eb039e05347aa83f90e961d140d887c524fa06142ce8607090212ac44c419986320a74116414b866a049208ac6bf0ca21aec11d965a81b302bc21340bd818a030c05e831901b20eba04dcbab096a385204bd1c506163f3201ec175007a0034031822b04621724318824b05f2035c3fd87790daa0d0c1b892010ec249d499285ff0c8a0b3c5b0821d0d6225c41a381ef086e0a9c04d403d81ae025c0cc8063046202940c786350ef220343fd87a90daa49d43ed87c70242052c7ee89f321ae0afc30485ff041a00f41c493251f82512c0b1821904be04542ba8ec50a9e173c1b58078831f16a4031416da366097a0b5c1d30242063a0afc20f01ad05767c090c3061642da0add14f229611fc88f41598db22ce20a6c32b08e610442e2863505f2018c1fc85c704be509411082eb056209146619195046e05aa09ac127024204c2074c4a901060326052829d0cf603a468d87fb24fa032452f806281d312a408640c9894e0a7425480c9034612b40d340c98b660322065c0372ac1032668d84a7053a19ec34f80890d46032406584ad03ae2d3c1c78b3881970a7433d869f01121a8c0ff820b071e2d82064c67b0d0e1d3c3fd8751019212b40eb8485053e05b41269222819307fc5b08109018f0a944b84089863e022405286330cf60274b1180ac81531114067401b812e006c00640a38d26025c0364053a566014a04ec09701cd00462d98010811305740518683053a027404480bd018e03240658eed028a108c0f2409d812e0c5404e86270c52186c194409d803a0c5414e8097013a051416d862b24b2025c341842309c612ac02d86830846028c04b853b0aea091412a409d803a02743418423062a0a7411680a3012e03a400081c309de06744db8135249a066c16480c3056a02a209ac315213249c46ac40e9803a027414e8097062a18ac154924d24b2564c204823f20ee49c4635800d033a108429f409d8d06108c18a829d0146025c1578001028a189c31583f505961104222924d00c6016c92c9593213208d41d5819d04be045404e81c5256e14ec0b281630aea20a206cc1d503b1028e18a81e1003b007404bc335012d026e0d48134812f018c06b80e9012e05740a480d90042026c6a181628137025c0ae80e908aa052404d800d0c621664051809b001a16ac04b815d0cf63c42074c09b001a16ac04b815d0cf60364010814d16c241cc78881a68147069c0af831d189d025e04b80d9094e026c006831501d21704051819f03d24fac088838918fe0fd40ac823500c63d943e787871e1a0292074c0970cf60364010809b001a18c412880e9038a06d40ad880b16bd056e06c809b04a2025c33d8021001a18c41c9815a836b036401080e902e2071404d8251012e0034161830f046a018c28281b50f9e1f543e987870ed21e040db8f0d082a074a0dbc0d7023e0d1c5af40e981b2129c18a819d12960444074808b0136094404b800d05860c3c03182350a0a06d43e787d30f0e1e04786841903a506d62cf8205063903a606c84a71296044404b809b001a094c161830f00c608d44de80e90f9e19143c38841042d03a653e8252813b08ac031800d04be045422c82691d7e1ee4129832e812f0364253809b001a0c540748251012e067c04e8145007600041fa8c7f105a18ac18780632a5208d428280871eca11e43e783ef0f6615d42908253296205fe32280f2813b03640108eed062a129c04b819d03b605fa04bc0d9094e0084776809d036a0abc04b9070836b00ec00082a90c7d05fe157907081d303a406cc31502fe05740da85c1014610943648363073603620dac31f02fe0a7436482f7013600340fa817f053a05740ba83150d0606dc1338307033a06d40de81452872135a0dec06307ea4adc12f865308d250e420441b782ba3b920bfc1b7037a10940bf86c8837b05d40db809b001a018c2e481bd13b2068a0dec0630136003428286312bce069caf3867708aa1914138880d0f9a1bc415d8e1a836f05dc04d800d037a06dc0ba86770c6256820dbc1bd029205d40db8062837b05240ba81bd2c42) (ReplayFast.packedGroup 6 0x1b141b283ff05220acc885800b002a001c92e96450ba60c6418f940506560b0454894330846014484382e908710156005910b00160c64362836507fa020c00ac00b002a01c418c8055000e1b141b2829107fe0ff415980ed1286065c14e95071e02028a00ac00b280a163494b8661002a34dc03d8171013e06fc250407b8016501476381710016025494b40718016041c94b9405012a05c2003c00b0d8a0c641b28291095202b400380551a6e15b421293f100e206ec08383fd05660bec45f88cd097202f404c812f020201ec174825702e20aac42f80931b3a1cb4494407180160c643628365052202b48ea40078016001c3cc405180161b1402840178192002c0388081190201f400b8a0500aa2ce41958c9104b634dc04640958aea0fa405240818016020459f807d002e015459c832b15663664665408180162cfc03e801700aa2ce4040832b15663282040cb3f00fa0e4c22885ad1b8501f60058c9300e2320c00b807d07263664653407d8016005c94b940500c3002c1f18c2a802f002c17a800b00c204a494b8475002e01f485480711bb501f6005806102524a5c23a801700e20e848858b3d256a2cd417890aa80c3002c502929708ea01c4362831903ba129c63480c900c20204a82941d0386025400c90eb00f902562238ec11dba541c6f5407180164a5c038809508ea0bd4003c00b09520c640408007122502560058b3500e2281402a8b39015a2cfc04a8bdf015e2f9c2e3825b06562fb2057c51500150256005805516722cd4038856d197a2cfc05784bb101a579404a40af801601543628071084a2cfc39e80af0a2a3182057d17b0b92032a056c00b0d8a00541774071801602b40388d990016281402a8b39194e326455b8489012b0cac6654071801601c40568729167501c600580c7019e034c04a80710b1223fc59c80af01ae32bc26e8baa81af035c53c8cd0812b034c06380ad194e33146658d0b1672129404a40d7895a191c17894432489033e00580c7015a4a5c64c858908e9031e599800b252e033c06340d380164a5c067c00508e9031e3198b43167a2cd458885b50cee11443008a6b002e2ce2056c0ad018e2a0400580551672281459a848901970cac5a140c985ea002a063c00b015a2ad417a800b1926281402a8b391a6e326c1958a3b194102b613780ad03822cca04ac00b025223fc07c8094815b002c94b8475002e2cfc74e87c10f16119459940a7809e4042052c00b0ad2418c3368fed02824442051c0cf0871027e00592970d8a37ac07d88ae813b09bc59d409783e22cf2042c0851671025607a87e681170bcc1828fde8113477c1428fec81070f1c00c408198d2184203fc097237101f60d0807b057101ce2d3819880db2e6408f81391785018e08f839d0e0d016e1a58c7e807b2d7c0c38536806f05f40f140238bce200a00ec3c9010d006e10685a91c4d003606992988017035c00e801b001a04d4005802280370c7c00d401d801a063c12193a0801b18d400d801d0cfe020c36082ef00c609ac00e800d010500d601b925e803b006c01a801d0462005c0c780a5050e03ca01ac18f014a00d40924023848e063c132401b81ae002c052818f0036008c3198063097620340bf93248047018c33c811700fe1d3c011815520d2035a011c163007a059431996228037006c04181750046018a029c6770d0e202c3a7875b1265008e68d80230036063c08685c90cee03a47e892010ea21ea40298f75209e41cc35883f50bfe12ac04a82fe80a70274092403580de05c2011c0ad01ae063c33b80c68037346c006818f0046006c06b402380c6003401180ad02ea039c2e4825c801b003409240238016035a00dc67d00e5003605180888017006c0068023064a11cc005820b006a085a011c01b04860034239867b0d7e002c0b88083004602ac0538b61021208bc83d40238036090c0068473001605c4011820b08e600d616c80a6804704c45af8777013d006e006800b02e2085c04186bf0cfe0bbc0368022801b002c0b8800d00360074011c05b00de082a00dc171001a047c00d83250252078c13184772115006e005820b02e2003408f808314ae01bc11780d90101003610b800b82e218d4041800b001a006c5cc8023003a00e47da813102e62d7c33e85b5039a3002011c00b003611dc121812903920c0403e908a803705c408f813900c500360b8800d003616c4050401b801611dc2d8801b048604a40e493a1211604c419281e2803716c4041801d026219f49d08d1f0d6a0444106815f0ea214e40b9400b88e619ec04184a50d7e05c433f801b011613ec263800b05de01b40118e6500a60a62011c635001a092405086d502e6406c098400b8d7e020c252801b09f612ac239867b0cfe090c011800b006a0c9413240238252090c35f8083094a006c04584fb095611cc33d81710192032c04f8b5f02e6008c38c81808197020c239867b104e0fd47328249050d032635f8083094a13ec25584730476103c0d282410f5607dc0e390888117006c04186bf073d006e00d84790116020c2528ff28117022c0ee86bf010619fc1778479098e3adc65194a7048a468a045c479048604a485f401b838a05c400d824301925144a20878d0f0e1c6c0458335024d022e239867b010605ec04586b7115a0032064c473013e3e9c19a81308037)))) (q (q (ReplayFast.packedGroup 6 0x179c86240438016001c86180430c961434022804b0ad60a4c3ae8f8105e615bc85a406d800e1d7498e83328097001c02280430a1a212c158876f02ba3aac4504045800e002c021850d0c96430c00f8e95001e0ac43b785bf109a09d41ec931d05ce0cca021c00b000e010c025800f0ede359423881e7211205c416f8fae8087001c0258e9501e20ac43b780450b7e22842a086290c36010c19894d08097001c02580770b7e0ac2025c00721863e040ae82f3216a1dbc741401b809601b400d85a915c501b602585b10b5216d458d8dbf00722042025c007001601b40258b99001e015c5cd81b900b20ac44df806f0cda46b40f88b9d0a1a02c47e3830b05e646a48d383772b9634848d7406f800e002c036804b1732015c5cd800f0aca129c36181f30cde13d45ce85751ad5016600586c300b202fa036c00b00962e6400b864d00c3002c13c86350cee4e6c1458b9e80b304cc0a7405780362a2a025c171000e005c5af803d8c6a073401e9518802f005c018c37b000e281436c8b6080032814003801709b60dec09481110d4e2d84649926f1ada1eb414e80310f0a54d4000403f800e2d82018c00702520a7414a801709b6060c018803f0096453201fc00b001e19ac11685a7007e001c025c1cd1659010629a84932442086a01bc70d09c900c60038036802f2ce400b8b330062027459d81c105022cfa018c00b000e2ccc00b8025140a193436186a70cee00c42ba866f008204a4540804b01ea071c03382f302ba42d48448f891e790106005800716662cd422880970a1a02c40a781d105622c4415285b51f8e0bcc9cc4031800e002c5028b33001e00c45408041029e07441588b11054a46ac33691ac802f002c23886c30986193411e8313197a2cec00b8b3c809728140948a810236071c7c08be52111010600384a718d201d418a8cb68063002c0b4811b0252009e03290c2804b001c596401984de07048618a2123ad004e326800a800300046e282da801f05c47a08013001e009c49391c1004a391400c8c7f144201fc00586610a560d2a012c0252276009c00989272382063401884ed0a9210e41714031801e11d48e04027804a44ec0d981070276042c8e0800b0c9a3d041638225004a44ec007801308ea33ac27684f1000210e472280190a560e9a012c00f00263f340a19063215a1aac00c87ef01aa541c1e0400f80263f34007913b0286418c76390ac801f002c003804b036619347a0810726a604ec0078027238211c40f194391bf2079c8d0802523720f741e4855d05fa4712012c00b000e004c7e690ad238211c40188027004a18340208ac2804b002c07b802500263f3402b858b0b1a01841198e8d06d245fc8b4828303da01e2025c0070016004c7e6864d00ae3d048798927238211c40f18df903ce32742a48189234244a482880fd005e01648dc806d0b161634030823306d245fc025828300f20de40f6916880db002c00380590026249c8e0847103c650e472483ef0dfa31fc8e1806300763294257806c80b3002c00380131f9a249c87991c108e2078c0c49051005e079c1dc8549225246840b483dd1c92471437f91c300c601642f38b611f0e2d92020c00b238a392434a829d095219c4800864b238610e404d80a90a8a471a009d1c10016004c037816700e24b1c1f48e4900e604f48568041105a541c094922d0202401406292a5210e028c01d4073800e01bc0b3807122761fe408390ad032e05bc04281cd1349004e038801280df002c038806f08e2004ea1192c100ea42b400980c1027604f2038c00b17ca02d4003881880b3016415182a5011e1bac37b81ad096e054a037c673001501465a1806f02420142037cbb1168601c45e685b100dd01c654c8b4300e22e4c01c8b290b6a01ba038cb430b6601be050817080c72d0c0b88ba3023e014609c8bd6807f3baca8c403d8b522e7a00dc00700162ccc31a8b5f025201445cc81e3007a05c408c803f1cfa420484589cd0cda11d45cd8b8513ae006c5cf405182e2001c005800502522ccc31a8b5f1746014433b85b3027d01460288b8480ab001c5af926f17310146003800b02322d7c3618f9b169202ac15889bf214900fe00385b116be072c3188e7d027e05c2003c00b05ea001a00bc5b10bd5001e00380f5000e005a010c5b5021d005e09490ac802b08e45cc400786560c7c00381c5002e18d400a803f0cee05c403880211346338c05680d11b6e33b2010c007038a077401f801502e201c433b80170c6a268c5c280ad1ace008201fc171002e00fc67b811f0272343a01fc00b002a001c0e28319002e18d4362867d00a201546cc803f0c32268c5c94051801619f4a028575002e18d4028800b002e0af433e86350d8a047c03193cd1eaa00240cc9275220101560058017057a1b145cd806f00c64f3402a4015800e077400b8b99169e0af400a8a77188a378a00ac00703ba07140b8800b002e2e6431a86c5023e018c00a8f550012066493a85a70e0101c60058677002e1b1408f806309c2043c02ac00900e5014610a89a3184e02b46ba4021802e18d403795191731005600b808514ae2e62003c00b002a4a5c003802108e9001e00586c506320d9414892ad00160054003805107420c64362836507fa4b3494b801908ea0f04a838f2480a3002c362831906ca4b3402a800b0632) (ReplayFast.packedGroup 6 0x2ce42d98eca8013001400482bd1eaa1d3438587b1028e00ac6228054801300145a480091f162d3a005c67d0c0a2d2c5a48c451655001e007800d00f220b404a801d066a001492a8167020a200400380c302e2019c03f804b07d60b942ba800b0cfa18140048b4f197e2caa005cf9d2356417c0058dcf230d0076007800d1002541c04a81292556059c4168101200a01e4003834b193a05c40318001003600740318677009a0f9484392a5007635b45d38c571715007603f804b003a145a04ac6950d2e15fa015cba7039a00fa005c00f22ea005c8b94007800e00aa002c0050015024e280800a811f087c005408d800e26fa041c28d001502060f9800a80ff130c005407d858a002a03dc0071b4901e6003856480ef001c5904075800e0982039c0071f0501c6003880880df001c411406d90a6002a035c461001501a60038d8a80cf321c0054065aa0a002a026c4710015012e337800a808f19a400540458d86002a021c00716bd01060038b5c8067001c542402f800e078a016c00716d500a62c3800a804f162c0054023800e0ac200fc00716c900762c6800a802f19b400540158cd6002a004c0071689000e00580070006007c00a800900ce0034007864d02e2005c33595070252008c1f78c7f0d560d2c1488ee10562001c03383ef02d2002412582ef2862511c298876f056e1b4400e88cd01b600cc16a80268047002c003800d002a007c001801707ae04a40b4950702e21934230800900ce4cac3b782b103ce1fbc1e4824b1da6150c011802d009a011c00e802701c60372013cfbb0dc21b8c97786ed044e023c81d4023800e003409482b10636541c3b783c903ce4ec4624812b02020414148935b0da20fac727819d200a09ec14e82070cf6018c0348000802f002c003864d08c2019c1f983f11efa19bc027837727624cac3b782b103ce1a5434b80171892424c080819d06be4cf2001c00b0006007c8be8015001a003c326846102e2009c0b482df21da050489c8e0d02fa008c89386e1035603f498086f725de04dc0a88b0900523e340ac4029800e0a245964027800e05c40f188232271008e1dc904b005e3eea00ed0e5028244ca00ac00b00060034007866d0b16005401191ab000e0024033876f051e0e4411989f500520072011c00b001e19b48c34015800e002c2c5858d0aea000c00a80230ae21d843ed85f10b620d145b34023967a2cec2d88dad1d85005601981ed002a1c8c39292ef0dc63eec0598222802b001c0f680330aea000c00a821304960ac40b0401583da16c40198575000600542d885f10fb61d1c3189599261d0056003821104960ac46104003802a008c00580150506019c006800f2a0e04a4013866d00060fac8ba804122da0fbc79586e125de08a42a1854710b245da020c00705420e24a18846f164226fc625845c8007002c013800f0cda541c0b8864d05420024033804122ea46444eb85e722ee010c02789f507ae3124112916f2856000c21a91708087002c1f782c510b10106005800f0cda19ac64e81292a0e1934150800900ce4c543e580ff020a040c1a5847b26b614c40c683ef014a21642f38fad0282444a013c00b0c9a0024033917307d64c542c683670695008e0728033061222ca00bc00709aa078c8a64015801a005c00a80e5003e455c0198fbb0dc61bb40b8812918fe05a407f86f521ce40ec0a08189226d007e16e800e802f0054006800f002e541c16e806707de460c8ab91891e56147437487c90176150c2f388592315005e0058027001e19b42c58d17230d0056150800d002a0fac005804d001e0024033858d07e60fbc332866b02e2541c0948c9d0256133c3e580ff06960404a94847b0a1a06340ca829d1daa056c66681412726439a00ac00b001a003c150800900ce005400b9189003e0d8401185310bce462c0138d630696096433283f0804f32740064023809a1dcc10d8e8d075207eca07812c802f002c3318669291216341bc81fd00821be200ac00b03f2400c05b85bf0a620e5400a864b074a0d2c18d8a5b1ac5005600581f9009a13f4326834a801b002c0328007001a012c8618e93056242942f48287137d0036005804b2186009c7478e93004618ec00b90a50bd200340e2828700290036005800f004e003400b90a502e23df4011863b0096011425582df04020f7c3334017800e002c013800d00460cec31d80170496430c00f8ca30eba1b4415b90891f02401c06d89b9008605a418d8335011e02e437786670dca01aa021c00709a90036006806280470034031800b0086008c2558005008a4294148806c808b012c8618e8f1d2617a414387ff1731010e16f800e80470034031800b0096003c16f82d704fe080200bc0070096430c007876f214a0114225844905be0802006c00b004e1c8400d801700963a4c00690c1096601bc8528043177e16c4011406f8096006c00b90c31d2617a4011d54302e1003600386a7009619148618e8f0956003484382b7214a17a4011404b8096430c7498b951752010c85285e9166a29740b8404b800e430c0138e930aee16c40258b61174e2cd40ef817080d3043c00d404b89a2002a013c00b004e01a402590a500de42d417987331f0101be034804b214a001c3b78eaa80d315d485b815d060a42fc96390b48097012c85a82f300d23e02025d06d008b)) (q (ReplayFast.packedGroup 5 0x17c007402f805e00dc58d8b491f7a57c201bc02b173200640098037005e00ac5cc8019002601ac02b8b951692129c099831b0c8a3d54032805f0e7500be0158b990032004c0178037011e015a01bc5a70b7e00ce0308b9a802300445c2402f811a0d143b0875f0e8e480416885ff264a2e7a016c08d173615341378074805700647c5803c8047426c0874017a3d6005c8ee400f823a003a010c5a91c1d007e0e0827c803b010c046827680330014031401786163faa006cba3000b001400b8bc30b52003200bc0190b522e7c00b8b3e80333e740b88019002e010c5cf86791d9500667ce8171185a3b2c012401782e20e7408f8fc3002b04e4016400d82e22ce45d380a11731002e09480f5001605c41258023054a3a1c02b800d00422a02006c5b5038e55c4516400b82e2003c005802f025203d40218025049601bc019908b002e003401f944101221e3410680710e36275c1888040801b11d4845400b80860094002803300a219dc2da8fb28013211c10d4007838216c47b640038b9a134a000c003000211d40048001000e003c0018079001a508c02580811442021ca8380830016018a004c003001a006400a94230012021a00ac00d001e000c03c8001000e00640259423029e005200cc001000611d2000c00f000601e40069423029e011400e80170252541c00083c5003e006487586ab144227d470184cf007257240c58193004610c401580a500f646b2015c02303e2093c591401f8116022200ccfd723ae0c2c8e84001801e000c00e8017001a0114000950721d6133c0534001801a000c64e8129000201f402c87ca8003003c001801d002e003409480052846018c00d8019000212c4769802300ee3f1c17991ac80030074002806300362ea4228800d0002003c00180172a0e04a4a118fd723ae118c18587830f1a47443c7874f1d8239142368f55028a2d4200ec005008a000c006801d0102018c510800b8016474a00ec00f2846053c03c9423003a021c02281292a0e129c1e184f4803b01140258015944214ac02d400b8252006c25881c11da6008c03b91aa8013541c1e24007801e011c00a86970d2a1a4c00680032846053c094950700d23fa48f3830b05e6476c8e9804f13ea27ec8268c4926b62212001c00f0006001c00480151fd100260038003001201347f44009801a002403180010006001c726801b003a002c5d381710252550ca2885a7169e0c5c2d98b8a8017000c0058170803b007c996803e801305c419a8005000600240128b390017073401b40079f3a000c00692ab1002059c0b88129105a0404802801d000a0cd400383e5254a002c0048b31004a) (q (ReplayFast.packedGroup 4 0x47c08880070012015a003c01300d6010c31a80f5172a2e14253831b026616cc0198053000e2d22004c039001201ca007c003000a047c0218085039a003431a800f0cee010c0778b9a801f003c0018005023e010c04281cd001a19dc31a80f50072268c5c2400f8006001408f8043010a073400686770c6a359c00e400d800a000c08f800c800b0014031800f00622ce2007c00f000a0054031400b8016224a00ac6771f3a229c012400f80322cd45998b3f0c8a4c94001880d0f0a003c009806b006a2cc2007c80d008a03d43cb878508a613e2001c00316660014031867700062cd4228889714d5001e2df80450026012c035868301560b0c17b809309ce0a6c23384b5002d000e00180150085000e003802f0056003c003802f0056006400280030b52377a001c5a70c8a01741ce820d101a000c03680208007000c356400f81422e9a003c00f000e00bc00c867700162c7453f8b250ac1003e003802f004604e42d385b5185e023ca2880d0800f0114017800f094e0c6c01b85c1081a033401c899d00d6001c09c8d04806f003c017803728a202848f885a7011d00de0178ad30045003e017800f02722eb2007c045005e006433b8645002601ac01b84a5081e003c7d98f9b0b522d5201bc2cd0045003e094840f01f201245418375038a) (ReplayFast.packedGroup 2 0xc800300022ccc2ba80051676001c013801e800f055c59e40058d4e19dc00080631f3a000c0148b3d0b9a225c2ba93ba8003006400d84170001000e0b88003000a047c009800d001e01ac003800b011a00b4022804316360024ae48010801318d45a482bd0a162e7a003c013001e01ac0068003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32129 : (runProg 6 (evenMask 217) (s32129,get4 s32129 0) p32129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h44 h46 h56 h64 h76 h84 h90 h91 h95 h104 h106 h107 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s32129 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R Z6891 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z4750 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1898,Z5239,Z1898,Z1898⟩,⟨(R u57 Z2942 57),Z5826,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4119,(R Z7072 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2316 u46 46),(R (R Z5363 u90 90) u106 106),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6114,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4279 u90 90) u107 107),(R (R Z7273 u40 40) u104 104),(R u65 Z418 65)⟩,⟨(R (R Z1471 u30 30) u31 31),Z5041,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2507,Z5564,Z2507,Z2507⟩,⟨Z3427,Z6380,Z3427,Z3427⟩⟩,⟨⟨Z681,(R Z4567 u106 106),(R (R Z7593 u28 28) u44 44),Z681⟩,⟨(R u65 Z1700 65),(R (R Z5136 u20 20) u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2678 56),Z5725,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3677,(R (R Z6743 u40 40) u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z3979 u20 20) u76 76) u84 84),(R (R Z6927 u40 40) u104 104),(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4768 u76 76) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1957,(R Z5271 u106 106),Z1957,Z1957⟩,⟨(R u121 Z2958 121),Z5862,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z292,(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7118 u28 28),Z292⟩,⟨Z1182,Z4925,Z1182,Z1182⟩,⟨(R u126 Z2382 126),(R (R Z5381 u90 90) u106 106),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u126 Z3208 126),Z6175,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z459,Z4372,(R Z7303 u44 44),Z459⟩,⟨(R u95 Z1581 95),(R (R Z5067 u20 20) u84 84),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨Z2581,(R (R Z5613 u106 106) u117 117),Z2581,Z2581⟩,⟨Z3472,(R (R Z6476 u40 40) u104 104),Z3472,Z3472⟩⟩,⟨⟨Z704,(R Z4613 u107 107),(R (R (R Z7692 u28 28) u40 40) u104 104),Z704⟩,⟨(R Z1759 u106 106),(R (R (R Z5155 u20 20) u84 84) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2743,(R (R Z5754 u106 106) u107 107),Z2743,Z2743⟩,⟨Z3750,Z6785,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4012 u76 76) u106 106),Z6976,(R u65 Z63 65)⟩,⟨Z1070,(R Z4830 u76 76),Z1070,Z1070⟩,⟨(R u71 Z2016 71),Z5292,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3021 57),Z5988,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4182 u20 20) u84 84),(R (R Z7164 u40 40) u104 104),(R u71 Z320 71)⟩,⟨(R u57 Z1245 57),Z4968,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2429,(R Z5401 u90 90),Z2429,Z2429⟩,⟨(R u126 Z3294 126),Z6236,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z551,Z4427,(R Z7452 u28 28),Z551⟩,⟨Z1606,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1606,Z1606⟩,⟨Z2612,Z5636,Z2612,Z2612⟩,⟨Z3546,(R (R (R Z6552 u28 28) u40 40) u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z749 71),(R Z4658 u117 117),(R (R (R (R Z7759 u28 28) u40 40) u44 44) u104 104),(R u71 Z749 71)⟩,⟨(R Z1813 u107 107),(R (R Z5173 u20 20) u84 84),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 Z2818 126),(R Z5777 u106 106),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3782,(R Z6819 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4059 u90 90),(R (R Z7029 u40 40) u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,(R (R (R Z4864 u76 76) u106 106) u117 117),Z1103,Z1103⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5335 u90 90),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3105,Z6044,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z337 7),Z4231,Z7204,(R u7 Z337 7)⟩,⟨(R u95 (R u91 Z1374 91) 95),(R Z5016 u106 106),(R u95 (R u91 Z1374 91) 95),(R u95 (R u91 Z1374 91) 95)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z5524,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3351,Z6308,Z3351,Z3351⟩⟩,⟨⟨Z646,Z4506,(R Z7512 u28 28),Z646⟩,⟨Z1651,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1651,Z1651⟩,⟨Z2655,(R Z5694 u117 117),Z2655,Z2655⟩,⟨Z3615,(R (R (R Z6674 u40 40) u44 44) u104 104),Z3615,Z3615⟩⟩,⟨⟨(R Z806 u76 76),Z4730,(R (R Z7826 u40 40) u104 104),(R Z806 u76 76)⟩,⟨Z1854,(R (R Z5199 u90 90) u107 107),Z1854,Z1854⟩,⟨(R Z2877 u117 117),(R Z5800 u107 107),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3830,Z6866,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R Z6897 u44 44),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1920 u117 117),Z5247,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2946 57),(R Z5833 u117 117),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R Z7077 u40 40) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z4910 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2321,(R Z5367 u90 90),Z2321,Z2321⟩,⟨(R u126 Z3195 126),(R Z6130 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4286 u90 90),(R Z7279 u44 44),(R u65 Z427 65)⟩,⟨(R u95 Z1485 95),Z5050,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u57 Z2518 57),(R Z5577 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3434,Z6406,Z3434,Z3434⟩⟩,⟨⟨Z689,(R Z4582 u106 106),(R (R Z7625 u40 40) u104 104),Z689⟩,⟨Z1712,(R (R Z5140 u20 20) u84 84),Z1712,Z1712⟩,⟨Z2695,Z5730,Z2695,Z2695⟩,⟨Z3712,Z6751,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3986 u76 76) u90 90),Z6938,(R u65 Z33 65)⟩,⟨(R (R Z942 u20 20) u27 27),(R (R Z4780 u76 76) u117 117),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R Z1972 u104 104),(R Z5277 u107 107),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2962 121),(R Z5871 u117 117),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z296,(R (R Z4163 u20 20) u84 84),(R Z7129 u28 28),Z296⟩,⟨(R Z1203 u20 20),Z4932,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u126 Z2394 126),(R (R Z5385 u90 90) u107 107),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3228,Z6188,Z3228,Z3228⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4386 u107 107),(R (R (R Z7357 u28 28) u40 40) u104 104),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u95 (R u91 Z1585 91) 95),(R (R Z5072 u20 20) u84 84),(R u95 (R u91 Z1585 91) 95),(R u95 (R u91 Z1585 91) 95)⟩,⟨Z2586,(R Z5618 u107 107),Z2586,Z2586⟩,⟨Z3500,(R Z6495 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z714 7),(R Z4619 u107 107),(R (R Z7713 u40 40) u104 104),(R u7 Z714 7)⟩,⟨(R Z1763 u106 106),(R (R (R Z5159 u20 20) u84 84) u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R (R Z5759 u106 106) u107 107),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3757,Z6791,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4024 u76 76),Z6985,(R u65 Z67 65)⟩,⟨(R Z1075 u117 117),(R (R Z4840 u76 76) u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2022 71),Z5297,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3045 121),Z6008,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4188 u20 20) u84 84),Z7170,(R u71 Z325 71)⟩,⟨(R u121 Z1279 121),Z4977,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2437,(R Z5406 u90 90),Z2437,Z2437⟩,⟨(R Z3315 u120 120),(R Z6256 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z599,(R Z4435 u107 107),(R (R Z7469 u40 40) u104 104),Z599⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z5105 u20 20) u84 84) u106 106),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨Z2623,Z5652,Z2623,Z2623⟩,⟨Z3566,(R Z6562 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z771,Z4670,(R (R Z7763 u28 28) u44 44),Z771⟩,⟨(R Z1817 u107 107),(R (R (R Z5179 u20 20) u84 84) u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2827 56),(R Z5782 u106 106),(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3799,(R Z6841 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4071,(R Z7049 u44 44),(R Z162 u20 20)⟩,⟨Z1114,(R (R Z4869 u76 76) u107 107),Z1114,Z1114⟩,⟨Z2206,(R (R Z5342 u90 90) u106 106),Z2206,Z2206⟩,⟨Z3115,Z6060,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z361 71),(R Z4259 u90 90),Z7227,(R u71 Z361 71)⟩,⟨(R u95 (R u91 Z1378 91) 95),(R Z5021 u107 107),(R u95 (R u91 Z1378 91) 95),(R u95 (R u91 Z1378 91) 95)⟩,⟨Z2484,(R Z5538 u117 117),Z2484,Z2484⟩,⟨Z3357,Z6328,Z3357,Z3357⟩⟩,⟨⟨Z652,Z4523,(R (R (R Z7526 u28 28) u40 40) u104 104),Z652⟩,⟨(R u1 Z1663 1),(R (R Z5122 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,(R Z5704 u117 117),Z2660,Z2660⟩,⟨Z3619,(R (R Z6683 u40 40) u104 104),Z3619,Z3619⟩⟩,⟨⟨(R Z810 u76 76),(R Z4734 u76 76),(R (R (R Z7845 u40 40) u44 44) u104 104),(R Z810 u76 76)⟩,⟨Z1864,(R (R Z5204 u90 90) u117 117),Z1864,Z1864⟩,⟨(R u56 Z2891 56),(R Z5806 u107 107),(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨Z3858,(R (R (R Z6874 u40 40) u44 44) u104 104),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,Z6905,(R u65 Z20 65)⟩,⟨(R Z885 u20 20),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1924,(R Z5258 u106 106),Z1924,Z1924⟩,⟨(R u121 Z2950 121),Z5841,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z269,(R (R Z4138 u20 20) u84 84),Z7083,Z269⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R Z4914 u20 20) u84 84),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2336,(R Z5372 u90 90),Z2336,Z2336⟩,⟨(R u126 Z3200 126),(R (R Z6150 u40 40) u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z440,(R (R Z4300 u90 90) u117 117),(R (R Z7285 u40 40) u104 104),Z440⟩,⟨(R u126 Z1530 126),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2542 121),Z5586,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3443,Z6428,Z3443,Z3443⟩⟩,⟨⟨Z693,(R Z4587 u106 106),(R Z7633 u28 28),Z693⟩,⟨Z1726,(R (R Z5146 u20 20) u84 84),Z1726,Z1726⟩,⟨(R (R Z2714 u84 84) u120 120),Z5738,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3719,(R Z6760 u44 44),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3996 u76 76),(R Z6949 u28 28),(R u1 Z37 1)⟩,⟨(R u91 Z961 91),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1976 u104 104),(R Z5283 u107 107),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z5960,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4167 u20 20) u84 84),(R Z7134 u28 28),(R u7 Z304 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4939 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2406,(R Z5390 u90 90),Z2406,Z2406⟩,⟨(R (R Z3235 u31 31) u64 64),Z6204,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z493,Z4392,(R Z7401 u28 28),Z493⟩,⟨(R u95 (R u91 Z1590 91) 95),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u95 (R u91 Z1590 91) 95),(R u95 (R u91 Z1590 91) 95)⟩,⟨Z2596,Z5625,Z2596,Z2596⟩,⟨Z3519,(R (R Z6514 u40 40) u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z733 71),Z4627,(R Z7729 u44 44),(R u71 Z733 71)⟩,⟨Z1770,(R (R (R Z5164 u20 20) u84 84) u107 107),Z1770,Z1770⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z5763 u106 106),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3762,(R Z6796 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4043 u76 76),(R (R (R Z6996 u28 28) u40 40) u104 104),(R u65 Z71 65)⟩,⟨Z1082,(R Z4848 u76 76),Z1082,Z1082⟩,⟨(R u57 Z2086 57),(R Z5303 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z6014 u44 44),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4203,Z7191,(R u71 Z329 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5002 u106 106),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2449 u107 107),(R Z5411 u90 90),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3320,Z6271,Z3320,Z3320⟩⟩,⟨⟨Z620,Z4447,(R (R Z7481 u40 40) u104 104),Z620⟩,⟨(R u95 Z1638 95),(R (R Z5109 u20 20) u84 84),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨Z2640,Z5662,Z2640,Z2640⟩,⟨Z3589,(R Z6638 u44 44),Z3589,Z3589⟩⟩,⟨⟨Z780,Z4688,(R (R Z7798 u40 40) u104 104),Z780⟩,⟨Z1828,(R (R Z5185 u20 20) u84 84),Z1828,Z1828⟩,⟨Z2836,(R Z5789 u107 107),Z2836,Z2836⟩,⟨Z3806,(R Z6845 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4084 u106 106),(R Z7058 u28 28),(R Z190 u84 84)⟩,⟨Z1121,(R (R Z4879 u76 76) u117 117),Z1121,Z1121⟩,⟨Z2285,(R Z5346 u90 90),Z2285,Z2285⟩,⟨Z3119,(R (R Z6084 u40 40) u104 104),Z3119,Z3119⟩⟩,⟨⟨(R u71 Z366 71),(R Z4264 u90 90),(R Z7251 u28 28),(R u71 Z366 71)⟩,⟨(R u95 (R u91 Z1386 91) 95),(R (R Z5025 u107 107) u117 117),(R u95 (R u91 Z1386 91) 95),(R u95 (R u91 Z1386 91) 95)⟩,⟨Z2493,(R Z5545 u106 106),Z2493,Z2493⟩,⟨Z3378,(R Z6334 u44 44),Z3378,Z3378⟩⟩,⟨⟨Z663,(R Z4540 u117 117),(R (R Z7552 u40 40) u104 104),Z663⟩,⟨(R u1 Z1675 1),(R (R Z5127 u20 20) u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2664,(R (R Z5713 u106 106) u117 117),Z2664,Z2664⟩,⟨Z3645,Z6708,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4741 u76 76) u106 106),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1869 u104 104),(R Z5226 u107 107),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R Z5813 u107 107) u117 117),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,⟨Z3862,(R Z6879 u44 44),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3974 u76 76),(R Z6922 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4763 u20 20) u76 76) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1949 u46 46),Z5266,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2954 121),(R Z5849 u117 117),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z288,(R (R Z4147 u20 20) u84 84),(R (R Z7102 u40 40) u104 104),Z288⟩,⟨(R u71 Z1171 71),(R (R Z4920 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2345,(R (R Z5376 u90 90) u106 106),Z2345,Z2345⟩,⟨(R u126 Z3204 126),Z6162,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z452,(R Z4310 u90 90),(R Z7297 u28 28),Z452⟩,⟨(R u126 Z1542 126),(R (R Z5062 u20 20) u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2560,Z5606,Z2560,Z2560⟩,⟨Z3456,Z6450,Z3456,Z3456⟩⟩,⟨⟨Z700,(R Z4595 u107 107),Z7640,Z700⟩,⟨Z1750,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1750,Z1750⟩,⟨Z2729,Z5745,Z2729,Z2729⟩,⟨Z3737,(R Z6769 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4002 u76 76),Z6965,(R u1 Z41 1)⟩,⟨Z1044,(R (R Z4797 u76 76) u90 90),Z1044,Z1044⟩,⟨(R u7 Z1993 7),Z5287,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z5974,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4172 u20 20) u84 84),(R Z7154 u44 44),(R u7 Z314 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4947 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2417,(R Z5395 u90 90),Z2417,Z2417⟩,⟨(R u95 Z3257 95),(R Z6218 u44 44),(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4408 u117 117),(R (R Z7439 u40 40) u104 104),(R u91 Z531 91)⟩,⟨(R u95 Z1595 95),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨Z2607,Z5630,Z2607,Z2607⟩,⟨Z3530,Z6524,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z742 71),Z4646,(R (R (R Z7749 u28 28) u40 40) u104 104),(R u71 Z742 71)⟩,⟨Z1788,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1788,Z1788⟩,⟨(R u62 Z2790 62),(R (R Z5770 u106 106) u117 117),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3775,(R (R Z6813 u40 40) u104 104),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4052 u20 20) u84 84),(R (R Z7017 u40 40) u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1098 u30 30),(R (R Z4860 u76 76) u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2128 121),Z5312,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6024,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4219 u107 107),(R (R Z7197 u40 40) u104 104),(R u71 Z333 71)⟩,⟨(R u91 Z1369 91),Z5010,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2453 u107 107),Z5513,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3333,Z6292,Z3333,Z3333⟩⟩,⟨⟨Z631,(R Z4474 u106 106),(R Z7502 u28 28),Z631⟩,⟨Z1644,(R (R Z5114 u20 20) u84 84),Z1644,Z1644⟩,⟨Z2646,(R Z5670 u106 106),Z2646,Z2646⟩,⟨Z3595,(R (R Z6653 u40 40) u104 104),Z3595,Z3595⟩⟩,⟨⟨Z798,(R Z4718 u117 117),Z7817,Z798⟩,⟨Z1847,(R (R Z5192 u20 20) u84 84),Z1847,Z1847⟩,⟨(R (R Z2872 u117 117) u120 120),(R Z5794 u107 107),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,⟨Z3826,Z6861,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z194,Z4091,(R Z7064 u44 44),Z194⟩,⟨Z1126,(R (R Z4890 u76 76) u117 117),Z1126,Z1126⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z5355 u90 90),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6107,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4274 u90 90) u106 106),(R Z7256 u28 28),(R u1 Z389 1)⟩,⟨Z1447,Z5030,Z1447,Z1447⟩,⟨Z2503,(R Z5557 u107 107),Z2503,Z2503⟩,⟨Z3386,Z6356,Z3386,Z3386⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4555 u106 106) u107 107),Z7571,(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R (R Z5131 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2668,(R Z5718 u107 107),Z2668,Z2668⟩,⟨Z3661,Z6720,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z840 65),(R Z4745 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,Z5235,Z1879,Z1879⟩,⟨(R u57 Z2938 57),(R Z5819 u117 117),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3868,Z6887,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3877,Z6894,(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1899,(R Z5243 u117 117),Z1899,Z1899⟩,⟨(R u57 Z2943 57),Z5827,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4123 u20 20) u84 84),Z7074,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z4907 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2318 u46 46),(R (R Z5364 u90 90) u107 107),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6124,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4280 u90 90) u107 107),(R Z7274 u44 44),(R u65 Z421 65)⟩,⟨(R Z1472 u30 30),(R Z5043 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2509 57),Z5565,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3428,(R (R Z6382 u40 40) u104 104),Z3428,Z3428⟩⟩,⟨⟨Z684,(R Z4570 u106 106),(R (R Z7607 u40 40) u104 104),Z684⟩,⟨(R u65 Z1701 65),(R (R Z5137 u20 20) u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 Z2683 56),Z5726,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3707,(R Z6744 u44 44),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z3980 u20 20) u76 76) u84 84),(R Z6928 u44 44),(R u65 Z30 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z4772 u76 76),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1968,(R (R Z5273 u106 106) u117 117),Z1968,Z1968⟩,⟨(R u121 Z2959 121),(R Z5864 u117 117),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z293,(R (R (R Z4156 u20 20) u84 84) u107 107),Z7121,Z293⟩,⟨(R u56 Z1191 56),Z4926,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u126 Z2384 126),(R (R Z5382 u90 90) u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3209 126),Z6176,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z460,Z4379,Z7337,Z460⟩,⟨(R u95 Z1582 95),(R (R Z5068 u20 20) u84 84),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2582,(R Z5615 u106 106),Z2582,Z2582⟩,⟨Z3488,Z6484,Z3488,Z3488⟩⟩,⟨⟨Z705,(R Z4614 u107 107),(R (R Z7693 u28 28) u44 44),Z705⟩,⟨(R Z1760 u106 106),(R (R (R Z5156 u20 20) u84 84) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2744,(R (R Z5755 u106 106) u107 107),Z2744,Z2744⟩,⟨Z3752,Z6786,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4014 u76 76) u107 107),(R Z6978 u44 44),(R u65 Z64 65)⟩,⟨(R Z1072 u117 117),(R Z4836 u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2018 71),Z5293,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3029 57),(R Z5990 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4183 u20 20) u84 84),(R (R Z7165 u40 40) u104 104),(R u71 Z321 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4970 u107 107),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2430,(R Z5402 u90 90),Z2430,Z2430⟩,⟨(R u126 Z3302 126),Z6244,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z557,(R Z4430 u106 106),(R (R Z7463 u40 40) u104 104),Z557⟩,⟨(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R (R Z5087 u20 20) u84 84) u90 90),(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R (R Z1627 u28 28) u30 30) u31 31)⟩,⟨Z2613,Z5637,Z2613,Z2613⟩,⟨Z3547,(R (R Z6554 u28 28) u44 44),Z3547,Z3547⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z4659 u117 117),(R (R (R Z7760 u28 28) u40 40) u104 104),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1814,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1814,Z1814⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z5778 u106 106),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3783,Z6822,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4060 u90 90),Z7041,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R (R Z4866 u76 76) u106 106),Z1105,Z1105⟩,⟨(R Z2161 u46 46),(R (R Z5336 u90 90) u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3106,Z6048,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z339 7),Z4232,(R Z7205 u28 28),(R u7 Z339 7)⟩,⟨(R u91 Z1375 91),(R (R Z5017 u106 106) u117 117),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),(R Z5532 u106 106),(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨Z3352,(R Z6310 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z647,Z4508,Z7515,Z647⟩,⟨Z1652,(R (R Z5119 u20 20) u84 84),Z1652,Z1652⟩,⟨Z2656,Z5696,Z2656,Z2656⟩,⟨Z3616,(R (R (R Z6676 u40 40) u44 44) u104 104),Z3616,Z3616⟩⟩,⟨⟨(R Z807 u76 76),Z4731,(R Z7829 u44 44),(R Z807 u76 76)⟩,⟨Z1858,(R Z5200 u90 90),Z1858,Z1858⟩,⟨(R u56 Z2879 56),(R Z5801 u107 107),(R u56 Z2879 56),(R u56 Z2879 56)⟩,⟨Z3833,Z6868,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,Z6900,(R u1 Z17 1)⟩,⟨Z859,(R (R (R Z4756 u20 20) u76 76) u84 84),Z859,Z859⟩,⟨(R Z1921 u117 117),(R Z5249 u107 107),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2947 57),(R Z5834 u117 117),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z247,(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7078 u44 44),Z247⟩,⟨(R u7 Z1148 7),(R (R (R Z4911 u20 20) u84 84) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2325,(R Z5368 u90 90),Z2325,Z2325⟩,⟨(R u126 Z3197 126),(R Z6132 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4288 u90 90),Z7281,(R u65 Z428 65)⟩,⟨(R u95 Z1487 95),(R Z5052 u117 117),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2530,Z5580,Z2530,Z2530⟩,⟨Z3437,Z6408,Z3437,Z3437⟩⟩,⟨⟨Z690,(R Z4583 u106 106),(R (R Z7626 u40 40) u104 104),Z690⟩,⟨Z1718,(R (R Z5141 u20 20) u84 84),Z1718,Z1718⟩,⟨Z2700,(R Z5734 u117 117),Z2700,Z2700⟩,⟨Z3713,Z6752,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3988 u76 76) u90 90),Z6939,(R u65 Z34 65)⟩,⟨(R Z943 u27 27),(R Z4782 u76 76),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1973 u104 104),(R Z5278 u107 107),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2963 121),Z5886,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z297,(R (R Z4164 u20 20) u84 84),(R Z7130 u28 28),Z297⟩,⟨Z1210,(R Z4933 u117 117),Z1210,Z1210⟩,⟨Z2401,(R (R (R Z5386 u90 90) u107 107) u117 117),Z2401,Z2401⟩,⟨(R Z3232 u64 64),Z6192,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4387 u107 107),(R (R Z7358 u28 28) u44 44),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u95 (R u91 Z1586 91) 95),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u95 (R u91 Z1586 91) 95),(R u95 (R u91 Z1586 91) 95)⟩,⟨Z2589,(R (R Z5621 u107 107) u117 117),Z2589,Z2589⟩,⟨Z3501,Z6508,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z716 7),Z4622,(R (R (R Z7723 u40 40) u44 44) u104 104),(R u7 Z716 7)⟩,⟨(R Z1764 u106 106),(R (R (R Z5160 u20 20) u84 84) u107 107),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u62 Z2777 62),(R (R Z5760 u106 106) u107 107),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3758,Z6793,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4026 u76 76),(R (R Z6987 u40 40) u104 104),(R u65 Z68 65)⟩,⟨Z1076,(R Z4841 u76 76),Z1076,Z1076⟩,⟨(R u71 Z2023 71),(R Z5299 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3046 121),(R (R Z6010 u40 40) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4191 u90 90),(R (R Z7183 u40 40) u104 104),(R u71 Z326 71)⟩,⟨(R u121 Z1280 121),(R Z4981 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2441,(R Z5407 u90 90),Z2441,Z2441⟩,⟨Z3317,Z6264,Z3317,Z3317⟩⟩,⟨⟨Z602,(R Z4436 u107 107),(R (R Z7474 u40 40) u104 104),Z602⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5106 u20 20) u84 84) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2632,Z5658,Z2632,Z2632⟩,⟨Z3568,(R (R Z6610 u40 40) u104 104),Z3568,Z3568⟩⟩,⟨⟨Z774,Z4671,(R (R Z7764 u28 28) u44 44),Z774⟩,⟨Z1818,(R (R Z5181 u20 20) u84 84),Z1818,Z1818⟩,⟨(R u56 Z2828 56),(R (R Z5784 u106 106) u117 117),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3801,(R Z6842 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z163,Z4079,Z7051,Z163⟩,⟨Z1115,(R (R Z4875 u76 76) u107 107),Z1115,Z1115⟩,⟨Z2207,(R (R Z5343 u90 90) u107 107),Z2207,Z2207⟩,⟨Z3116,(R Z6064 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z362 71),(R Z4260 u90 90),(R (R Z7233 u40 40) u104 104),(R u71 Z362 71)⟩,⟨(R u95 (R u91 Z1379 91) 95),(R Z5022 u107 107),(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,⟨Z2486,Z5540,Z2486,Z2486⟩,⟨Z3372,(R (R Z6329 u40 40) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z653,Z4527,(R (R Z7527 u28 28) u44 44),Z653⟩,⟨(R u1 Z1666 1),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2661,(R Z5710 u106 106),Z2661,Z2661⟩,⟨Z3620,(R (R Z6684 u40 40) u104 104),Z3620,Z3620⟩⟩,⟨⟨Z811,(R Z4738 u76 76),(R (R Z7846 u40 40) u104 104),Z811⟩,⟨(R Z1865 u104 104),(R Z5206 u90 90),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z5809 u107 107),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,⟨Z3859,(R (R Z6875 u40 40) u104 104),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,Z6906,(R u65 Z21 65)⟩,⟨(R Z887 u20 20),(R (R (R Z4760 u20 20) u76 76) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1931,Z5261,Z1931,Z1931⟩,⟨(R u121 Z2951 121),(R Z5843 u117 117),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z270,(R (R Z4140 u20 20) u84 84),Z7084,Z270⟩,⟨(R u71 Z1165 71),(R (R Z4915 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2339,(R (R (R Z5373 u90 90) u106 106) u107 107),Z2339,Z2339⟩,⟨(R u126 Z3201 126),(R (R Z6151 u40 40) u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z443,(R Z4306 u90 90),(R (R Z7286 u40 40) u104 104),Z443⟩,⟨(R u126 Z1535 126),(R (R Z5059 u20 20) u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2547 121),Z5587,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3451,(R (R Z6430 u40 40) u104 104),Z3451,Z3451⟩⟩,⟨⟨Z695,(R Z4588 u106 106),Z7636,Z695⟩,⟨Z1729,(R (R Z5147 u20 20) u84 84),Z1729,Z1729⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z5739 u117 117),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3722,Z6762,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3998 u76 76),Z6952,(R u1 Z38 1)⟩,⟨(R Z966 u84 84),(R (R Z4793 u76 76) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,(R Z5284 u107 107),Z1977,Z1977⟩,⟨(R u62 (R u57 Z2971 57) 62),Z5964,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4168 u20 20) u84 84),(R Z7135 u28 28),(R u7 Z305 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4940 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2407,(R Z5391 u90 90),Z2407,Z2407⟩,⟨(R u95 Z3246 95),Z6208,(R u95 Z3246 95),(R u95 Z3246 95)⟩⟩,⟨⟨(R Z514 u27 27),Z4396,(R (R Z7406 u40 40) u104 104),(R Z514 u27 27)⟩,⟨(R u95 (R u91 Z1591 91) 95),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R u95 (R u91 Z1591 91) 95),(R u95 (R u91 Z1591 91) 95)⟩,⟨Z2598,Z5626,Z2598,Z2598⟩,⟨Z3524,(R (R Z6515 u40 40) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z736 71),(R Z4635 u117 117),(R (R (R Z7743 u28 28) u40 40) u104 104),(R u71 Z736 71)⟩,⟨Z1773,(R (R Z5165 u20 20) u84 84),Z1773,Z1773⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z5764 u106 106) u117 117),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3763,Z6799,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z87,(R Z4046 u76 76),(R (R Z6997 u28 28) u44 44),Z87⟩,⟨Z1088,(R (R Z4849 u76 76) u106 106),Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z5306,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z6016 u44 44),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4204,(R Z7192 u28 28),(R u71 Z330 71)⟩,⟨(R Z1312 u28 28),(R Z5003 u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2450 u107 107),(R (R Z5413 u90 90) u117 117),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3322,Z6272,Z3322,Z3322⟩⟩,⟨⟨Z621,(R Z4455 u117 117),(R (R Z7482 u40 40) u104 104),Z621⟩,⟨(R u95 Z1640 95),(R (R Z5110 u20 20) u84 84),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2643,(R (R Z5663 u106 106) u107 107),Z2643,Z2643⟩,⟨Z3591,Z6644,Z3591,Z3591⟩⟩,⟨⟨Z783,Z4691,(R (R (R Z7808 u40 40) u44 44) u104 104),Z783⟩,⟨Z1834,(R (R Z5186 u20 20) u84 84),Z1834,Z1834⟩,⟨Z2839,(R Z5790 u107 107),Z2839,Z2839⟩,⟨Z3808,(R Z6847 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4086 u107 107),Z7060,(R (R Z191 u76 76) u84 84)⟩,⟨Z1123,(R Z4882 u76 76),Z1123,Z1123⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R Z5348 u90 90) u117 117),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3120,Z6095,Z3120,Z3120⟩⟩,⟨⟨(R u71 Z368 71),(R Z4266 u90 90),(R (R (R Z7252 u28 28) u40 40) u104 104),(R u71 Z368 71)⟩,⟨(R u91 Z1391 91),(R Z5027 u107 107),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2499,(R (R Z5547 u106 106) u117 117),Z2499,Z2499⟩,⟨Z3382,Z6340,Z3382,Z3382⟩⟩,⟨⟨(R Z673 u30 30),Z4548,(R (R (R Z7557 u40 40) u44 44) u104 104),(R Z673 u30 30)⟩,⟨(R u1 Z1677 1),(R (R (R Z5128 u20 20) u84 84) u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2665,(R Z5715 u106 106),Z2665,Z2665⟩,⟨Z3647,Z6710,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4742 u76 76) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1870 u104 104),Z5227,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u57 Z2933 57),(R Z5816 u107 107),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3863,Z6882,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3975 u76 76),Z6924,(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R Z5268 u106 106) u107 107),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u121 Z2955 121),Z5852,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z289,(R (R Z4148 u20 20) u84 84),Z7107,Z289⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z4921 u90 90),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2346,(R (R Z5377 u90 90) u106 106),Z2346,Z2346⟩,⟨(R u126 Z3205 126),Z6164,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z453,(R Z4311 u90 90),Z7299,Z453⟩,⟨(R u126 Z1546 126),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2573,(R Z5609 u106 106),Z2573,Z2573⟩,⟨Z3458,Z6452,Z3458,Z3458⟩⟩,⟨⟨Z701,(R Z4596 u107 107),Z7641,Z701⟩,⟨Z1751,(R (R (R Z5151 u20 20) u84 84) u106 106),Z1751,Z1751⟩,⟨Z2735,(R Z5748 u117 117),Z2735,Z2735⟩,⟨Z3738,Z6772,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4007 u76 76),(R (R Z6966 u40 40) u104 104),(R u1 Z43 1)⟩,⟨Z1046,(R (R Z4798 u76 76) u90 90),Z1046,Z1046⟩,⟨(R u7 Z1995 7),(R Z5288 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3018,Z5980,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4174 u20 20) u84 84) u117 117),Z7156,(R u7 Z317 7)⟩,⟨Z1235,(R (R Z4948 u90 90) u117 117),Z1235,Z1235⟩,⟨Z2422,(R Z5396 u90 90),Z2422,Z2422⟩,⟨Z3258,Z6224,Z3258,Z3258⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4415,(R (R (R Z7448 u28 28) u40 40) u104 104),(R (R Z541 u76 76) u107 107)⟩,⟨(R u95 (R u91 Z1597 91) 95),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u95 (R u91 Z1597 91) 95),(R u95 (R u91 Z1597 91) 95)⟩,⟨Z2608,Z5631,Z2608,Z2608⟩,⟨Z3531,Z6526,Z3531,Z3531⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4647,(R Z7753 u28 28),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1791,(R (R Z5170 u20 20) u84 84),Z1791,Z1791⟩,⟨(R u62 Z2792 62),(R Z5772 u106 106),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3776,Z6815,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4055,Z7020,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1100 u30 30),(R (R Z4861 u76 76) u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5331 u90 90) u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6031,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z334,(R Z4220 u107 107),(R Z7198 u44 44),Z334⟩,⟨(R u91 Z1370 91),(R (R Z5012 u106 106) u107 107),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2454,(R Z5517 u117 117),Z2454,Z2454⟩,⟨Z3335,Z6294,Z3335,Z3335⟩⟩,⟨⟨Z632,(R Z4478 u107 107),Z7505,Z632⟩,⟨Z1646,(R (R Z5115 u20 20) u84 84),Z1646,Z1646⟩,⟨Z2649,(R Z5671 u106 106),Z2649,Z2649⟩,⟨Z3596,(R (R Z6656 u40 40) u104 104),Z3596,Z3596⟩⟩,⟨⟨Z799,(R Z4719 u117 117),(R (R (R Z7823 u40 40) u44 44) u104 104),Z799⟩,⟨Z1848,(R Z5195 u90 90),Z1848,Z1848⟩,⟨(R (R Z2873 u117 117) u120 120),(R Z5796 u107 107),(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,⟨Z3827,Z6862,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4107 u117 117),Z7067,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1127,(R Z4892 u76 76),Z1127,Z1127⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5357 u90 90),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6110,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4275 u90 90) u106 106),(R (R Z7267 u40 40) u104 104),(R u1 Z392 1)⟩,⟨Z1464,(R Z5032 u117 117),Z1464,Z1464⟩,⟨(R Z2504 u104 104),Z5560,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3388,Z6358,Z3388,Z3388⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4559 u106 106),Z7577,(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R (R Z5132 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2671 56),(R (R Z5721 u107 107) u117 117),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3663,Z6724,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z843 65),(R Z4746 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,Z5236,Z1893,Z1893⟩,⟨(R u57 Z2939 57),Z5821,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3873,Z6888,Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3878,Z6895,(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1902,Z5245,Z1902,Z1902⟩,⟨(R u57 Z2944 57),(R Z5828 u117 117),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4124 u20 20) u84 84),Z7075,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z4908 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2319 u46 46),(R Z5365 u90 90),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u62 Z3181 62),Z6126,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4283 u90 90),Z7276,(R u65 Z422 65)⟩,⟨Z1481,Z5045,Z1481,Z1481⟩,⟨(R u57 Z2512 57),(R Z5573 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3430,Z6394,Z3430,Z3430⟩⟩,⟨⟨Z686,(R (R Z4575 u106 106) u117 117),(R (R Z7613 u40 40) u104 104),Z686⟩,⟨(R u65 Z1703 65),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2690 u20 20),Z5727,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3708,Z6746,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3983 u76 76),Z6934,(R u65 Z31 65)⟩,⟨(R Z940 u20 20),(R (R Z4774 u76 76) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1969,(R Z5275 u106 106),Z1969,Z1969⟩,⟨(R u121 Z2960 121),(R Z5865 u117 117),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z294,(R (R Z4160 u20 20) u84 84),(R (R Z7123 u40 40) u104 104),Z294⟩,⟨(R u56 Z1197 56),(R Z4927 u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u126 Z2388 126),(R (R Z5383 u90 90) u107 107),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u126 Z3210 126),Z6178,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4383 u106 106),(R (R Z7338 u40 40) u104 104),(R (R Z487 u76 76) u90 90)⟩,⟨(R u95 Z1583 95),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨Z2584,(R Z5616 u106 106),Z2584,Z2584⟩,⟨Z3489,Z6492,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z707 7),(R Z4616 u107 107),(R Z7696 u28 28),(R u7 Z707 7)⟩,⟨Z1761,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1761,Z1761⟩,⟨Z2745,(R (R Z5756 u106 106) u107 107),Z2745,Z2745⟩,⟨Z3753,(R (R Z6788 u40 40) u104 104),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4019 u76 76),Z6980,(R u65 Z65 65)⟩,⟨(R Z1073 u117 117),(R Z4838 u76 76),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2019 71),(R Z5294 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3030 57),(R Z5992 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4184 u20 20) u84 84),(R (R Z7166 u40 40) u104 104),(R u71 Z322 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4973,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2431,(R Z5403 u90 90),Z2431,Z2431⟩,⟨(R u126 Z3303 126),Z6248,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4431 u106 106),Z7466,(R (R Z569 u28 28) u44 44)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R Z5102 u20 20) u84 84),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2619,(R Z5648 u117 117),Z2619,Z2619⟩,⟨Z3563,(R (R Z6555 u28 28) u44 44),Z3563,Z3563⟩⟩,⟨⟨Z758,Z4667,(R (R (R Z7761 u28 28) u40 40) u104 104),Z758⟩,⟨(R Z1815 u107 107),(R (R Z5176 u20 20) u84 84),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2825,(R (R Z5779 u106 106) u117 117),Z2825,Z2825⟩,⟨Z3784,Z6826,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4067,(R Z7043 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R (R Z4867 u76 76) u106 106),Z1108,Z1108⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5338 u90 90),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3107,Z6052,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z340 7),(R Z4240 u117 117),(R (R Z7210 u40 40) u104 104),(R u7 Z340 7)⟩,⟨(R u91 Z1376 91),(R Z5019 u106 106),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R Z5533 u107 107),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3353,(R Z6312 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z649,(R Z4515 u106 106),(R Z7518 u44 44),Z649⟩,⟨Z1658,(R (R Z5120 u20 20) u84 84),Z1658,Z1658⟩,⟨Z2657,(R Z5698 u117 117),Z2657,Z2657⟩,⟨Z3617,(R (R Z6680 u40 40) u104 104),Z3617,Z3617⟩⟩,⟨⟨Z808,Z4732,Z7832,Z808⟩,⟨Z1859,(R Z5201 u90 90),Z1859,Z1859⟩,⟨(R u56 Z2882 56),(R (R Z5803 u107 107) u117 117),(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3835,(R (R Z6869 u40 40) u104 104),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,Z6902,(R u1 Z18 1)⟩,⟨Z864,(R (R (R Z4757 u20 20) u76 76) u84 84),Z864,Z864⟩,⟨(R Z1922 u117 117),(R Z5254 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2948 57),Z5837,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z267,(R (R Z4135 u20 20) u84 84),Z7080,Z267⟩,⟨(R u71 Z1158 71),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2332,(R (R Z5369 u90 90) u117 117),Z2332,Z2332⟩,⟨(R u126 Z3198 126),Z6138,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4291 u90 90),(R (R (R Z7283 u40 40) u44 44) u104 104),(R u65 Z430 65)⟩,⟨Z1490,(R Z5053 u117 117),Z1490,Z1490⟩,⟨(R u121 Z2535 121),(R Z5582 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3439,(R Z6412 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z691,(R Z4584 u106 106),(R Z7627 u44 44),Z691⟩,⟨Z1723,(R (R Z5142 u20 20) u84 84),Z1723,Z1723⟩,⟨Z2706,Z5736,Z2706,Z2706⟩,⟨Z3715,(R Z6754 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z35,(R Z3994 u76 76),(R (R Z6941 u40 40) u104 104),Z35⟩,⟨(R u91 Z954 91),(R Z4783 u76 76),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1974 u104 104),(R Z5279 u107 107),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2964 121),Z5956,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z298,(R (R Z4165 u20 20) u84 84),(R (R (R Z7132 u28 28) u40 40) u104 104),Z298⟩,⟨Z1222,Z4935,Z1222,Z1222⟩,⟨Z2402,(R (R Z5388 u90 90) u107 107),Z2402,Z2402⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z6194 u28 28),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4388 u107 107),(R (R Z7383 u40 40) u104 104),(R (R Z491 u90 90) u106 106)⟩,⟨(R u95 Z1588 95),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨Z2590,(R Z5623 u107 107),Z2590,Z2590⟩,⟨Z3503,Z6512,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z720 7),Z4623,(R (R Z7725 u40 40) u104 104),(R u7 Z720 7)⟩,⟨Z1765,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),Z1765,Z1765⟩,⟨(R u62 Z2780 62),(R Z5761 u106 106),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3759,Z6794,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4030 u76 76),(R Z6988 u44 44),(R u65 Z69 65)⟩,⟨Z1077,(R Z4842 u76 76),Z1077,Z1077⟩,⟨(R Z2024 u104 104),Z5301,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R (R Z6011 u40 40) u104 104),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4192 u90 90),Z7188,(R u71 Z327 71)⟩,⟨Z1296,Z4989,Z1296,Z1296⟩,⟨Z2443,(R (R Z5408 u90 90) u117 117),Z2443,Z2443⟩,⟨Z3318,Z6268,Z3318,Z3318⟩⟩,⟨⟨Z609,Z4439,(R (R (R Z7479 u40 40) u44 44) u104 104),Z609⟩,⟨(R u95 Z1635 95),(R (R Z5107 u20 20) u84 84),(R u95 Z1635 95),(R u95 Z1635 95)⟩,⟨Z2634,(R Z5659 u117 117),Z2634,Z2634⟩,⟨Z3569,(R Z6614 u44 44),Z3569,Z3569⟩⟩,⟨⟨Z777,(R Z4678 u117 117),(R (R Z7765 u28 28) u44 44),Z777⟩,⟨Z1821,(R (R Z5182 u20 20) u84 84),Z1821,Z1821⟩,⟨(R u56 Z2830 56),(R (R Z5785 u106 106) u117 117),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3803,(R (R (R Z6843 u28 28) u40 40) u104 104),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4082 u106 106),Z7053,(R Z164 u20 20)⟩,⟨Z1118,(R Z4876 u76 76),Z1118,Z1118⟩,⟨(R Z2210 u44 44),(R Z5344 u90 90),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3117,Z6076,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z363 71),(R Z4262 u90 90),(R (R Z7243 u40 40) u104 104),(R u71 Z363 71)⟩,⟨(R u91 Z1381 91),(R Z5023 u107 107),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2487,(R (R Z5542 u106 106) u107 107),Z2487,Z2487⟩,⟨Z3373,(R (R Z6332 u40 40) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z654,Z4531,(R (R Z7541 u40 40) u104 104),Z654⟩,⟨(R u1 Z1669 1),(R (R Z5125 u20 20) u84 84),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2662,(R Z5711 u106 106),Z2662,Z2662⟩,⟨Z3642,(R (R Z6688 u40 40) u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z814 1),(R Z4739 u76 76),(R (R Z7848 u40 40) u104 104),(R u1 Z814 1)⟩,⟨(R Z1866 u104 104),(R Z5207 u90 90),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z5810 u107 107),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨Z3860,(R (R Z6876 u40 40) u104 104),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R (R Z6912 u40 40) u104 104),(R u65 Z22 65)⟩,⟨Z897,(R (R (R Z4761 u20 20) u76 76) u84 84),Z897,Z897⟩,⟨(R (R Z1945 u40 40) u46 46),Z5262,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u121 Z2952 121),Z5846,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z284,(R (R Z4142 u20 20) u84 84),(R (R Z7090 u40 40) u104 104),Z284⟩,⟨(R u71 Z1167 71),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2342,(R (R Z5374 u90 90) u106 106),Z2342,Z2342⟩,⟨(R u126 Z3202 126),(R (R Z6152 u40 40) u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z446,(R Z4307 u90 90),(R Z7287 u44 44),Z446⟩,⟨(R u126 Z1536 126),(R (R Z5060 u20 20) u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2548 121),(R Z5589 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3454,(R (R Z6432 u40 40) u104 104),Z3454,Z3454⟩⟩,⟨⟨Z696,(R Z4590 u107 107),Z7637,Z696⟩,⟨Z1741,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1741,Z1741⟩,⟨(R (R Z2717 u84 84) u120 120),Z5741,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3733,Z6766,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3999 u76 76),(R Z6955 u44 44),(R u1 Z39 1)⟩,⟨Z1023,(R (R Z4794 u76 76) u90 90),Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z5285,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z5968,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4170 u20 20) u84 84),(R (R Z7147 u40 40) u104 104),(R u7 Z309 7)⟩,⟨(R Z1232 u120 120),(R (R Z4942 u90 90) u106 106),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2413,(R Z5392 u90 90),Z2413,Z2413⟩,⟨(R u95 Z3247 95),Z6212,(R u95 Z3247 95),(R u95 Z3247 95)⟩⟩,⟨⟨Z515,Z4399,Z7416,Z515⟩,⟨(R u95 (R u91 Z1592 91) 95),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u95 (R u91 Z1592 91) 95),(R u95 (R u91 Z1592 91) 95)⟩,⟨Z2602,Z5627,Z2602,Z2602⟩,⟨Z3527,(R (R Z6516 u40 40) u104 104),Z3527,Z3527⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4643,(R (R Z7744 u28 28) u44 44),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1779,(R (R Z5166 u20 20) u84 84),Z1779,Z1779⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z5766 u106 106),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3764,Z6810,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z88,(R Z4048 u76 76),(R (R Z7011 u40 40) u104 104),Z88⟩,⟨Z1092,(R Z4851 u76 76),Z1092,Z1092⟩,⟨(R u57 Z2095 57),(R Z5308 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,Z6020,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z331 71),Z4211,Z7194,(R u71 Z331 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5006,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2451,(R (R Z5414 u90 90) u117 117),Z2451,Z2451⟩,⟨Z3325,(R (R Z6276 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z628,Z4463,(R Z7483 u44 44),Z628⟩,⟨(R u95 Z1642 95),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u95 Z1642 95),(R u95 Z1642 95)⟩,⟨Z2644,(R Z5664 u106 106),Z2644,Z2644⟩,⟨Z3593,Z6648,Z3593,Z3593⟩⟩,⟨⟨Z787,(R Z4715 u117 117),(R (R Z7809 u40 40) u104 104),Z787⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R (R Z5188 u20 20) u84 84) u117 117),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2868,(R Z5791 u107 107),Z2868,Z2868⟩,⟨Z3809,Z6856,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4087 u107 107),Z7061,(R (R Z192 u76 76) u84 84)⟩,⟨Z1124,(R Z4887 u76 76),Z1124,Z1124⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z5350 u90 90),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3124,Z6102,Z3124,Z3124⟩⟩,⟨⟨(R Z386 u104 104),(R Z4267 u90 90),(R (R Z7253 u28 28) u44 44),(R Z386 u104 104)⟩,⟨(R u91 Z1427 91),(R Z5028 u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2501 u104 104),(R Z5549 u106 106),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3384,Z6342,Z3384,Z3384⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4551,(R (R Z7559 u40 40) u104 104),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1678 1),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2666,(R Z5716 u106 106),Z2666,Z2666⟩,⟨Z3649,Z6717,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z825 1),(R Z4743 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1871,(R Z5231 u117 117),Z1871,Z1871⟩,⟨(R u57 Z2935 57),Z5817,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3864,Z6885,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3976 u76 76),Z6925,(R u65 Z27 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4766 u20 20) u76 76) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1955,(R Z5269 u106 106),Z1955,Z1955⟩,⟨(R u121 Z2956 121),(R Z5858 u117 117),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z290,(R (R (R Z4150 u20 20) u84 84) u106 106),(R (R Z7113 u40 40) u104 104),Z290⟩,⟨(R u71 Z1174 71),Z4923,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2347,(R (R (R Z5378 u90 90) u106 106) u117 117),Z2347,Z2347⟩,⟨(R u126 Z3206 126),Z6172,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z454,Z4370,Z7300,Z454⟩,⟨(R Z1547 u90 90),(R (R (R Z5064 u20 20) u84 84) u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2576,(R Z5610 u106 106),Z2576,Z2576⟩,⟨Z3469,Z6468,Z3469,Z3469⟩⟩,⟨⟨Z702,(R (R Z4606 u107 107) u117 117),(R (R (R Z7647 u28 28) u40 40) u104 104),Z702⟩,⟨Z1754,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1754,Z1754⟩,⟨Z2740,(R Z5749 u117 117),Z2740,Z2740⟩,⟨Z3739,Z6778,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4010 u76 76) u106 106),(R Z6972 u28 28),(R u1 Z45 1)⟩,⟨Z1054,(R (R Z4822 u76 76) u117 117),Z1054,Z1054⟩,⟨(R u7 Z1996 7),Z5290,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3019 57),Z5984,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4175 u20 20) u84 84) u117 117),(R (R Z7158 u40 40) u104 104),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),(R Z4950 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2425,(R Z5397 u90 90),Z2425,Z2425⟩,⟨(R u126 Z3291 126),Z6226,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z547,Z4416,(R (R Z7449 u28 28) u44 44),Z547⟩,⟨(R u95 (R u91 Z1598 91) 95),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u95 (R u91 Z1598 91) 95),(R u95 (R u91 Z1598 91) 95)⟩,⟨Z2610,Z5633,Z2610,Z2610⟩,⟨Z3534,Z6532,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z746 71),Z4652,(R (R (R Z7754 u28 28) u40 40) u104 104),(R u71 Z746 71)⟩,⟨Z1794,(R (R Z5171 u20 20) u84 84),Z1794,Z1794⟩,⟨(R u126 Z2815 126),(R Z5773 u106 106),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3778,Z6817,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4056,Z7026,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z4862 u76 76) u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2145,(R Z5332 u90 90),Z2145,Z2145⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6032,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4224,Z7200,(R u7 Z335 7)⟩,⟨(R u95 (R u91 Z1372 91) 95),(R Z5013 u106 106),(R u95 (R u91 Z1372 91) 95),(R u95 (R u91 Z1372 91) 95)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z5519,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3337,Z6296,Z3337,Z3337⟩⟩,⟨⟨Z635,Z4490,(R Z7508 u44 44),Z635⟩,⟨Z1649,(R (R Z5116 u20 20) u84 84),Z1649,Z1649⟩,⟨Z2651,(R (R Z5676 u107 107) u117 117),Z2651,Z2651⟩,⟨Z3613,Z6664,Z3613,Z3613⟩⟩,⟨⟨Z800,(R Z4720 u117 117),(R (R Z7824 u40 40) u104 104),Z800⟩,⟨Z1852,(R Z5197 u90 90),Z1852,Z1852⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z5797 u107 107),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z3828,Z6863,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4115,Z7069,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1128,(R (R Z4900 u76 76) u117 117),Z1128,Z1128⟩,⟨Z2295,(R (R Z5359 u90 90) u117 117),Z2295,Z2295⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6111,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4276 u90 90) u106 106),Z7270,(R u1 Z398 1)⟩,⟨(R (R Z1469 u30 30) u31 31),Z5035,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R Z2505 u104 104),Z5561,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3422,Z6360,Z3422,Z3422⟩⟩,⟨⟨Z679,(R Z4562 u106 106),(R (R Z7583 u40 40) u104 104),Z679⟩,⟨(R u65 Z1695 65),(R (R Z5133 u20 20) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2672 56),(R Z5723 u107 107),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3671,(R (R Z6726 u40 40) u104 104),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4747 u76 76) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1895,(R Z5237 u106 106),Z1895,Z1895⟩,⟨(R u57 Z2940 57),Z5822,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3874,Z6889,Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3879,(R (R Z6896 u40 40) u104 104),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1919,Z5246,Z1919,Z1919⟩,⟨(R u57 Z2945 57),Z5831,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4126 u20 20) u84 84) u90 90),Z7076,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z4909 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2320 u46 46),(R Z5366 u90 90),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6127,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4284 u90 90),(R (R Z7278 u40 40) u104 104),(R u65 Z424 65)⟩,⟨(R u95 Z1484 95),(R Z5047 u117 117),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u57 Z2515 57),Z5575,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3433,Z6404,Z3433,Z3433⟩⟩,⟨⟨Z687,(R (R Z4576 u106 106) u117 117),(R (R (R Z7623 u40 40) u44 44) u104 104),Z687⟩,⟨(R u65 Z1704 65),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2694,(R Z5728 u117 117),Z2694,Z2694⟩,⟨Z3710,Z6749,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3984 u76 76),(R Z6936 u28 28),(R u65 Z32 65)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z4776 u76 76),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R Z1971 u104 104),(R Z5276 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2961 121),Z5868,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z295,(R (R Z4162 u20 20) u84 84),Z7126,Z295⟩,⟨(R u56 Z1202 56),(R Z4928 u107 107),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u126 Z2390 126),(R (R Z5384 u90 90) u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3211,Z6184,Z3211,Z3211⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4384 u106 106),(R (R Z7348 u40 40) u104 104),(R (R Z488 u76 76) u106 106)⟩,⟨(R u95 (R u91 Z1584 91) 95),(R (R Z5071 u20 20) u84 84),(R u95 (R u91 Z1584 91) 95),(R u95 (R u91 Z1584 91) 95)⟩,⟨Z2585,(R Z5617 u107 107),Z2585,Z2585⟩,⟨Z3498,(R Z6493 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z710 7),(R Z4618 u107 107),(R (R Z7707 u40 40) u104 104),(R u7 Z710 7)⟩,⟨(R Z1762 u106 106),(R (R (R Z5158 u20 20) u84 84) u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2772,(R (R (R Z5757 u106 106) u107 107) u117 117),Z2772,Z2772⟩,⟨Z3756,(R Z6789 u44 44),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4020 u76 76),(R Z6982 u28 28),(R u65 Z66 65)⟩,⟨(R Z1074 u117 117),(R (R Z4839 u76 76) u106 106),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2021 71),Z5296,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3032 57),Z6004,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4186 u20 20) u84 84),(R Z7167 u44 44),(R u71 Z324 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4975 u117 117),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2435,(R (R Z5404 u90 90) u117 117),Z2435,Z2435⟩,⟨(R u126 Z3306 126),Z6252,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4432 u106 106),Z7467,(R (R Z572 u28 28) u44 44)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R Z5103 u20 20) u84 84),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2620,(R Z5649 u117 117),Z2620,Z2620⟩,⟨Z3564,(R Z6560 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z770,Z4668,(R (R (R Z7762 u28 28) u40 40) u104 104),Z770⟩,⟨(R Z1816 u107 107),(R (R Z5178 u20 20) u84 84),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u56 Z2826 56),(R Z5781 u106 106),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3786,(R (R Z6834 u40 40) u104 104),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z141,Z4068,(R (R Z7048 u40 40) u104 104),Z141⟩,⟨Z1112,(R (R Z4868 u76 76) u107 107),Z1112,Z1112⟩,⟨Z2200,(R Z5341 u90 90),Z2200,Z2200⟩,⟨Z3114,Z6056,Z3114,Z3114⟩⟩,⟨⟨(R u7 Z342 7),Z4252,(R (R Z7222 u40 40) u104 104),(R u7 Z342 7)⟩,⟨(R u91 Z1377 91),(R Z5020 u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2481,Z5534,Z2481,Z2481⟩,⟨Z3355,Z6324,Z3355,Z3355⟩⟩,⟨⟨Z651,(R Z4519 u107 107),Z7520,Z651⟩,⟨Z1659,(R (R Z5121 u20 20) u84 84),Z1659,Z1659⟩,⟨Z2659,Z5701,Z2659,Z2659⟩,⟨Z3618,(R (R Z6682 u40 40) u104 104),Z3618,Z3618⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4733 u20 20) u76 76) u84 84),(R (R (R Z7844 u40 40) u44 44) u104 104),(R Z809 u76 76)⟩,⟨Z1860,(R Z5203 u90 90),Z1860,Z1860⟩,⟨(R u56 Z2885 56),(R Z5805 u107 107),(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3854,Z6871,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,Z6903,(R u65 Z19 65)⟩,⟨Z882,(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),Z882,Z882⟩,⟨(R Z1923 u117 117),Z5257,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2949 121),(R Z5839 u117 117),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z268,(R (R Z4136 u20 20) u84 84),Z7081,Z268⟩,⟨(R u71 Z1161 71),(R (R Z4913 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2334,(R Z5371 u90 90),Z2334,Z2334⟩,⟨(R u126 Z3199 126),(R (R Z6149 u40 40) u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4294 u90 90),(R (R Z7284 u40 40) u104 104),(R u65 Z431 65)⟩,⟨Z1498,Z5056,Z1498,Z1498⟩,⟨(R u121 Z2541 121),(R Z5583 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3441,Z6424,Z3441,Z3441⟩⟩,⟨⟨Z692,(R Z4586 u106 106),(R Z7628 u44 44),Z692⟩,⟨Z1724,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1724,Z1724⟩,⟨(R Z2713 u120 120),Z5737,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3716,(R (R Z6759 u40 40) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3995 u76 76),(R Z6942 u44 44),(R u1 Z36 1)⟩,⟨(R u91 Z958 91),(R (R Z4787 u76 76) u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1975,(R (R Z5281 u107 107) u117 117),Z1975,Z1975⟩,⟨(R u62 (R u57 Z2966 57) 62),Z5958,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4166 u20 20) u84 84),(R (R Z7133 u28 28) u44 44),(R u7 Z302 7)⟩,⟨(R Z1229 u84 84),Z4936,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2404,(R (R Z5389 u90 90) u107 107),Z2404,Z2404⟩,⟨(R (R Z3234 u31 31) u64 64),Z6202,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z4391,(R Z7392 u44 44),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u95 Z1589 95),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨Z2592,(R Z5624 u107 107),Z2592,Z2592⟩,⟨Z3505,(R (R Z6513 u40 40) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z723 7),Z4624,(R (R Z7726 u40 40) u104 104),(R u7 Z723 7)⟩,⟨Z1768,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1768,Z1768⟩,⟨(R u62 Z2781 62),(R Z5762 u106 106),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3760,Z6795,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4042 u76 76),Z6990,(R u65 Z70 65)⟩,⟨Z1079,(R Z4843 u76 76),Z1079,Z1079⟩,⟨Z2083,Z5302,Z2083,Z2083⟩,⟨(R u121 Z3055 121),(R (R Z6012 u40 40) u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4199,Z7189,(R u71 Z328 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z4994,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2448 u107 107),(R Z5410 u90 90),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3319,Z6269,Z3319,Z3319⟩⟩,⟨⟨Z615,Z4440,(R (R Z7480 u40 40) u104 104),Z615⟩,⟨(R u95 Z1637 95),(R (R Z5108 u20 20) u84 84),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨Z2635,Z5661,Z2635,Z2635⟩,⟨Z3570,(R (R Z6636 u40 40) u104 104),Z3570,Z3570⟩⟩,⟨⟨Z779,(R Z4679 u117 117),(R Z7767 u28 28),Z779⟩,⟨Z1822,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1822,Z1822⟩,⟨(R u56 Z2832 56),(R Z5788 u106 106),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3805,(R (R Z6844 u28 28) u44 44),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4083 u106 106),Z7056,(R (R Z188 u76 76) u84 84)⟩,⟨Z1119,(R Z4877 u76 76),Z1119,Z1119⟩,⟨(R Z2212 u44 44),(R Z5345 u90 90),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3118,Z6080,Z3118,Z3118⟩⟩,⟨⟨(R u71 Z365 71),(R Z4263 u90 90),(R Z7250 u28 28),(R u71 Z365 71)⟩,⟨(R u95 (R u91 Z1384 91) 95),(R Z5024 u107 107),(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,⟨Z2490,(R Z5543 u106 106),Z2490,Z2490⟩,⟨Z3375,(R Z6333 u44 44),Z3375,Z3375⟩⟩,⟨⟨Z657,(R Z4539 u117 117),(R (R Z7547 u40 40) u104 104),Z657⟩,⟨(R u1 Z1672 1),(R (R Z5126 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2663,(R Z5712 u106 106),Z2663,Z2663⟩,⟨Z3644,(R Z6694 u44 44),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z817 1),(R Z4740 u76 76),(R Z7850 u44 44),(R u1 Z817 1)⟩,⟨(R Z1867 u104 104),(R Z5225 u106 106),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R Z5812 u107 107) u117 117),(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩,⟨Z3861,(R Z6878 u44 44),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3903 u20 20) u84 84),Z6920,(R u65 Z23 65)⟩,⟨Z909,(R (R (R Z4762 u20 20) u76 76) u84 84),Z909,Z909⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5264 u117 117),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u121 Z2953 121),(R Z5848 u117 117),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z287,(R (R Z4144 u20 20) u84 84),Z7096,Z287⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R Z4919 u20 20) u84 84),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2344,(R (R Z5375 u90 90) u106 106),Z2344,Z2344⟩,⟨(R u126 Z3203 126),(R Z6154 u44 44),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z450,(R Z4308 u90 90),Z7295,Z450⟩,⟨(R u126 Z1541 126),(R (R Z5061 u20 20) u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2556 u117 117),Z5597,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3455,Z6440,Z3455,Z3455⟩⟩,⟨⟨Z699,(R Z4591 u107 107),(R Z7639 u44 44),Z699⟩,⟨Z1744,(R (R (R Z5149 u20 20) u84 84) u106 106),Z1744,Z1744⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z5743 u117 117),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3735,Z6767,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4000 u76 76),Z6957,(R u1 Z40 1)⟩,⟨Z1032,(R (R (R Z4795 u76 76) u90 90) u117 117),Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z5286,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z5972,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4171 u20 20) u84 84),(R (R Z7153 u40 40) u104 104),(R u7 Z311 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4946 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2415,(R (R Z5393 u90 90) u117 117),Z2415,Z2415⟩,⟨(R u95 Z3256 95),(R (R Z6216 u40 40) u104 104),(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4407 u117 117),(R (R Z7418 u40 40) u104 104),(R Z519 u27 27)⟩,⟨(R u95 Z1594 95),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2605,(R Z5628 u117 117),Z2605,Z2605⟩,⟨Z3528,(R Z6519 u44 44),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z740 71),Z4644,(R Z7747 u28 28),(R u71 Z740 71)⟩,⟨Z1787,(R (R Z5167 u20 20) u84 84),Z1787,Z1787⟩,⟨(R u62 Z2789 62),(R Z5767 u106 106),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3773,Z6812,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4051 u20 20) u84 84),Z7016,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1095,(R (R (R Z4859 u76 76) u106 106) u107 107),Z1095,Z1095⟩,⟨(R u121 Z2126 121),(R Z5309 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6022,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4216 u106 106),Z7195,(R u71 Z332 71)⟩,⟨(R u95 (R u91 Z1368 91) 95),(R Z5008 u117 117),(R u95 (R u91 Z1368 91) 95),(R u95 (R u91 Z1368 91) 95)⟩,⟨(R Z2452 u107 107),(R Z5417 u90 90),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3326,Z6284,Z3326,Z3326⟩⟩,⟨⟨Z629,Z4467,(R (R Z7496 u40 40) u104 104),Z629⟩,⟨Z1643,(R (R Z5113 u20 20) u84 84),Z1643,Z1643⟩,⟨Z2645,(R Z5666 u106 106),Z2645,Z2645⟩,⟨Z3594,Z6652,Z3594,Z3594⟩⟩,⟨⟨Z788,(R Z4716 u117 117),(R (R Z7810 u40 40) u104 104),Z788⟩,⟨Z1846,(R (R (R Z5189 u20 20) u84 84) u117 117),Z1846,Z1846⟩,⟨Z2869,(R (R Z5792 u107 107) u117 117),Z2869,Z2869⟩,⟨Z3823,(R (R Z6858 u40 40) u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4088 u107 107),(R (R Z7063 u40 40) u104 104),(R (R Z193 u76 76) u84 84)⟩,⟨Z1125,(R Z4888 u76 76),Z1125,Z1125⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z5351 u90 90),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6104,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z387,(R Z4271 u90 90),(R Z7255 u28 28),Z387⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5029,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2502 u104 104),(R Z5550 u106 106),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3385,Z6352,Z3385,Z3385⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4554 u106 106) u107 107),(R (R Z7560 u40 40) u104 104),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R (R Z5130 u20 20) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2667 56),(R Z5717 u107 107),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3653,Z6719,Z3653,Z3653⟩⟩,⟨⟨(R u1 Z827 1),(R Z4744 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1874,Z5233,Z1874,Z1874⟩,⟨(R u57 Z2936 57),Z5818,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3866,Z6886,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z3978 u20 20) u76 76) u84 84),Z6926,(R u65 Z28 65)⟩,⟨(R Z915 u90 90),(R (R (R Z4767 u20 20) u76 76) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1956,(R Z5270 u106 106),Z1956,Z1956⟩,⟨(R u121 Z2957 121),(R Z5859 u117 117),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z291,(R (R (R Z4151 u20 20) u84 84) u106 106),(R Z7114 u44 44),Z291⟩,⟨(R u95 (R u71 Z1175 71) 95),Z4924,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u126 Z2377 126),(R (R Z5380 u90 90) u106 106),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3207 126),Z6174,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z456,Z4371,(R (R Z7302 u40 40) u104 104),Z456⟩,⟨(R u95 (R u91 Z1580 91) 95),(R (R Z5065 u20 20) u84 84),(R u95 (R u91 Z1580 91) 95),(R u95 (R u91 Z1580 91) 95)⟩,⟨Z2579,(R Z5612 u106 106),Z2579,Z2579⟩,⟨Z3471,Z6472,Z3471,Z3471⟩⟩,⟨⟨Z703,(R (R Z4607 u107 107) u117 117),Z7672,Z703⟩,⟨Z1757,(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),Z1757,Z1757⟩,⟨Z2741,Z5752,Z2741,Z2741⟩,⟨Z3741,(R Z6783 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4011 u76 76) u106 106),Z6975,(R u65 Z62 65)⟩,⟨Z1060,(R (R Z4828 u76 76) u106 106),Z1060,Z1060⟩,⟨(R u7 Z1997 7),Z5291,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),Z5986,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4176 u20 20) u84 84) u117 117),(R (R (R Z7163 u40 40) u44 44) u104 104),(R u71 Z319 71)⟩,⟨(R u57 Z1244 57),(R Z4951 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2427,(R (R Z5399 u90 90) u117 117),Z2427,Z2427⟩,⟨(R u126 Z3293 126),Z6232,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z548,Z4419,(R Z7451 u28 28),Z548⟩,⟨(R u95 Z1603 95),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨Z2611,(R Z5634 u117 117),Z2611,Z2611⟩,⟨Z3545,(R (R (R Z6550 u28 28) u40 40) u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z4654,(R (R Z7755 u28 28) u44 44),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1797,(R (R Z5172 u20 20) u84 84),Z1797,Z1797⟩,⟨(R u126 Z2816 126),(R (R Z5775 u106 106) u117 117),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3780,Z6818,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4058 u90 90),(R (R (R Z7027 u40 40) u44 44) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1102 u30 30),(R (R Z4863 u76 76) u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5334 u90 90),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3102,Z6036,Z3102,Z3102⟩⟩,⟨⟨(R u7 Z336 7),Z4228,Z7203,(R u7 Z336 7)⟩,⟨(R u95 (R u91 Z1373 91) 95),(R Z5015 u106 106),(R u95 (R u91 Z1373 91) 95),(R u95 (R u91 Z1373 91) 95)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5521,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3341,Z6304,Z3341,Z3341⟩⟩,⟨⟨Z644,(R Z4498 u117 117),Z7510,Z644⟩,⟨Z1650,(R (R (R Z5117 u20 20) u84 84) u106 106),Z1650,Z1650⟩,⟨Z2652,(R Z5683 u117 117),Z2652,Z2652⟩,⟨Z3614,Z6672,Z3614,Z3614⟩⟩,⟨⟨(R Z805 u76 76),Z4729,(R (R Z7825 u40 40) u104 104),(R Z805 u76 76)⟩,⟨Z1853,(R (R Z5198 u90 90) u106 106),Z1853,Z1853⟩,⟨(R (R Z2875 u117 117) u120 120),(R (R Z5798 u107 107) u117 117),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,⟨Z3829,(R (R Z6864 u40 40) u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4116,Z7070,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R (R Z4904 u20 20) u84 84),Z1129,Z1129⟩,⟨Z2310,(R Z5362 u90 90),Z2310,Z2310⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6112,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4278 u90 90) u107 107),Z7271,(R u65 Z415 65)⟩,⟨(R (R Z1470 u30 30) u31 31),Z5040,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R Z2506 u104 104),(R Z5562 u117 117),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3425,(R Z6364 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z680,(R Z4564 u106 106),(R (R (R Z7592 u28 28) u40 40) u104 104),Z680⟩,⟨(R u65 Z1698 65),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 Z2677 56),(R Z5724 u107 107),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3675,(R Z6738 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z847 65),(R Z4749 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1897,(R Z5238 u107 107),Z1897,Z1897⟩,⟨(R u57 Z2941 57),(R Z5824 u117 117),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3875,Z6890,Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32129 ok32129)
