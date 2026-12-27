import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s24118 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105562176667712) (lf 155653) (lf 155653)) (node (lf 3288719403) (lf 128658296356966) (lf 3288719403) (lf 3288719403)) (node (lf 136904298930377) (lf 137997836664840) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211529) (lf 1044936278552674324) (lf 3211529) (lf 3211529))) (node (node (lf 13422895236) (lf 13690830872) (lf 13422895236) (lf 13422895236)) (node (lf 105016045559963) (lf 125351037141044) (lf 105016045559963) (lf 105016045559963)) (node (lf 1603336999258325028) (lf 1130494776270176282) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3350935) (lf 1071957877524906022) (lf 3350935) (lf 3350935))) (node (node (lf 85771907383428) (lf 102265050841116) (lf 85771907383428) (lf 85771907383428)) (node (lf 97926090784102505085681668) (lf 900825484228100160) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1957999) (lf 134701986136112) (lf 1957999) (lf 1957999)) (lf 3416479)) (node (node (lf 15235080355) (lf 128655075131446) (lf 15235080355) (lf 15235080355)) (node (lf 5302214727) (lf 1053965465221333076) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 6272631650169745866760) (lf 2039929) (lf 2039929)) (lf 1106006))) (node (node (node (lf 1204359) (lf 9060401236) (lf 1204359) (lf 1204359)) (node (lf 1573041) (lf 9371783753541599313964) (lf 1573041) (lf 1573041)) (node (lf 745501) (lf 1103478675124649996) (lf 745501) (lf 745501)) (node (lf 3162391) (lf 828759098526138390) (lf 3162391) (lf 3162391))) (node (node (lf 95118293049477) (lf 123151745187864) (lf 95118293049477) (lf 95118293049477)) (node (lf 69823350956091) (lf 1117021358502264884) (lf 69823350956091) (lf 69823350956091)) (node (lf 128108608643239) (lf 134702523777060) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162443) (lf 1044936280431722544) (lf 3162443) (lf 3162443))) (node (node (lf 13745439023113) (lf 837755298235498524) (lf 13745439023113) (lf 13745439023113)) (node (lf 98531217821735768226848774) (lf 9150639008433912496192) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 139654017630414) (lf 134705745166440) (lf 139654017630414) (lf 139654017630414)) (lf 105562176487448)) (node (node (lf 125355869642884) (lf 125357211287616) (lf 125355869642884) (lf 125355869642884)) (node (lf 123159128408264) (lf 1035951066443415638) (lf 123159128408264) (lf 123159128408264)) (node (lf 2056379) (lf 8560145008904202862600) (lf 2056379) (lf 2056379)) (lf 17046683659))) (node (node (node (lf 2483134469) (lf 136348770959446) (lf 2483134469) (lf 2483134469)) (node (lf 1499191) (lf 94564040491052) (lf 1499191) (lf 1499191)) (node (lf 105785658223678075989245982) (lf 1103478675661520916) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309863) (lf 8560262110191096102934) (lf 3309863) (lf 3309863))) (node (node (lf 81605370723245044590002182) (lf 1116998268757737496) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 139650796044470) (lf 1026920777310175286) (lf 139650796044470) (lf 139650796044470)) (node (lf 8121032805) (lf 134702523793446) (lf 8121032805) (lf 8121032805)) (node (lf 3440993) (lf 972885284000301124) (lf 3440993) (lf 3440993))) (node (node (lf 15944730714125) (lf 11543412780) (lf 15944730714125) (lf 15944730714125)) (node (lf 128106595131529) (lf 1053952271081750600) (lf 128106595131529) (lf 128106595131529)) (node (lf 2007219) (lf 1103512763743715396) (lf 2007219) (lf 2007219)) (lf 85770967089180)) (node (node (lf 90068884478223274941366282) (lf 126457528238156) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5973385237) (lf 1117021358502264922) (lf 5973385237) (lf 5973385237)) (node (lf 1720444884563509310) (lf 7453232280287582666764) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 1144008871808172043))) (node (node (node (lf 73735) (lf 1144039658134208523) (lf 73735) (lf 73735)) (node (lf 9076626847213796245654) (lf 102260219002932) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181475939) (lf 1103472078725873686) (lf 7181475939) (lf 7181475939)) (node (lf 3391797) (lf 792723699068698660) (lf 3391797) (lf 3391797))) (node (node (lf 10403111059) (lf 139646433132568) (lf 10403111059) (lf 10403111059)) (node (lf 1597507) (lf 9371981917422762115126) (lf 1597507) (lf 1597507)) (node (lf 1630363545429098538) (lf 134702523826218) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457393) (lf 8781695118660283990078) (lf 3457393) (lf 3457393))) (node (node (lf 6375858207) (lf 737332) (lf 6375858207) (lf 6375858207)) (node (lf 8634004080183119200394) (lf 1053954470105006156) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121147495) (lf 1130534363252768862) (lf 8121147495) (lf 8121147495)) (lf 425995)) (node (node (lf 1351106279510458380) (lf 17046683734) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 66526963769431) (lf 1103464381204840456) (lf 66526963769431) (lf 66526963769431)) (node (lf 17248821441) (lf 8191264172823892541452) (lf 17248821441) (lf 17248821441)) (lf 100064886947894)))) (node (node (node (node (lf 286731) (lf 109956800512011) (lf 286731) (lf 286731)) (node (lf 3154468903) (lf 139653681234026) (lf 3154468903) (lf 3154468903)) (node (lf 16644776136) (lf 1130522262853320712) (lf 16644776136) (lf 16644776136)) (node (lf 3178765) (lf 999880487445512212) (lf 3178765) (lf 3178765))) (node (node (lf 352267) (lf 15033171992) (lf 352267) (lf 352267)) (node (lf 9224227824150619963546) (lf 139646433132596) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 128108474179749) (lf 1130507970409906202) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473729) (lf 1044926379994955814) (lf 3473729) (lf 3473729))) (node (node (lf 10470203524) (lf 10469720092) (lf 10470203524) (lf 10470203524)) (node (lf 125907840344261) (lf 105559156752448) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523735143) (lf 1130522265537675312) (lf 8523735143) (lf 8523735143)) (lf 3473791)) (node (node (lf 29140078338083) (lf 12482936890) (lf 29140078338083) (lf 29140078338083)) (node (lf 7449731143) (lf 1144039658134208596) (lf 7449731143) (lf 7449731143)) (node (lf 206716307046488) (lf 7969759126551875895304) (lf 206716307046488) (lf 206716307046488)) (lf 15033491552))) (node (node (node (lf 1335435) (lf 125353386082388) (lf 1335435) (lf 1335435)) (node (lf 3557187619) (lf 900814489246040108) (lf 3557187619) (lf 3557187619)) (node (lf 696397) (lf 134699570216972) (lf 696397) (lf 696397)) (node (lf 3293463) (lf 101165136658454) (lf 3293463) (lf 3293463))) (node (node (lf 774704907278172292) (lf 100061329932312) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 96114251527134608856891438) (lf 8486340043499488362550) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 135805726941351) (lf 1103489671851704356) (lf 135805726941351) (lf 135805726941351)) (node (lf 3293515) (lf 882802288686039088) (lf 3293515) (lf 3293515))) (node (node (lf 1269787) (lf 918820091930968092) (lf 1269787) (lf 1269787)) (node (lf 57729259987013) (lf 109956934828104) (lf 57729259987013) (lf 57729259987013)) (node (lf 202317522337840) (lf 1103489673596534846) (lf 202317522337840) (lf 202317522337840)) (lf 112155286503435)) (node (node (lf 10847144912193109417990) (lf 139650862661696) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15034056904) (lf 1144039658134208598) (lf 15034056904) (lf 15034056904)) (node (lf 2105589) (lf 8191327221019652587528) (lf 2105589) (lf 2105589)) (lf 837764098019508268))) (node (node (node (lf 4630814725) (lf 123154631229530) (lf 4630814725) (lf 4630814725)) (node (lf 11437512780695877238806) (lf 1026915279752085548) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 139653010940110) (lf 1130507970007253012) (lf 139653010940110) (lf 139653010940110)) (node (lf 3244331) (lf 828753601236353050) (lf 3244331) (lf 3244331))) (node (node (lf 1140957193) (lf 1144024264971190296) (lf 1140957193) (lf 1140957193)) (node (lf 21475369008) (lf 100061598629942) (lf 21475369008) (lf 21475369008)) (node (lf 136904835916005) (lf 134701315047462) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457381) (lf 130854232637510) (lf 3457381) (lf 3457381))) (node (node (lf 10537361549) (lf 125355869110316) (lf 10537361549) (lf 10537361549)) (node (lf 128107668906121) (lf 9150611991234194735176) (lf 128107668906121) (lf 128107668906121)) (node (lf 2023603) (lf 134705073340486) (lf 2023603) (lf 2023603)) (lf 918820090991050763)) (node (node (lf 129205167022243) (lf 737364) (lf 129205167022243) (lf 129205167022243)) (node (lf 52232775721031) (lf 9371972933313251541088) (lf 52232775721031) (lf 52232775721031)) (node (lf 140204310257855) (lf 8560054939110678544396) (lf 140204310257855) (lf 140204310257855)) (lf 109960223064116))) (node (node (node (lf 1122439) (lf 10469212184) (lf 1122439) (lf 1122439)) (node (lf 12886417590) (lf 1008911876090232884) (lf 12886417590) (lf 12886417590)) (node (lf 15772459235) (lf 1130500273559961622) (lf 15772459235) (lf 15772459235)) (node (lf 3359031) (lf 855774093852000292) (lf 3359031) (lf 3359031))) (node (node (lf 7748434236364146507923) (lf 128649974693912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5033746499) (lf 864793389076840506) (lf 5033746499) (lf 5033746499)) (node (lf 131407411765419) (lf 134701583482922) (lf 131407411765419) (lf 131407411765419)) (node (lf 3391859) (lf 7969903274725300846660) (lf 3391859) (lf 3391859))) (node (node (lf 15033958556) (lf 15704342580) (lf 15033958556) (lf 15033958556)) (node (lf 1679437) (lf 123151745466452) (lf 1679437) (lf 1679437)) (node (lf 8523800663) (lf 6493884492663606050824) (lf 8523800663) (lf 8523800663)) (lf 12214951990)) (node (node (lf 97318390292621) (lf 15704342618) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426882073) (lf 1103473177297993736) (lf 66526426882073) (lf 66526426882073)) (node (lf 3219847) (lf 828744804740546580) (lf 3219847) (lf 3219847)) (lf 1026920777309929483)))) (node (node (node (node (lf 548899) (lf 1117002667811340360) (lf 548899) (lf 548899)) (node (lf 7449468967) (lf 1008900880973856812) (lf 7449468967) (lf 7449468967)) (node (lf 6107586635) (lf 1130531058946473992) (lf 6107586635) (lf 6107586635)) (node (lf 3211535) (lf 6493992586751244533782) (lf 3211535) (lf 3211535))) (node (node (lf 1400971) (lf 17046683672) (lf 1400971) (lf 1400971)) (node (lf 12685107373) (lf 125351037190196) (lf 12685107373) (lf 12685107373)) (node (lf 9003074083391570215076) (lf 1130525562596212762) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195205) (lf 7969786166841337839658) (lf 3195205) (lf 3195205))) (node (node (lf 84023517438318590189256710) (lf 136349911810076) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 918844288368394372) (lf 1008911876090413120) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 140203773485287) (lf 1130534360165761072) (lf 140203773485287) (lf 140203773485287)) (lf 85771235328024)) (node (node (lf 10773348923200854310916) (lf 128655343566906) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1958095) (lf 1144042956669141076) (lf 1958095) (lf 1958095)) (node (lf 136904835801273) (lf 7969786148149640167432) (lf 136904835801273) (lf 136904835801273)) (lf 15435874315))) (node (node (node (lf 1597603) (lf 136348770959444) (lf 1597603) (lf 1597603)) (node (lf 12282388643) (lf 94563772039212) (lf 12282388643) (lf 12282388643)) (node (lf 53332690034775) (lf 1103509461450686476) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244315) (lf 855766397270605846) (lf 3244315) (lf 3244315))) (node (node (lf 139275) (lf 1116992771199516696) (lf 139275) (lf 139275)) (node (lf 106115691405495) (lf 900819986669961270) (lf 106115691405495) (lf 106115691405495)) (node (lf 1108013067185963174) (lf 1103500666968145956) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3359063) (lf 1044931877553094704) (lf 3359063) (lf 3359063))) (node (node (lf 85232590957989897477251082) (lf 1116978477548601372) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 57729259986953) (lf 1053952271081701448) (lf 57729259986953) (lf 57729259986953)) (node (lf 974899) (lf 1130514569895690302) (lf 974899) (lf 974899)) (lf 9060401176)) (node (node (lf 126455045701766) (lf 125357748158536) (lf 126455045701766) (lf 126455045701766)) (node (lf 5839151171) (lf 1035951066443415642) (lf 5839151171) (lf 5839151171)) (node (lf 2007229) (lf 6493929530858903093260) (lf 2007229) (lf 2007229)) (lf 94563637493771))) (node (node (node (lf 13221568645) (lf 136347495645195) (lf 13221568645) (lf 13221568645)) (node (lf 105015777091735) (lf 1144008871808548908) (lf 105015777091735) (lf 105015777091735)) (node (lf 193520556818520) (lf 1130514567077117972) (lf 193520556818520) (lf 193520556818520)) (node (lf 3391789) (lf 882790194058133530) (lf 3391789) (lf 3391789))) (node (node (lf 1543675923) (lf 1117004865827602456) (lf 1543675923) (lf 1543675923)) (node (lf 12953575601) (lf 1008906378532306998) (lf 12953575601) (lf 12953575601)) (node (lf 1117020816129425608) (lf 1130522264866586662) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359083) (lf 1071975470918910040) (lf 3359083) (lf 3359083))) (node (node (lf 12684861589) (lf 139649520484396) (lf 12684861589) (lf 12684861589)) (node (lf 58829979639883) (lf 1026932871938080844) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859795) (lf 138004682096710) (lf 1859795) (lf 1859795)) (lf 85767946993675)) (node (node (lf 8633913990596238000266) (lf 15704342612) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 52232641372183) (lf 9372063007504822370404) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445881521099733975230) (lf 1044936278015803404) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 9060401204))) (node (node (node (lf 9739988966106397196292) (lf 85767678558232) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 136352328261814) (lf 109957203165236) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504007331) (lf 134700241305622) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 792724798580326438) (lf 3391803) (lf 3391803))) (node (node (lf 29139004497941) (lf 136347495645208) (lf 29139004497941) (lf 29139004497941)) (node (lf 14161633475) (lf 102260621885498) (lf 14161633475) (lf 14161633475)) (node (lf 9224435015574619766954) (lf 1130525563669954602) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3375481) (lf 1044946171204288582) (lf 3375481) (lf 3375481))) (node (node (lf 2885984291) (lf 105565330604086) (lf 2885984291) (lf 2885984291)) (node (lf 15906480331) (lf 139646433149012) (lf 15906480331) (lf 15906480331)) (node (lf 7986667575) (lf 666607516339306504) (lf 7986667575) (lf 7986667575)) (lf 12886007872)) (node (node (lf 97318390243469) (lf 126458870415456) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526426865737) (lf 1130500272620437512) (lf 66526426865737) (lf 66526426865737)) (node (lf 3285391) (lf 828753600833699860) (lf 3285391) (lf 3285391)) (lf 102263910203450)))) (node (node (node (node (lf 1204357) (lf 112159514902604) (lf 1204357) (lf 1204357)) (node (lf 11215908654132681342992) (lf 8264961094718503436332) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12765570287405265141786) (lf 1130488178260787212) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326223) (lf 747680006213517334) (lf 3326223) (lf 3326223))) (node (node (lf 80999653353768227677749252) (lf 1116987273641295896) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12684992669) (lf 139646433181748) (lf 12684992669) (lf 12684992669)) (node (lf 61029942616103) (lf 1103475378200330276) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227975) (lf 972870983906541610) (lf 3227975) (lf 3227975))) (node (node (lf 100065692762246) (lf 9150359765465805717532) (lf 100065692762246) (lf 100065692762246)) (node (lf 56630687899719) (lf 1053947873035239488) (lf 56630687899719) (lf 56630687899719)) (node (lf 1144045712696983758) (lf 134703731900490) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 9060122648)) (node (node (lf 125355869642914) (lf 12885590080) (lf 125355869642914) (lf 125355869642914)) (node (lf 13893214409) (lf 126450683035734) (lf 13893214409) (lf 13893214409)) (node (lf 9187586568371679461560) (lf 101164197134344) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 16644104312))) (node (node (node (lf 1409359877) (lf 126450683002891) (lf 1409359877) (lf 1409359877)) (node (lf 169328347856932) (lf 1035922479140995116) (lf 169328347856932) (lf 169328347856932)) (node (lf 69825364451415) (lf 1103472078591655956) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227941) (lf 7969876227838769135638) (lf 3227941) (lf 3227941))) (node (node (lf 647179) (lf 105558753935384) (lf 647179) (lf 647179)) (node (lf 105565935583414) (lf 9371864823832450269238) (lf 105565935583414) (lf 105565935583414)) (node (lf 7047274597) (lf 1130534359360454692) (lf 7047274597) (lf 7047274597)) (node (lf 3391835) (lf 972881985465417790) (lf 3391835) (lf 3391835))) (node (node (lf 102265051635850) (lf 100067101294636) (lf 102265051635850) (lf 102265051635850)) (node (lf 14564270277) (lf 1053952271081717832) (lf 14564270277) (lf 14564270277)) (node (lf 1666396739890462770) (lf 134703328313412) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 128649974185995)) (node (node (lf 1400875) (lf 13690912844) (lf 1400875) (lf 1400875)) (node (lf 48933972369429) (lf 1053967664244621402) (lf 48933972369429) (lf 48933972369429)) (node (lf 69826975096895) (lf 7969732107153134878732) (lf 69826975096895) (lf 69826975096895)) (lf 1026915279751708683))) (node (node (node (lf 11074183301) (lf 1053965465221333003) (lf 11074183301) (lf 11074183301)) (node (lf 105015642742935) (lf 100061195714612) (lf 105015642742935) (lf 105015642742935)) (node (lf 17248821465) (lf 1103509461987557396) (lf 17248821465) (lf 17248821465)) (node (lf 3178801) (lf 765702101304426532) (lf 3178801) (lf 3178801))) (node (node (lf 10134659219) (lf 123151745450008) (lf 10134659219) (lf 10134659219)) (node (lf 12953526449) (lf 1116992771199811638) (lf 12953526449) (lf 12953526449)) (node (lf 136355080077512) (lf 1130531060959739942) (lf 136355080077512) (lf 136355080077512)) (node (lf 3285391) (lf 972881979022819390) (lf 3285391) (lf 3285391))) (node (node (lf 4228112411) (lf 13422362676) (lf 4228112411) (lf 4228112411)) (node (lf 99740291233317385788735498) (lf 1144026463994544204) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040053) (lf 1103503968992739416) (lf 2040053) (lf 2040053)) (lf 1116978478823964700)) (node (node (lf 26941055131661) (lf 15033172054) (lf 26941055131661) (lf 26941055131661)) (node (lf 53332287348821) (lf 1103458883646619656) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249067233) (lf 972854491232124940) (lf 17249067233) (lf 17249067233)) (lf 139646432870411))) (node (node (node (lf 9195012228) (lf 11543085080) (lf 9195012228) (lf 9195012228)) (node (lf 1414164371814629418) (lf 1144026463994478644) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 57731139018789) (lf 1130525562327777302) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162431) (lf 909828290939273254) (lf 3162431) (lf 3162431))) (node (node (lf 46732801122309) (lf 1144039658134208536) (lf 46732801122309) (lf 46732801122309)) (node (lf 46734412161093) (lf 1053944574500356154) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676941) (lf 138001058758704) (lf 15906676941) (lf 15906676941)) (node (lf 3473785) (lf 8781695132953935151192) (lf 3473785) (lf 3473785))) (node (node (lf 12013838499) (lf 12214550582) (lf 12013838499) (lf 12013838499)) (node (lf 13758931085) (lf 128649974726740) (lf 13758931085) (lf 13758931085)) (node (lf 17114783975) (lf 7010438362724686807048) (lf 17114783975) (lf 17114783975)) (lf 13422911560)) (node (node (lf 8707655931444491223180) (lf 126459138850916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526963769369) (lf 1130507969201946632) (lf 66526963769369) (lf 66526963769369)) (node (lf 3449251) (lf 792714902975676436) (lf 3449251) (lf 3449251)) (lf 1026922976333217803))))) (node (node (node (node (node (lf 286725) (lf 1026926274868150283) (lf 286725) (lf 286725)) (node (lf 3288719399) (lf 136354877866086) (lf 3288719399) (lf 3288719399)) (node (lf 136354476007624) (lf 1103492968507588616) (lf 136354476007624) (lf 136354476007624)) (node (lf 3227913) (lf 7969849205141493235732) (lf 3227913) (lf 3227913))) (node (node (lf 1138699) (lf 688152) (lf 1138699) (lf 1138699)) (node (lf 105015911211163) (lf 126450682986548) (lf 105015911211163) (lf 105015911211163)) (node (lf 1603338648727093284) (lf 1130496975293464602) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3375425) (lf 882796791127900198) (lf 3375425) (lf 3375425))) (node (node (lf 85771907383428) (lf 105563585773596) (lf 85771907383428) (lf 85771907383428)) (node (lf 97926681115941660810297348) (lf 918839882737614912) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449960551) (lf 138000521019440) (lf 7449960551) (lf 7449960551)) (lf 3359103)) (node (node (lf 12013887651) (lf 139650191573046) (lf 12013887651) (lf 12013887651)) (node (lf 6375989323) (lf 1117015860944044116) (lf 6375989323) (lf 6375989323)) (node (lf 1693419988264484952) (lf 6493992579054663139336) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 704523))) (node (node (node (lf 1335431) (lf 9328836692) (lf 1335431) (lf 1335431)) (node (lf 1466419) (lf 864785692092792876) (lf 1466419) (lf 1466419)) (node (lf 794709) (lf 1130500272888872972) (lf 794709) (lf 794709)) (node (lf 3211543) (lf 792716002487304214) (lf 3211543) (lf 3211543))) (node (node (lf 112710479093893) (lf 125351036878872) (lf 112710479093893) (lf 112710479093893)) (node (lf 69823350956087) (lf 7379535399074901999670) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407277777063) (lf 138001058660388) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195211) (lf 1071957878195994672) (lf 3195211) (lf 3195211))) (node (node (lf 48929945346069) (lf 837755298638151708) (lf 48929945346069) (lf 48929945346069)) (node (lf 98531217821735768159698950) (lf 918844280784126024) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1144045712696983758) (lf 138004280049768) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 105557411430411)) (node (node (lf 1368103) (lf 126456722931776) (lf 1368103) (lf 1368103)) (node (lf 13826097352) (lf 1117015860944044118) (lf 13826097352) (lf 13826097352)) (node (lf 2105595) (lf 972852292208869384) (lf 2105595) (lf 2105595)) (lf 17046790270))) (node (node (node (lf 4630618117) (lf 139647037456470) (lf 4630618117) (lf 4630618117)) (node (lf 34638307581975) (lf 1008900880974135340) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202833862863) (lf 1130500273425743892) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326247) (lf 8781623039076013375510) (lf 3326247) (lf 3326247))) (node (node (lf 1695883) (lf 109956800512024) (lf 1695883) (lf 1695883)) (node (lf 1581121) (lf 1053942375477051446) (lf 1581121) (lf 1581121)) (node (lf 7047258185) (lf 138001058676774) (lf 7047258185) (lf 7047258185)) (node (lf 3375461) (lf 118759604551750) (lf 3375461) (lf 3375461))) (node (node (lf 1946378253) (lf 11543429164) (lf 1946378253) (lf 1946378253)) (node (lf 15638143177) (lf 1144024264971337800) (lf 15638143177) (lf 15638143177)) (node (lf 2056439) (lf 1130534361507938372) (lf 2056439) (lf 2056439)) (lf 85771235524636)) (node (node (lf 90068884532267569981440010) (lf 128656551526476) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933972254741) (lf 1144042956669141082) (lf 48933972254741) (lf 48933972254741)) (node (lf 1720444884026638398) (lf 828755799320117260) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 1144008872681259052))) (node (node (node (lf 188423) (lf 1144040758250029158) (lf 188423) (lf 188423)) (node (lf 9076653869361651826838) (lf 1116994970222805044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181492323) (lf 1130493676490096662) (lf 7181492323) (lf 7181492323)) (node (lf 3424565) (lf 7969786163542802956324) (lf 3424565) (lf 3424565))) (node (node (lf 12013723795) (lf 6040502296) (lf 12013723795) (lf 12013723795)) (node (lf 4765294659) (lf 9150639002936354357302) (lf 4765294659) (lf 4765294659)) (node (lf 1630363545428901930) (lf 138001058709546) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3482023) (lf 972885277557702724) (lf 3482023) (lf 3482023))) (node (node (lf 15101075613) (lf 15033172020) (lf 15101075613) (lf 15101075613)) (node (lf 1053955576194228362) (lf 1117004865827717196) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 8121147479) (lf 1103512766159634536) (lf 8121147479) (lf 8121147479)) (lf 1138740)) (node (node (lf 1351104630041640972) (lf 15033172058) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 53332287348761) (lf 1130485978969063432) (lf 53332287348761) (lf 53332287348761)) (node (lf 1157564758855778496) (lf 8781559983183671934988) (lf 1157564758855778496) (lf 1157564758855778496)) (lf 100064618528822)))) (node (node (node (node (lf 548875) (lf 109960223178824) (lf 548875) (lf 548875)) (node (lf 4228243499) (lf 139654620758136) (lf 4228243499) (lf 4228243499)) (node (lf 136354476007624) (lf 1103503963624030216) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195149) (lf 8191327227616722354196) (lf 3195149) (lf 3195149))) (node (node (lf 614411) (lf 15301640216) (lf 614411) (lf 614411)) (node (lf 9224218816401005428890) (lf 6040502324) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9003074085041039229124) (lf 1130511268944838682) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522881) (lf 8560262118987189125158) (lf 3522881) (lf 3522881))) (node (node (lf 1237015) (lf 125354795368476) (lf 1237015) (lf 1237015)) (node (lf 125907571875973) (lf 1053947873035190336) (lf 125907571875973) (lf 125907571875973)) (node (lf 8523735087) (lf 1130525564072607792) (lf 8523735087) (lf 8523735087)) (lf 3539327)) (node (node (lf 55528894275619) (lf 12482986042) (lf 55528894275619) (lf 55528894275619)) (node (lf 7449862223) (lf 1053968763756265556) (lf 7449862223) (lf 7449862223)) (node (lf 136905775456441) (lf 828759097586614280) (lf 136905775456441) (lf 136905775456441)) (lf 15301927012))) (node (node (node (lf 1597579) (lf 125351037141003) (lf 1597579) (lf 1597579)) (node (lf 3557187603) (lf 900814489514475564) (lf 3557187603) (lf 3557187603)) (node (lf 696349) (lf 137998105100300) (lf 696349) (lf 696349)) (node (lf 3326231) (lf 972878684648833046) (lf 3326231) (lf 3326231))) (node (node (lf 918820095354028164) (lf 100061598367768) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 96114251527134608856825886) (lf 864791189650931766) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1108016365787996386) (lf 134701180829732) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3277139) (lf 7969876242132420296752) (lf 3277139) (lf 3277139))) (node (node (lf 50031738724379) (lf 85767679016988) (lf 50031738724379) (lf 50031738724379)) (node (lf 40136939708425) (lf 109957203263560) (lf 40136939708425) (lf 40136939708425)) (node (lf 24696963120) (lf 1130511271360757822) (lf 24696963120) (lf 24696963120)) (lf 9060384792)) (node (node (lf 88859811120685952352403462) (lf 112163608428616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5839167571) (lf 1144040757645852758) (lf 5839167571) (lf 5839167571)) (node (lf 2105581) (lf 8560262102494514708488) (lf 2105581) (lf 2105581)) (lf 864785695783780396))) (node (node (node (lf 9463472261) (lf 125351037190155) (lf 9463472261) (lf 9463472261)) (node (lf 105015777091763) (lf 1035922479141044268) (lf 105015777091763) (lf 105015777091763)) (node (lf 139653010940110) (lf 1103489670777962516) (lf 139653010940110) (lf 139653010940110)) (node (lf 3260715) (lf 7453250302382673575962) (lf 3260715) (lf 3260715))) (node (node (lf 3288473613) (lf 112155823800344) (lf 3288473613) (lf 3288473613)) (node (lf 12953575613) (lf 1008906378532274230) (lf 12953575613) (lf 12953575613)) (node (lf 128108608659657) (lf 137999849930790) (lf 128108608659657) (lf 128108608659657)) (node (lf 3539301) (lf 1044946176573243466) (lf 3539301) (lf 3539301))) (node (node (lf 12684861595) (lf 126455380754476) (lf 12684861595) (lf 12684861595)) (node (lf 1044953874296242312) (lf 9150620998433449492552) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 2056419) (lf 138003608223814) (lf 2056419) (lf 2056419)) (lf 85770967351324)) (node (node (lf 837764100167843978) (lf 15033172052) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 52232775720983) (lf 9371981940512506298464) (lf 52232775720983) (lf 52232775720983)) (node (lf 140203773386943) (lf 792710504929165324) (lf 140203773386943) (lf 140203773386943)) (lf 9060384820))) (node (node (node (lf 1237127) (lf 837755296490422296) (lf 1237127) (lf 1237127)) (node (lf 136352328261814) (lf 1026926274868150324) (lf 136352328261814) (lf 136352328261814)) (node (lf 15369789635) (lf 138001058545686) (lf 15369789635) (lf 15369789635)) (node (lf 3408183) (lf 8560289139485441769508) (lf 3408183) (lf 3408183))) (node (node (lf 1220629) (lf 136347495612440) (lf 1220629) (lf 1220629)) (node (lf 13624713411) (lf 918836584202731578) (lf 13624713411) (lf 13624713411)) (node (lf 9224444023324234498250) (lf 138000118366250) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3424627) (lf 8191327254005001420868) (lf 3424627) (lf 3424627))) (node (node (lf 1835200) (lf 16643981364) (lf 1835200) (lf 1835200)) (node (lf 5167996997) (lf 125351037157460) (lf 5167996997) (lf 5167996997)) (node (lf 8523800631) (lf 828743704423596040) (lf 8523800631) (lf 8523800631)) (lf 12482723847)) (node (node (lf 103915460059301) (lf 16643981402) (lf 103915460059301) (lf 103915460059301)) (node (lf 53332287332425) (lf 1130494775062216712) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227907) (lf 7010438369321756573716) (lf 3227907) (lf 3227907)) (lf 918836583665713163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112155823800331) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449600047) (lf 1116987273641361452) (lf 7449600047) (lf 7449600047)) (node (lf 6107586587) (lf 1103512759717183496) (lf 6107586587) (lf 6107586587)) (node (lf 3244303) (lf 738672806958759958) (lf 3244303) (lf 3244303))) (node (node (lf 1663115) (lf 900814488306286616) (lf 1663115) (lf 1663115)) (node (lf 12685107357) (lf 126450683035700) (lf 12685107357) (lf 12685107357)) (node (lf 9003074085041038983332) (lf 1130534358689366042) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342661) (lf 8560081977201117233194) (lf 3342661) (lf 3342661))) (node (node (lf 84023517546404981246148614) (lf 139648446742556) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1026930679425286276) (lf 1116998268757917760) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407411994831) (lf 134703329247300) (lf 131407411994831) (lf 131407411994831)) (lf 1105944)) (node (node (lf 125905692565667) (lf 139650460008506) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966972619) (lf 1144050653250650196) (lf 14966972619) (lf 14966972619)) (node (lf 9445854497302812360920) (lf 8560081958509419560968) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 15704580202))) (node (node (node (lf 7158066364012550996100) (lf 139646433132555) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282388627) (lf 94564040474668) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701915) (lf 1130534357749841932) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277083) (lf 7969849206241004863510) (lf 3277083) (lf 3277083))) (node (node (lf 253969) (lf 102260219002904) (lf 253969) (lf 253969)) (node (lf 140200686117051) (lf 900819987072614454) (lf 140200686117051) (lf 140200686117051)) (node (lf 1108016365787996326) (lf 1103503965503078436) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3408215) (lf 8781623053369664536624) (lf 3408215) (lf 3408215))) (node (node (lf 85232590957989897410068490) (lf 85767947468828) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 48933166948361) (lf 1144024264971288648) (lf 48933166948361) (lf 48933166948361)) (node (lf 811091) (lf 1130525565012131902) (lf 811091) (lf 811091)) (lf 125353386082328)) (node (node (lf 1035927981061849222) (lf 126457259802696) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5839151123) (lf 1053965465221333082) (lf 5839151123) (lf 5839151123)) (node (lf 1941693) (lf 675616914617319436) (lf 1941693) (lf 1941693)) (lf 94567060389932))) (node (node (node (lf 10000375941) (lf 139647037456474) (lf 10000375941) (lf 10000375941)) (node (lf 101717107859607) (lf 9371954890327439704108) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321433) (lf 1103500665894404116) (lf 15101321433) (lf 15101321433)) (node (lf 3440941) (lf 972862187813519386) (lf 3440941) (lf 3440941))) (node (node (lf 1812111379) (lf 1144026463994478616) (lf 1812111379) (lf 1812111379)) (node (lf 17248559295) (lf 1026920777310224438) (lf 17248559295) (lf 17248559295)) (node (lf 136355080093924) (lf 1103503965637296166) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391851) (lf 1071978769453793374) (lf 3391851) (lf 3391851))) (node (node (lf 12684861581) (lf 12214255668) (lf 12684861581) (lf 12684861581)) (node (lf 58829979607107) (lf 1035940071327039564) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859763) (lf 1130525565817438282) (lf 1859763) (lf 1859763)) (lf 85771235835932)) (node (node (lf 1053944578863022218) (lf 16643981396) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 103367511432038939215151174) (lf 9150639029324633423974) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445881521099197104318) (lf 7453340366678639755276) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 6040223755))) (node (node (node (lf 79791760533807327459983364) (lf 1026906483658555416) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16644571321) (lf 112155823800372) (lf 16644571321) (lf 16644571321)) (node (lf 15772442819) (lf 137998776188950) (lf 15772442819) (lf 15772442819)) (node (lf 3440955) (lf 855785095410728998) (lf 3440955) (lf 3440955))) (node (node (lf 46731190542357) (lf 139646433181720) (lf 46731190542357) (lf 46731190542357)) (node (lf 15235375299) (lf 1144016568389910586) (lf 15235375299) (lf 15235375299)) (node (lf 15906726117) (lf 1103509463463952426) (lf 15906726117) (lf 15906726117)) (node (lf 3408249) (lf 999917870841004102) (lf 3408249) (lf 3408249))) (node (node (lf 2886000675) (lf 112162400469046) (lf 2886000675) (lf 2886000675)) (node (lf 13758980237) (lf 123151745499220) (lf 13758980237) (lf 13758980237)) (node (lf 17114800375) (lf 7969660047360073564168) (lf 17114800375) (lf 17114800375)) (lf 12885426187)) (node (node (lf 130304007577741) (lf 128657893703776) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972287513) (lf 134702523547656) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293443) (lf 747678906701889556) (lf 3293443) (lf 3293443)) (lf 102263641817146)))) (node (node (node (node (lf 1335429) (lf 1026932871938015243) (lf 1335429) (lf 1335429)) (node (lf 12886352044) (lf 837764094328520748) (lf 12886352044) (lf 12886352044)) (node (lf 794715) (lf 1130493675819008012) (lf 794715) (lf 794715)) (node (lf 3178773) (lf 8560036930209727168534) (lf 3178773) (lf 3178773))) (node (node (lf 81000833945388945089052676) (lf 102258474123288) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1564735) (lf 1144037459110920244) (lf 1564735) (lf 1564735)) (node (lf 57731273252903) (lf 1130496975964553252) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260743) (lf 882806693846089776) (lf 3260743) (lf 3260743))) (node (node (lf 10134634630) (lf 1026906483658752028) (lf 10134634630) (lf 10134634630)) (node (lf 98530627489893313900199942) (lf 1116998268757950528) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139654017663206) (lf 138002266783818) (lf 139654017663206) (lf 139654017663206)) (lf 9328558104)) (node (node (lf 1026915284114751620) (lf 12885606464) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15101190349) (lf 136347495645270) (lf 15101190349) (lf 15101190349)) (node (lf 9445854496202495295672) (lf 972878683709308936) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 16643981323))) (node (node (node (lf 2483101701) (lf 128651921014870) (lf 2483101701) (lf 2483101701)) (node (lf 169328347856916) (lf 1053936877918912556) (lf 169328347856916) (lf 169328347856916)) (node (lf 69825364451407) (lf 1103473178103300116) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162407) (lf 972859988790263830) (lf 3162407) (lf 3162407))) (node (node (lf 385055) (lf 105558888153112) (lf 385055) (lf 385055)) (node (lf 1144019871287689398) (lf 100061330178102) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 66527500755045) (lf 1130496976098770982) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277151) (lf 999903583229689918) (lf 3277151) (lf 3277151))) (node (node (lf 837755303000948874) (lf 102266124582956) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 15638012101) (lf 1117002666804428872) (lf 15638012101) (lf 15638012101)) (node (lf 2023669) (lf 1103500669115629636) (lf 2023669) (lf 2023669)) (lf 139647037456408)) (node (node (lf 58826892337187) (lf 13690945612) (lf 58826892337187) (lf 58826892337187)) (node (lf 5704933445) (lf 1144039658134208602) (lf 5704933445) (lf 5704933445)) (node (lf 69826438225983) (lf 8560027917512914272268) (lf 69826438225983) (lf 69826438225983)) (lf 1053936877918584843))) (node (node (node (lf 13221666949) (lf 1053965467436007520) (lf 13221666949) (lf 13221666949)) (node (lf 7010591510958326464662) (lf 100061329932340) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2105569) (lf 1130531059751780372) (lf 2105569) (lf 2105569)) (node (lf 3211569) (lf 7969759141945038684196) (lf 3211569) (lf 3211569))) (node (node (lf 10403094675) (lf 125351037141016) (lf 10403094675) (lf 10403094675)) (node (lf 17248559289) (lf 1144014369366687798) (lf 17248559289) (lf 17248559289)) (node (lf 1925227) (lf 1103512761730449446) (lf 1925227) (lf 1925227)) (node (lf 3375473) (lf 999903577189695550) (lf 3375473) (lf 3375473))) (node (node (lf 6375596059) (lf 13690830900) (lf 6375596059) (lf 6375596059)) (node (lf 129206509478091) (lf 112156226535500) (lf 129206509478091) (lf 129206509478091)) (node (lf 2007269) (lf 1103509466550960216) (lf 2007269) (lf 2007269)) (lf 1144000075715018763)) (node (node (lf 24741897609229) (lf 15301640278) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106603593) (lf 1130480481410842632) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249067201) (lf 999876089399001100) (lf 17249067201) (lf 17249067201)) (lf 837769590141796363))) (node (node (node (lf 109960357789828) (lf 426008) (lf 109960357789828) (lf 109960357789828)) (node (lf 1414164371814629402) (lf 5772050484) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1603338648727339076) (lf 1103509462121775126) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3244351) (lf 972878685722574886) (lf 3244351) (lf 3244351))) (node (node (lf 83417800140907063963435012) (lf 94568469331996) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 55530505183301) (lf 1144016568389943354) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676909) (lf 1130507971886301232) (lf 15906676909) (lf 15906676909)) (node (lf 3539321) (lf 8781695136252470034526) (lf 3539321) (lf 3539321))) (node (node (lf 15235063971) (lf 123157516910646) (lf 15235063971) (lf 15235063971)) (node (lf 15906480269) (lf 136347495645268) (lf 15906480269) (lf 15906480269)) (node (lf 17114783927) (lf 675614715594063880) (lf 17114783927) (lf 17114783927)) (lf 13691314252)) (node (node (lf 8707709976289488486540) (lf 128658162139236) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526426767385) (lf 1103489669972656136) (lf 66526426767385) (lf 66526426767385)) (node (lf 3482023) (lf 7969786154746709934100) (lf 3482023) (lf 3482023)) (lf 1053944574500093963))))) (node (node (node (node (node (lf 548869) (lf 918844280247222283) (lf 548869) (lf 548869)) (node (lf 4228259887) (lf 139653412798566) (lf 4228259887) (lf 4228259887)) (node (lf 15034163400) (lf 1130514566271811592) (lf 15034163400) (lf 15034163400)) (node (lf 3293449) (lf 7969876226739257507860) (lf 3293449) (lf 3293449))) (node (node (lf 106507) (lf 704536) (lf 106507) (lf 106507)) (node (lf 9224227824150620029098) (lf 128649974677556) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 128108474425541) (lf 1130500273828397082) (lf 128108474425541) (lf 128108474425541)) (node (lf 3408193) (lf 7969876236634862157862) (lf 3408193) (lf 3408193))) (node (node (lf 10470203538) (lf 10469670940) (lf 10470203538) (lf 10470203538)) (node (lf 125907571876035) (lf 918839883140268096) (lf 125907571876035) (lf 125907571876035)) (node (lf 8523735147) (lf 1130514568956166192) (lf 8523735147) (lf 8523735147)) (lf 3383707)) (node (node (lf 15235113123) (lf 105565599039546) (lf 15235113123) (lf 15235113123)) (node (lf 7449731147) (lf 1035953265466703956) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161192) (lf 828753600028393480) (lf 206716307161192) (lf 206716307161192)) (lf 1138774))) (node (node (node (lf 1597575) (lf 6040485899) (lf 1597575) (lf 1597575)) (node (lf 3691421747) (lf 864785692495446060) (lf 3691421747) (lf 3691421747)) (node (lf 794701) (lf 138001058463756) (lf 794701) (lf 794701)) (node (lf 3227927) (lf 7969786155846221561878) (lf 3227927) (lf 3227927))) (node (node (lf 112711552835717) (lf 136347495333912) (lf 112711552835717) (lf 112711552835717)) (node (lf 69823216705591) (lf 837769591886659638) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805324288167) (lf 1103486373316771876) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244363) (lf 855780690921766960) (lf 3244363) (lf 3244363))) (node (node (lf 48929945346057) (lf 864776895999770652) (lf 48929945346057) (lf 48929945346057)) (node (lf 1646665) (lf 918844281186779208) (lf 1646665) (lf 1646665)) (node (lf 7449944113) (lf 134706147819630) (lf 7449944113) (lf 7449944113)) (lf 109960223064088)) (node (node (lf 10846928735012479320070) (lf 128655746220096) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15034073292) (lf 1144037459110920278) (lf 15034073292) (lf 15034073292)) (node (lf 2056429) (lf 999873890375745544) (lf 2056429) (lf 2056429)) (lf 837764092583575559))) (node (node (node (lf 2483200005) (lf 139646433148939) (lf 2483200005) (lf 2483200005)) (node (lf 11437512784544503578662) (lf 1116987273641639980) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15034212558) (lf 134702523645972) (lf 15034212558) (lf 15034212558)) (node (lf 3162411) (lf 8781695096670051434518) (lf 3162411) (lf 3162411))) (node (node (lf 1695879) (lf 109956934729752) (lf 1695879) (lf 1695879)) (node (lf 175926223028272) (lf 1116992771199762486) (lf 175926223028272) (lf 175926223028272)) (node (lf 66527500738633) (lf 1130507971215212582) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391845) (lf 122058139484230) (lf 3391845) (lf 3391845))) (node (node (lf 1946329101) (lf 11543461932) (lf 1946329101) (lf 1946329101)) (node (lf 14564270217) (lf 9150593976835685220424) (lf 14564270217) (lf 14564270217)) (node (lf 2023651) (lf 138002265882694) (lf 2023651) (lf 2023651)) (lf 819740903416971292)) (node (node (lf 129204227498147) (lf 136353133035596) (lf 129204227498147) (lf 129204227498147)) (node (lf 5704818709) (lf 1144050653250650202) (lf 5704818709) (lf 5704818709)) (node (lf 141304358887615) (lf 7453250294686092181516) (lf 141304358887615) (lf 141304358887615)) (lf 100059182432267))) (node (node (node (lf 319495) (lf 1144040757645852683) (lf 319495) (lf 319495)) (node (lf 9076653868811560468630) (lf 105558753935412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181459523) (lf 1130494776001740822) (lf 7181459523) (lf 7181459523)) (node (lf 3473717) (lf 8560081973902582349860) (lf 3473717) (lf 3473717))) (node (node (lf 14161207443) (lf 123151745466392) (lf 14161207443) (lf 14161207443)) (node (lf 5033730115) (lf 7527136375461634375738) (lf 5033730115) (lf 5033730115)) (node (lf 1630361895557480490) (lf 1130507971483648042) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539313) (lf 999906875724578884) (lf 3539313) (lf 3539313))) (node (node (lf 1573020) (lf 15301640244) (lf 1573020) (lf 1573020)) (node (lf 1053954476615417994) (lf 1144026463994593356) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8121147447) (lf 6051162634893771505672) (lf 8121147447) (lf 8121147447)) (lf 12214919222)) (node (node (lf 1351106279510409228) (lf 15301640282) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 66526426882121) (lf 1130488177992351752) (lf 66526426882121) (lf 66526426882121)) (node (lf 3187075) (lf 5682272796012252938260) (lf 3187075) (lf 3187075)) (lf 100061329932299)))) (node (node (node (node (lf 286739) (lf 109960223211592) (lf 286739) (lf 286739)) (node (lf 7449468971) (lf 94563637559340) (lf 7449468971) (lf 7449468971)) (node (lf 6376087627) (lf 1130525561388253192) (lf 6376087627) (lf 6376087627)) (node (lf 3244301) (lf 8560262109091584475156) (lf 3244301) (lf 3244301))) (node (node (lf 1155211) (lf 15435874328) (lf 1155211) (lf 1155211)) (node (lf 9224227823600260169882) (lf 123151745466420) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003074085041039229092) (lf 137999044624410) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3547567) (lf 8560289140584953397286) (lf 3547567) (lf 3547567))) (node (node (lf 47832447000599) (lf 126454307012636) (lf 47832447000599) (lf 47832447000599)) (node (lf 125907840311429) (lf 1116998268757901376) (lf 125907840311429) (lf 125907840311429)) (node (lf 69826438324327) (lf 1103509463866605616) (lf 69826438324327) (lf 69826438324327)) (lf 85770966892568)) (node (node (lf 55528894341157) (lf 125356808634426) (lf 55528894341157) (lf 55528894341157)) (node (lf 1695947) (lf 1117019159478976596) (lf 1695947) (lf 1695947)) (node (lf 141303956185305) (lf 7231916385199915925512) (lf 141303956185305) (lf 141303956185305)) (lf 15301959780))) (node (node (node (lf 1335443) (lf 128649974677515) (lf 1335443) (lf 1335443)) (node (lf 3959873587) (lf 918828887621337132) (lf 3959873587) (lf 3959873587)) (node (lf 630813) (lf 1130514566540247052) (lf 630813) (lf 630813)) (node (lf 3162395) (lf 1044936278686892054) (lf 3162395) (lf 3162395))) (node (node (lf 918828891447050372) (lf 1008906378532012056) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 96114251527134608588390430) (lf 864791190053584950) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9076870068535266394278) (lf 1103492970386636836) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473749) (lf 972874282441424944) (lf 3473749) (lf 3473749))) (node (node (lf 85231410240267290920763402) (lf 1026906483659014172) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 57730333745223) (lf 1008916274136907848) (lf 57730333745223) (lf 57730333745223)) (node (lf 24696913968) (lf 134702925660222) (lf 24696913968) (lf 24696913968)) (lf 5637341195)) (node (node (lf 127005875298467) (lf 13422461000) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107603027) (lf 1144050653250650198) (lf 6107603027) (lf 6107603027)) (node (lf 2105533) (lf 6051207673089068548108) (lf 2105533) (lf 2105533)) (lf 918828887084204043))) (node (node (node (lf 10000343173) (lf 128649974726667) (lf 10000343173) (lf 10000343173)) (node (lf 101717107957927) (lf 1053936877918961708) (lf 101717107957927) (lf 101717107957927)) (node (lf 17047478478) (lf 134700107087892) (lf 17047478478) (lf 17047478478)) (node (lf 3309867) (lf 792718201510559770) (lf 3309867) (lf 3309867))) (node (node (lf 3288473609) (lf 112156226453528) (lf 3288473609) (lf 3288473609)) (node (lf 106115691389105) (lf 1116992771199778870) (lf 106115691389105) (lf 106115691389105)) (node (lf 136904835915977) (lf 1130514568285077542) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359079) (lf 999917876880851032) (lf 3359079) (lf 3359079))) (node (node (lf 86322065875085) (lf 128654404042796) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663051) (lf 112156226519116) (lf 1663051) (lf 1663051)) (node (lf 2056403) (lf 134705744511046) (lf 2056403) (lf 2056403)) (lf 85767544340491)) (node (node (lf 1053936882281627786) (lf 15301640276) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 65426915254343) (lf 9372063005305799114848) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445881521099734106334) (lf 7969786150348663422988) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 5637570571))) (node (node (node (lf 1368199) (lf 900805692213133336) (lf 1368199) (lf 1368199)) (node (lf 136352328261814) (lf 109956800512052) (lf 136352328261814) (lf 136352328261814)) (node (lf 15369789603) (lf 1130507970141470742) (lf 15369789603) (lf 15369789603)) (node (lf 3424567) (lf 828755801064947750) (lf 3424567) (lf 3424567))) (node (node (lf 29138736029715) (lf 139646433148952) (lf 29138736029715) (lf 29138736029715)) (node (lf 14161584323) (lf 102260353433658) (lf 14161584323) (lf 14161584323)) (node (lf 9224444023324234498218) (lf 1130514568553513002) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3473779) (lf 8781623064364780814404) (lf 3473779) (lf 3473779))) (node (node (lf 1335331) (lf 17046683700) (lf 1335331) (lf 1335331)) (node (lf 42336231399437) (lf 128649974693972) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798679) (lf 7010429355525432049672) (lf 7986798679) (lf 7986798679)) (lf 12482723851)) (node (node (lf 95119232770189) (lf 17046683738) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769429) (lf 1130496974085505032) (lf 66526963769429) (lf 66526963769429)) (node (lf 3252619) (lf 675621312663830548) (lf 3252619) (lf 3252619)) (lf 918836587893719098)))) (node (node (node (node (lf 1106053) (lf 112159514853452) (lf 1106053) (lf 1106053)) (node (lf 1450033) (lf 819749695819005996) (lf 1450033) (lf 1450033)) (node (lf 6107521051) (lf 1130534357481406472) (lf 6107521051) (lf 6107521051)) (node (lf 3260687) (lf 7969732112650693017622) (lf 3260687) (lf 3260687))) (node (node (lf 1155085) (lf 94563637493784) (lf 1155085) (lf 1155085)) (node (lf 12953559213) (lf 128649974726708) (lf 12953559213) (lf 12953559213)) (node (lf 1892455) (lf 1103473179177041956) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 1044936280029069354) (lf 3162439) (lf 3162439))) (node (node (lf 84023517546408279848181766) (lf 6862963500321660567580) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1026932878448541828) (lf 1008911876090445888) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 140203773485263) (lf 16443179078) (lf 140203773485263) (lf 140203773485263)) (lf 94567060045848)) (node (node (lf 125905692565637) (lf 109964048269376) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040714443) (lf 123151745499222) (lf 16040714443) (lf 16040714443)) (node (lf 9445854497302812360888) (lf 855785093397463048) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 15704342539))) (node (node (node (lf 1089541) (lf 9060434006) (lf 1089541) (lf 1089541)) (node (lf 12550824099) (lf 1008900880974118956) (lf 12550824099) (lf 12550824099)) (node (lf 69825498701911) (lf 1103464382010146836) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293467) (lf 8191210135125922136086) (lf 3293467) (lf 3293467))) (node (node (lf 253963) (lf 102260353220632) (lf 253963) (lf 253963)) (node (lf 140200686117047) (lf 918834385179476022) (lf 140200686117047) (lf 140200686117047)) (node (lf 1108016365720846502) (lf 1103509463061299236) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3277145) (lf 8781695110963702595632) (lf 3277145) (lf 3277145))) (node (node (lf 102814874558611) (lf 8634112140179386712092) (lf 102814874558611) (lf 102814874558611)) (node (lf 57729259970569) (lf 109957203279944) (lf 57729259970569) (lf 57729259970569)) (node (lf 811059) (lf 1103509464806129726) (lf 811059) (lf 811059)) (lf 125351036649483)) (node (node (lf 126456052375686) (lf 136352864600136) (lf 126456052375686) (lf 126456052375686)) (node (lf 102157552558725185994768402) (lf 1117015860944044122) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153058959936815292) (lf 7969669056758351577100) (lf 1153058959936815292) (lf 1153058959936815292)) (lf 94564040146955))) (node (node (node (lf 11074117765) (lf 139646433181707) (lf 11074117765) (lf 11074117765)) (node (lf 135802102669479) (lf 9150620983040286703660) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843423) (lf 1103503964429336596) (lf 1843423) (lf 1843423)) (node (lf 3457325) (lf 828753601907441700) (lf 3457325) (lf 3457325))) (node (node (lf 5570207763) (lf 5772050456) (lf 5570207763) (lf 5570207763)) (node (lf 12953559225) (lf 1035927976699183158) (lf 12953559225) (lf 12953559225)) (node (lf 128108541542600) (lf 1130525563401519142) (lf 128108541542600) (lf 128108541542600)) (node (lf 3441003) (lf 882809985267433534) (lf 3441003) (lf 3441003))) (node (node (lf 846763051944411276) (lf 12482723892) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 99739700883462732043010058) (lf 1053954470104957004) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1728691) (lf 1103509465611436106) (lf 1728691) (lf 1728691)) (lf 1026906483658555403)) (node (node (lf 1417261) (lf 17046683732) (lf 1417261) (lf 1417261)) (node (lf 103367511405016791359471638) (lf 9372063008604333998182) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9408965512754617893054) (lf 7969876222341210996748) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 125351036878859))) (node (node (node (lf 9740205138888510980100) (lf 1035913683047514136) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1531963) (lf 112156226453556) (lf 1531963) (lf 1531963)) (node (lf 15772442787) (lf 1130514567211335702) (lf 15772442787) (lf 15772442787)) (node (lf 3473723) (lf 882806693175001126) (lf 3473723) (lf 3473723))) (node (node (lf 46732801155093) (lf 1117015860944044056) (lf 46732801155093) (lf 46732801155093)) (node (lf 1017928978064244931) (lf 1026922976333479994) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15906726093) (lf 1130534359763107882) (lf 15906726093) (lf 15906726093)) (node (lf 3424633) (lf 1044953867785797702) (lf 3424633) (lf 3424633))) (node (node (lf 11208532131) (lf 12214501430) (lf 11208532131) (lf 11208532131)) (node (lf 112713566560397) (lf 125351037190228) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130791) (lf 8191020976244990836744) (lf 16712130791) (lf 16712130791)) (lf 12886040640)) (node (node (lf 6936768500368374268044) (lf 136354475212896) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526426865689) (lf 138001058430984) (lf 66526426865689) (lf 66526426865689)) (node (lf 3318163) (lf 7969759133148945661972) (lf 3318163) (lf 3318163)) (lf 102260621656075)))) (node (node (node (node (lf 1597573) (lf 1053954470104891403) (lf 1597573) (lf 1597573)) (node (lf 12886352044) (lf 837764094731173932) (lf 12886352044) (lf 12886352044)) (node (lf 745557) (lf 1130494775330652172) (lf 745557) (lf 745557)) (node (lf 3195157) (lf 6494019608349008805910) (lf 3195157) (lf 3195157))) (node (node (lf 81000834017446539126980612) (lf 5637570584) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35738356244535) (lf 1144039658134208564) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029808136231) (lf 1103478676735262756) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293511) (lf 101166881488944) (lf 3293511) (lf 3293511))) (node (node (lf 100065692762246) (lf 1116978477548339228) (lf 100065692762246) (lf 100065692762246)) (node (lf 98531217785703672605851654) (lf 1144019866924826688) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407344877774) (lf 134704671424600) (lf 131407344877774) (lf 131407344877774)) (lf 100064618266648)) (node (node (lf 125355399856260) (lf 12885639232) (lf 125355399856260) (lf 125355399856260)) (node (lf 15101190345) (lf 139646433181782) (lf 15101190345) (lf 15101190345)) (node (lf 2089211) (lf 1044936277747367944) (lf 2089211) (lf 2089211)) (lf 16644137080))) (node (node (node (lf 4630585349) (lf 128649974693899) (lf 4630585349) (lf 4630585349)) (node (lf 1387137825643986964) (lf 1116987273641623596) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 105784551419033653416149022) (lf 1130494775867523092) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211559) (lf 1044917583901933590) (lf 3211559) (lf 3211559))) (node (node (lf 647199) (lf 1008911876090232856) (lf 647199) (lf 647199)) (node (lf 139650863194298) (lf 100061598613558) (lf 139650863194298) (lf 139650863194298)) (node (lf 8121032807) (lf 1103478676869480486) (lf 8121032807) (lf 8121032807)) (node (lf 3318163) (lf 1071961177267748926) (lf 3318163) (lf 3318163))) (node (node (lf 102264984453258) (lf 105564659515436) (lf 102264984453258) (lf 102264984453258)) (node (lf 13490495625) (lf 1144024264971305032) (lf 13490495625) (lf 13490495625)) (node (lf 2056437) (lf 1103503967650562116) (lf 2056437) (lf 2056437)) (lf 10470088732)) (node (node (lf 58827831877675) (lf 123158993305676) (lf 58827831877675) (lf 58827831877675)) (node (lf 5704933397) (lf 1053968763756265562) (lf 5704933397) (lf 5704933397)) (node (lf 1720444884563640414) (lf 828753600296828940) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1053936880133685292))) (node (node (node (lf 13221798021) (lf 1144037459110920203) (lf 13221798021) (lf 13221798021)) (node (lf 9076653869361651925158) (lf 100061598367796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1859683) (lf 1130534358286712852) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 8560054952304818077732) (lf 3309873) (lf 3309873))) (node (node (lf 12013707411) (lf 128649974677528) (lf 12013707411) (lf 12013707411)) (node (lf 17248559281) (lf 9371954895824997842998) (lf 17248559281) (lf 17248559281)) (node (lf 61030076604459) (lf 1130534359494672422) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408241) (lf 1044939574134489150) (lf 3408241) (lf 3408241))) (node (node (lf 4228112407) (lf 688180) (lf 4228112407) (lf 4228112407)) (node (lf 129206375243971) (lf 1008918473160212556) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023543) (lf 1103512765085892696) (lf 2023543) (lf 2023543)) (lf 11543830572)) (node (node (lf 26941055082509) (lf 15435874390) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426882133) (lf 1103463281693196296) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249018081) (lf 1044912086343794700) (lf 17249018081) (lf 17249018081)) (lf 900819990092513334))) (node (node (node (lf 109960357789828) (lf 12482723864) (lf 109960357789828) (lf 109960357789828)) (node (lf 1414162721943142426) (lf 6040485940) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1603338648727339044) (lf 1130534358420930582) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3277119) (lf 999900283486847014) (lf 3277119) (lf 3277119))) (node (node (lf 83418980732527781374738436) (lf 10469408796) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 55531042054213) (lf 8634112156672061128762) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906480301) (lf 1103489672657010736) (lf 15906480301) (lf 15906480301)) (lf 3187075)) (node (node (lf 11476983971) (lf 125356540198966) (lf 11476983971) (lf 11476983971)) (node (lf 1062962225558880396) (lf 139646433181780) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577781943) (lf 7969669054559328321544) (lf 16577781943) (lf 16577781943)) (lf 1106004)) (node (node (lf 8707709974640019669132) (lf 136354743648356) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103971162662587912732344344) (lf 1130511267736879112) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3383707) (lf 8560081965106489327636) (lf 3383707) (lf 3383707)) (lf 918839882200645643))))) (node (node (node (node (node (lf 548871) (lf 109960223162440) (lf 548871) (lf 548871)) (node (lf 7449485359) (lf 136355146301546) (lf 7449485359) (lf 7449485359)) (node (lf 16644833497) (lf 1103500665089097736) (lf 16644833497) (lf 16644833497)) (node (lf 3326217) (lf 972858889278636052) (lf 3326217) (lf 3326217))) (node (node (lf 221195) (lf 737304) (lf 221195) (lf 221195)) (node (lf 9224227824150620029082) (lf 136347495596084) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 130307766132933) (lf 138001058578458) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440961) (lf 972868784883286054) (lf 3440961) (lf 3440961))) (node (node (lf 10000416900) (lf 10469687324) (lf 10000416900) (lf 10000416900)) (node (lf 125907840311491) (lf 105558888316992) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449960527) (lf 1103500667773452336) (lf 7449960527) (lf 7449960527)) (lf 3441023)) (node (node (lf 1351717) (lf 112162668904506) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 1117018059967332436) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161176) (lf 6494019600652427411464) (lf 206716307161176) (lf 206716307161176)) (lf 1138778))) (node (node (node (lf 1204363) (lf 9328869460) (lf 1204363) (lf 1204363)) (node (lf 3959857203) (lf 900814489111822380) (lf 3959857203) (lf 3959857203)) (node (lf 794653) (lf 1130507969470382092) (lf 794653) (lf 794653)) (node (lf 3277079) (lf 855785094336987158) (lf 3277079) (lf 3277079))) (node (node (lf 112711552966797) (lf 100061195714584) (lf 112711552966797) (lf 112711552966797)) (node (lf 96111964126363120197550110) (lf 837769592289312822) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 131407143526567) (lf 1130507971080994852) (lf 131407143526567) (lf 131407143526567)) (node (lf 3260747) (lf 8191210149419573297200) (lf 3260747) (lf 3260747))) (node (node (lf 48929945329673) (lf 864776896402423836) (lf 48929945329673) (lf 48929945329673)) (node (lf 48933166964805) (lf 8265060189303468556360) (lf 48933166964805) (lf 48933166964805)) (node (lf 24696963176) (lf 138004682702958) (lf 24696963176) (lf 24696963176)) (lf 112159246352408)) (node (node (lf 10847144907794593103878) (lf 136352327729216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15034073288) (lf 1117018059967332438) (lf 15034073288) (lf 15034073288)) (node (lf 2056381) (lf 1044909887320539144) (lf 2056381) (lf 2056381)) (lf 837764092583575563))) (node (node (node (lf 4630683653) (lf 123154362794074) (lf 4630683653) (lf 4630683653)) (node (lf 11437512784544503578646) (lf 1008900880974168108) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 17047486687) (lf 138001058529300) (lf 17047486687) (lf 17047486687)) (node (lf 3195179) (lf 738675005982015514) (lf 3195179) (lf 3195179))) (node (node (lf 13825556614) (lf 1053952271081603096) (lf 13825556614) (lf 13825556614)) (node (lf 21475369022) (lf 1144014369366638646) (lf 21475369022) (lf 21475369022)) (node (lf 8121032777) (lf 1103489671985922086) (lf 8121032777) (lf 8121032777)) (node (lf 3424613) (lf 127555697705030) (lf 3424613) (lf 3424613))) (node (node (lf 10537361557) (lf 123156845821996) (lf 10537361557) (lf 10537361557)) (node (lf 15638012041) (lf 8486529204579442917448) (lf 15638012041) (lf 15638012041)) (node (lf 2023635) (lf 134704670638150) (lf 2023635) (lf 2023635)) (lf 837755296490422283)) (node (node (lf 129205167038635) (lf 704596) (lf 129205167038635) (lf 129205167038635)) (node (lf 12544182333624451366932) (lf 9150612004428334268512) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 140204310388927) (lf 7969759128750899150860) (lf 140204310388927) (lf 140204310388927)) (lf 102258474123275))) (node (node (node (lf 581639) (lf 1144042956669141003) (lf 581639) (lf 581639)) (node (lf 136902151184567) (lf 105559156588596) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504023779) (lf 1130496975025029142) (lf 15504023779) (lf 15504023779)) (node (lf 3522869) (lf 1044936279626416164) (lf 3522869) (lf 3522869))) (node (node (lf 14161240211) (lf 125351037157400) (lf 14161240211) (lf 14161240211)) (node (lf 5570601027) (lf 864793388674187322) (lf 5570601027) (lf 5570601027)) (node (lf 131407546245291) (lf 1130511270018580522) (lf 131407546245291) (lf 131407546245291)) (node (lf 3359091) (lf 1044942872669372484) (lf 3359091) (lf 3359091))) (node (node (lf 1835164) (lf 15435874356) (lf 1835164) (lf 1835164)) (node (lf 1053955576127045770) (lf 6040502356) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8523800679) (lf 6272523563778688778248) (lf 8523800679) (lf 8523800679)) (lf 12214255627)) (node (node (lf 97318390292645) (lf 15435874394) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106505241) (lf 1103472077786349576) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195139) (lf 6272568606372032331796) (lf 3195139) (lf 3195139)) (lf 100061598367755)))) (node (node (node (node (lf 548883) (lf 1026930675263766600) (lf 548883) (lf 548883)) (node (lf 4228243495) (lf 94564040212524) (lf 4228243495) (lf 4228243495)) (node (lf 6376087579) (lf 1103509461182251016) (lf 6376087579) (lf 6376087579)) (node (lf 3162383) (lf 6272631657866327261206) (lf 3162383) (lf 3162383))) (node (node (lf 1269899) (lf 15704342552) (lf 1269899) (lf 1269899)) (node (lf 12953559227) (lf 123151745499188) (lf 12953559227) (lf 12953559227)) (node (lf 9003056068993060733092) (lf 1130514567479771162) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178821) (lf 792726997603581994) (lf 3178821) (lf 3178821))) (node (node (lf 84022336846697872777953286) (lf 128653330300956) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1026932878649893058) (lf 1144019866924777536) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 61030076833839) (lf 1103512762401538096) (lf 61030076833839) (lf 61030076833839)) (lf 85763786211339)) (node (node (lf 55528894275589) (lf 126456320278586) (lf 55528894275589) (lf 55528894275589)) (node (lf 1827023) (lf 1117021358502264916) (lf 1827023) (lf 1827023)) (node (lf 141303956185273) (lf 792708305905909768) (lf 141303956185273) (lf 141303956185273)) (lf 15436144742))) (node (node (node (lf 1597587) (lf 136347495596043) (lf 1597587) (lf 1597587)) (node (lf 12550856883) (lf 918828888023990316) (lf 12550856883) (lf 12550856883)) (node (lf 1826911) (lf 1130525561656688652) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 1071957876451164182) (lf 3195163) (lf 3195163))) (node (node (lf 7527046286980775231620) (lf 1026920777309929496) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 96114251522628260181950494) (lf 8265006136212335362102) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1071984270166999206) (lf 1130514568150859812) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3539285) (lf 999895880608301104) (lf 3539285) (lf 3539285))) (node (node (lf 85232590831888008332066826) (lf 1053928081825890332) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 48933166964745) (lf 1035937872303784008) (lf 48933166964745) (lf 48933166964745)) (node (lf 974947) (lf 138001460543550) (lf 974947) (lf 974947)) (lf 9328820248)) (node (node (lf 100066766635142) (lf 13422510152) (lf 100066766635142) (lf 100066766635142)) (node (lf 6107619411) (lf 1026943867054456922) (lf 6107619411) (lf 6107619411)) (node (lf 2007277) (lf 6272568601973985820684) (lf 2007277) (lf 2007277)) (lf 94567060373548))) (node (node (node (lf 11074084997) (lf 128652189450330) (lf 11074084997) (lf 11074084997)) (node (lf 105015777091751) (lf 1116987273641672748) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843297) (lf 137998641971220) (lf 1843297) (lf 1843297)) (node (lf 3375405) (lf 1044936278955327514) (lf 3375405) (lf 3375405))) (node (node (lf 1204243) (lf 1008918473160097816) (lf 1204243) (lf 1204243)) (node (lf 12953575609) (lf 1144014369366655030) (lf 12953575609) (lf 12953575609)) (node (lf 136904835899593) (lf 1103500667102363686) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457383) (lf 1044953873154637912) (lf 3457383) (lf 3457383))) (node (node (lf 10537312397) (lf 136350985551916) (lf 10537312397) (lf 10537312397)) (node (lf 58829979623499) (lf 1008918473160163404) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056371) (lf 134706147213382) (lf 2056371) (lf 2056371)) (lf 85771235786780)) (node (node (lf 1053944578930204810) (lf 15435874388) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 48934106488855) (lf 9150621013826612281444) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445881521099734106302) (lf 8560081960708442816524) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 9328820276))) (node (node (node (lf 1122313) (lf 85767544340504) (lf 1122313) (lf 1122313)) (node (lf 16644513974) (lf 109956934729780) (lf 16644513974) (lf 16644513974)) (node (lf 15772475619) (lf 1103489670912180246) (lf 15772475619) (lf 15772475619)) (node (lf 3359035) (lf 828759099599880230) (lf 3359035) (lf 3359035))) (node (node (lf 29139004465171) (lf 123151745499160) (lf 29139004465171) (lf 29139004465171)) (node (lf 15235326147) (lf 102260621869114) (lf 15235326147) (lf 15235326147)) (node (lf 9224444023324234301610) (lf 1130522265135022122) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3252619) (lf 972888576092618822) (lf 3252619) (lf 3252619))) (node (node (lf 2617548835) (lf 102266795671606) (lf 2617548835) (lf 2617548835)) (node (lf 13758980293) (lf 136347495612500) (lf 13758980293) (lf 13758980293)) (node (lf 7986798647) (lf 7231790284410349322248) (lf 7986798647) (lf 7986798647)) (lf 12483387450)) (node (node (lf 130303739125901) (lf 125359358771296) (lf 130303739125901) (lf 130303739125901)) (node (lf 53332287332377) (lf 1103478674856214536) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260675) (lf 7969669061156398088212) (lf 3260675) (lf 3260675)) (lf 102260219002891)))) (node (node (node (node (lf 1138821) (lf 112156226453515) (lf 1138821) (lf 1138821)) (node (lf 4362477613) (lf 819749696221659180) (lf 4362477613) (lf 4362477613)) (node (lf 52232909840411) (lf 1130485979237498892) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 828753600967917590) (lf 3293455) (lf 3293455))) (node (node (lf 42334217805837) (lf 94563771711512) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953559197) (lf 136347495645236) (lf 12953559197) (lf 12953559197)) (node (lf 61029942616135) (lf 1130494776941264932) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211591) (lf 8781505956480817807402) (lf 3211591) (lf 3211591))) (node (node (lf 84023517546408279781031942) (lf 7527046286976412385308) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1026932878649892996) (lf 1026926274868363328) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 140203773452495) (lf 16845832262) (lf 140203773452495) (lf 140203773452495)) (lf 94560952975371)) (node (node (lf 94569074278532) (lf 112163071557696) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040845519) (lf 125351037190230) (lf 16040845519) (lf 16040845519)) (node (lf 9445854497302812229816) (lf 882806691161735176) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 15704612970))) (node (node (node (lf 872488965) (lf 125353386082390) (lf 872488965) (lf 872488965)) (node (lf 12550824083) (lf 1026915279752036396) (lf 12550824083) (lf 12550824083)) (node (lf 52232909938767) (lf 1130485979774369812) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326235) (lf 882787995034877974) (lf 3326235) (lf 3326235))) (node (node (lf 385035) (lf 102260621656088) (lf 385035) (lf 385035)) (node (lf 140200551866551) (lf 918834385582129206) (lf 140200551866551) (lf 140200551866551)) (node (lf 1908841) (lf 1103512761596231716) (lf 1908841) (lf 1908841)) (node (lf 3342681) (lf 104465953243198) (lf 3342681) (lf 3342681))) (node (node (lf 85772310036618) (lf 11543150636) (lf 85772310036618) (lf 85772310036618)) (node (lf 57730333745161) (lf 1008916274136924232) (lf 57730333745161) (lf 57730333745161)) (node (lf 679987) (lf 1130534361105285182) (lf 679987) (lf 679987)) (lf 128651921014808)) (node (node (lf 1035927981061849222) (lf 13690896460) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14161559698) (lf 1144037459110920282) (lf 14161559698) (lf 14161559698)) (node (lf 2089087) (lf 7453178237092054122508) (lf 2089087) (lf 2089087)) (lf 1026915282100977708))) (node (node (node (lf 13221601413) (lf 139647305891930) (lf 13221601413) (lf 13221601413)) (node (lf 135802102669463) (lf 9150638997438796218412) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843417) (lf 1130525562193559572) (lf 1843417) (lf 1843417)) (node (lf 3522861) (lf 747687702794911780) (lf 3522861) (lf 3522861))) (node (node (lf 1812127763) (lf 6040485912) (lf 1812127763) (lf 1812127763)) (node (lf 12953559217) (lf 1053942375477100598) (lf 12953559217) (lf 12953559217)) (node (lf 136355080093896) (lf 1103509463195516966) (lf 136355080093896) (lf 136355080093896)) (node (lf 3539307) (lf 7969876249829001691198) (lf 3539307) (lf 3539307))) (node (node (lf 2080595991) (lf 12885426228) (lf 2080595991) (lf 2080595991)) (node (lf 99740291179273090748661770) (lf 1117004865827668044) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224480056518695862450) (lf 1130534361910591562) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1053928081825431563)) (node (node (lf 26941055131685) (lf 737366) (lf 26941055131685) (lf 26941055131685)) (node (lf 1777753) (lf 9372063010803357253738) (lf 1777753) (lf 1777753)) (node (lf 17249067257) (lf 909804095509413900) (lf 17249067257) (lf 17249067257)) (lf 136348770959412))) (node (node (node (lf 9740205143286557491204) (lf 1116978477548142616) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 34638576050203) (lf 1117004865827602484) (lf 34638576050203) (lf 34638576050203)) (node (lf 1876069) (lf 1103500666028621846) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 101166210400294) (lf 3522875) (lf 3522875))) (node (node (lf 46732801187861) (lf 1144037459110920216) (lf 46732801187861) (lf 46732801187861)) (node (lf 1613893) (lf 1035930175722438714) (lf 1613893) (lf 1613893)) (node (lf 15906726061) (lf 134702523875376) (lf 15906726061) (lf 15906726061)) (node (lf 3449251) (lf 1044957166320730182) (lf 3449251) (lf 3449251))) (node (node (lf 11476967587) (lf 12214517814) (lf 11476967587) (lf 11476967587)) (node (lf 15906480325) (lf 126450683035732) (lf 15906480325) (lf 15906480325)) (node (lf 16712130743) (lf 828744803935240200) (lf 16712130743) (lf 16712130743)) (lf 13422878792)) (node (node (lf 8707709976289488486564) (lf 139653010145376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526963769417) (lf 1103486371437723656) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326211) (lf 828759098391920660) (lf 3326211) (lf 3326211)) (lf 102263910252602)))) (node (node (node (node (lf 1138823) (lf 1144026463994478603) (lf 1138823) (lf 1138823)) (node (lf 1450156) (lf 8633913990591875072044) (lf 1450156) (lf 1450156)) (node (lf 745549) (lf 1130496974353940492) (lf 745549) (lf 745549)) (node (lf 3277077) (lf 7969759134248457289750) (lf 3277077) (lf 3277077))) (node (node (lf 81000834017453136196747268) (lf 5771788312) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 35738356244511) (lf 1117019159478976564) (lf 35738356244511) (lf 35738356244511)) (node (lf 108203214782563847118798918) (lf 1130500274499485732) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342663) (lf 972878686393663536) (lf 3342663) (lf 3342663))) (node (node (lf 12215050374) (lf 1144000075715215388) (lf 12215050374) (lf 12215050374)) (node (lf 98531217821732469624815622) (lf 9371954901322555981888) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139654017663182) (lf 138003608961118) (lf 139654017663182) (lf 139654017663182)) (lf 102258473893899)) (node (node (lf 1026915284114751620) (lf 123158187999296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15101173961) (lf 1026943867054456918) (lf 15101173961) (lf 15101173961)) (node (lf 2056427) (lf 7969849198544423469064) (lf 2056427) (lf 2056427)) (lf 17046757502))) (node (node (node (lf 1409392645) (lf 136348502523990) (lf 1409392645) (lf 1409392645)) (node (lf 169328347742228) (lf 1144008871808499756) (lf 169328347742228) (lf 169328347742228)) (node (lf 105785658228184424664121374) (lf 1130496974890811412) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227943) (lf 1071939182068809750) (lf 3227943) (lf 3227943))) (node (node (lf 647215) (lf 1026926274868150296) (lf 647215) (lf 647215)) (node (lf 139650863194294) (lf 1008906378532257846) (lf 139650863194294) (lf 139650863194294)) (node (lf 7047274569) (lf 1130500274633703462) (lf 7047274569) (lf 7047274569)) (node (lf 3342687) (lf 107764488126532) (lf 3342687) (lf 3342687))) (node (node (lf 1286173) (lf 112161729380396) (lf 1286173) (lf 1286173)) (node (lf 119310502109321) (lf 1008916274136957000) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007267) (lf 1103509465208782916) (lf 2007267) (lf 2007267)) (lf 774704900767711243)) (node (node (lf 90067113590792198824411146) (lf 125358016593996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5973385285) (lf 1144040757645852762) (lf 5973385285) (lf 5973385285)) (node (lf 1720444884563640382) (lf 747674508655378444) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1116987274916986924))) (node (node (node (lf 1105927) (lf 1053967664244621323) (lf 1105927) (lf 1105927)) (node (lf 9076653869361651925142) (lf 1026920777309929524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6913040483) (lf 1130488178931875862) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 828759099465662500) (lf 3375413) (lf 3375413))) (node (node (lf 14161191059) (lf 136347495596056) (lf 14161191059) (lf 14161191059)) (node (lf 9445602264933595545776) (lf 9371972910223507357750) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1630363545429098570) (lf 1130500274902138922) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3441009) (lf 8191327250706466537534) (lf 3441009) (lf 3441009))) (node (node (lf 6375596055) (lf 704564) (lf 6375596055) (lf 6375596055)) (node (lf 927853687049044106) (lf 1026932871938129996) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523817079) (lf 1103509466953613406) (lf 8523817079) (lf 8523817079)) (lf 11543863340)) (node (node (lf 1351106279510458404) (lf 16643981398) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48934106603545) (lf 1130484879457419272) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249018049) (lf 7969903243938975268876) (lf 17249018049) (lf 17249018049)) (lf 100061195714571))) (node (node (node (lf 13422895238) (lf 12885426200) (lf 13422895238) (lf 13422895238)) (node (lf 11584834533905444192282) (lf 123151745450036) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 13134550210374361710628) (lf 1130493676758532122) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3309887) (lf 1044936279760633894) (lf 3309887) (lf 3309887))) (node (node (lf 83418980840614172431630340) (lf 100066027552796) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 55531042086981) (lf 9371981919621785370682) (lf 55531042086981) (lf 55531042086981)) (node (lf 1067481769849749676) (lf 1130511270421233712) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3219847)) (node (node (lf 12013854883) (lf 126456051843126) (lf 12013854883) (lf 12013854883)) (node (lf 1695823) (lf 1026943867054456916) (lf 1695823) (lf 1695823)) (node (lf 1144050661371723958) (lf 8191029983444245594120) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 688139)) (node (node (lf 8707709976289488437388) (lf 139653278580836) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 103972048106303450790821912) (lf 134699301781512) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3178761) (lf 972878684514615316) (lf 3178761) (lf 3178761)) (lf 105562176651328))))))
set_option maxRecDepth 524288 in
private def p24118 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x349a804cc8309ba323a791cf2317c9347e7d48d1f200f16742cf83970a3d347e4a2859d12a2250c21c8d1ea00b0e4406350038b3a167c28f500181b63dea7ffc175032d191637e864499371bec2c24c1b9936306c60f4fbd812216842cf81cf03a607540b68fbc9ffb01947c881a9093a33aa7fdc6ef0c7d3fe66338c3f17da3fde090810e9feb2544282894c993707740ec8c9a8c071bbc3014ff380d6047a7f3c0651fcd3fc626e8ccc822f018c0608fb7022d3fbe2ce83d1089a33527f6c45702d530ae2cf809306c60dcc6154feb84723fa67bb85849837075c60d4fe7807201c27f2c66104713f8e2d0859d0a9e150c7d4826105813f86666849d1a89182e37f860a9fbf09047c84fdd990212746464fdb9e161b0a7d0c5391f421b0a7ecc50317853f5e02a80a89fab022403281731a2e07047e9c63d0dfe191a17ac2f50c7d3f460328d169f9f183c37e860895ff16842cf859d15fe141457e4cf98b4e012c02681548beb0e3467c45e5870a0e246a240058c7619042f285f50bfe1a740024f9b8c260302002c00500e93e3637786989e63190435e869c9a3705b40e94d1782e6069a67cc08d0b3e3e6a651c59d0899309601681d28bdb023c7c640e981d218cc7cf8fa90bda338a3dec625021d17b667c8d2701d23ea431985a10b3a0af4160824104b217b4612400180e20004087465b809e3cc22f6cc6b03b20834044806d0cb6055c06b80630196076410680890f7a031c1bf80c10c2617b43128117071e347c1e88d168f7b167c04987bd09ba346a32dc2c3190e3dec7d78019005a04fc0cb8ca30196010404c82190c161bfc32d4cf99f5233e27e4c093040f0e3406340e980da03a40ba8fc9040d3f3637786249f6f189417ac6ef0c25081e0748055011a3f0c0368d270b42167415e82c1018e0b0c12c8fb905ea0754103465d8bea1972103c59d040e112479acf351922057c62f4f3582ae056c63c4207840e33e2002c0050639081e7e2837f02ea01b42a58543040e033479a8bed1e6212ac0d84f35819a05d4036859f0a96150c0d884ab1f6e2f941c68f35180a3f2e26e89e89f6f3edc03e4207840e3e2c031806718e53f16043808919050bd60ba8055032d03a60468fc300da349c2d385a50b4216742a7854d03ee3f1415e82c10586093c12c80c71f723e240748fcb19c631ac67c8c87041a055c043837f011a15342a580631f1603345fa804b071a02b47a3837905e93f2e67c8fcb19453e26046814f1f113f2e0eb8ce28c431bf43104fc9849e06ba7e2c5a70b4a02347e181f71a4e3e1412781ad1f8a3f247e38ce29f93167c2ce8a010a1228227e3c5a10b3a06f44c9850d131d3f162cf859d129a2544286894a9f8716842cf817d03a53f0612782ba9f7f09041618f529f7b080c03285a10b3a03047c58613058617b415d863f048206927d2cfa50c753eee0ab810e9f7305247d74fb7899606727a9c2191ea606927dac6fd0c753ece7d886328d4f1bfc31746338b4e16942d0859f03f607fc04886328d2b07fc319c17703a517c61c9844c8bd31bf434a4007825e18bc31985e90be2184435380c1000e0d527d8c5a10b3a0b4415e4d279f52349a7d7c5a11f5b023c09c4fab8a9e150c035806d04c23e127d4c5a10b3a0b3c15e4fa7821e01c43108fa58dfa17fa7d1c6ff0c393e8638286e69f3f16842cf8f9d8122073a7cdc37306c53e662fa86409f2f012c03c46d38e021b4a7cac641018217d430b4f8d8b423e320d0c4491ac106660cc801b03413e4e16782ba9f2305cc0d24f8f889a35827c6c0e102793e2e10c80c10cb21bf43074f8980a602a27c3c3871aa13e162d0859d05811b860ba81ae8bf717ec370453d8b4a152c29e804f00a212427c1c55f0b7e3e0678685829eff007401881969efb01447904f7b8b423c3e047813c8303157c787417f82fe06042ab45c18abe17027b2cf650cdd3de611d8f778de63dd638086608bf31bd42fc8f738d0e0b127b8c21505893dbe2bb85590bbe099c2cb45fd8bfa1a0a7b6c6830cd31c1433446638cc60b1c2fc86869ed71c0c382865e9ed3043412346eb8dd614e27b3c59d0ae6173a7b2c7050de11ac638286b09ec716841438289046a07327b0c6f70cc53d7e2de85270e061c1436d4f5d8bae16527adc019005e0c427acc17902ee3d427abcf511eab02440bb81cc8b3717742cd4f538c761bf432c428b8b420a441454f518b420a2a33cc6fd0cf13d3e2ce85db1e9b0a542da407b80d201ea7a5c69b1e931b643134f4781860314019417b82f205ec2ab4f458b22102a7a1c069068a01ea7a0c397018d3cfe06f83b69e7b0e3c2224f3b8bbe166a79cc5750b313cde0348078867f01a419f807a9e6b16742248f229e6703640814f3180d20d1c03e4f2f8802166a796c5590b353cae2ac85730b2d3ca622a838f074d0d06034834100f93c9e16c82209e4b15cc2bc84d088b7116c2da4f23980a105c6064f1f81260bac78f444988aa0e3c2244f2180d20cf403d4f1f86de0e341af4f1d853216d278dc2970b693c660be81ca9e2f161423e8f158de61b1638086c49e270e740634f118abe12c425a84b70a023c3e2c285bf1e1b1bc4785c7050e053c262b183e90b0d3c1e07381369e0b15942c34f038b0e3c0629882389dff085c2964efd845a0a7413c41b782fa06da0efc21703bd) (q (ReplayFast.packedGroup 6 0x33460a18cc5081e152c2a1859d0b3e0e448558d2e8287103c2ce814306fe11340d58f871ac20e247ec41ab86fe400a0a1d031081e16740d590030286335466e85bb10a6215e42b80c68287056404380610356400c82e80c120ba103c2a585430b3a167c25a8fd9214e184437f86470c5e056420780871f8609dc0b98131026606fc06981d518ba050c7c48c3283570e4482e90b102b2021c03080c10c2a1b6435d840f0a96150c2ce84b50356335466e84418b7611045df83c90632125c6688b43068633620d5c159010e018406086130dde18fc061840f0b3a167c2d090b9093a2bdc5df8277054a16ec6788d1b035542e60ac808700c2030430886ff0d46191c317840f1ac23f0c1c682af04ee070c09890b7885a0d5285ac6ff0d450d8e04983629fb3152c2a1859d0b3e352c6a884b50b763f645df50b380c2030430786fd0bfe01d40018f94888316ec22050b1881e16746a58d51215f16ec4f650ad998a429c69b4c1d997640fc60e50ab9a6e42a625a90a7893a42965df85051779428e613903f19c942868018d36a13f03047db8110a13b167c84dc09306cd3eae7d580c6a13333d481f8c32881f40c42074c978122184437f85e7010e01842cf85a103a6006c016816d02ee325c01d801301a6041c61e5097812201842cf85a1093a074c0b68f94a123018484850318b3a11227e1c6130dde18fc67a80911f86337414d905d00c2167c2d0903102de074c0d28023005a0904121811918f942561218000a12708141078cbe881f42042075091893a3e52847ccd51ac2152c2a1859f0b42352c25a849d15f9103e20784151aa541be0ec906f15e54206049859f071a42041b34d379a4e34da835c0611aa2350c01e906a95e700dc04e42af8c2a1b6433e8d45018a355c106815b04ee16ec1578af30482047a846c6030c91422e1ca9002a11303340648c22a0fb41f406050878b3e168404881d30046421604880c6a107033c08d5081804a031a83fc5a10122167c0e98031072a0d9a83ec6130c0601d283dc457074d41e66b083d118f941de2ce8ce518ce33c467a83d10b762e72579cd571aa616ec579507398fa41cc69b507598e633ac697907381ae09dc09946198c320302823c35319ca083469b49f39f8a16742d0904715f604cc06b89f2a08f411c13b8c6719e216ec1e88440a0e33c9c12f506f86d20d8a836c121022141ae1958074a093018406086150db219f430986ef0d32184437f864706560b8c18e8495036206d40b68241037e41241534c5798f2315c61780d7028204b2579c59d0b422bec579841707a231d2834c1392012324a7d3cc2d1866105c1acc4dd06b10d4e1058fa68387082c13b800f002204cc1a981c2a0cf075c51047bd8dde1ef22f2c5e51aa20e046ab50658c1e0302831d04b040a3392830cfc5190605cc7ca505f870e323282ed05d0422084c662505d99ba083c69b505b8b3a339467685bb082e2efa82cc49d1a2d3e567ca81a6a0af137467246e98e021ba429c5055854225ba56dc59d0b422b6c14e82a315f5414e2ce85a1155a2c741528ae8a0a30164080504d80c24132827c277054d413601d8070a06333d48188cb8a097082c1008cfa829b00dc01c8c1d029a30f27d3c21319e9000603080010d7a19040d2800d00063e9a000c0610c0a18a40004f8787163e1a17ac2f503512b6e2ce85a115b60a8455342ad8b760ab2824c2c303aa086a7e6ccfb048631a2318cfcd0c61185e30b81bf0c9b1af43265047a08e324a818c17720610476035811ca08f09dc67a4a6181e603c453040d980d6036408d5045833a410e0bb81faa08301ac08d469f8d021a7a81fc08d0b3e16840f481ce9e67053c799503d932240ee7bb90109f9f3f3c060503980aa07b481bc177032d40d666f827719f53f062ce85a11f8140ce0488fc2a063167c2d0809103ce0742816c061019240b2817c121188d40b604c80732057180c306502988622f22813c59d0b420af2370c06d0dc1409604481be9fcb1c047f2502385420b12810c5a70b4a167c2d081d303f919c63808670a03f01a40268078a03b26441138f789faf016408341f1811a07c47eb501b9f623212805c6f50d0d27ce63c85bb18f926462af85848d733ec47bd8fb9005a006431981968cc31c0435c41398b42167c4c88139134a167450482a1058e402c34241398cc204e464482cf190d04e62cf89e90f2e168409c466f824a048c5ef46618cde042c2cf85a1132227a42ce8a090f2e153c2a1829b054a260412f826705b2281c4b48661027304e40b1841b13e51bd637b86f48cc3167c2d08991044e1674504855f0b4e1694642901b0b0e1bcc38086610ce208e413e818703ae06e40fb894ca037167c806d01d111d19be2cf866f12d131b664485ed18d919be2cf85a11322089c337901b047519be80c859f0b3a28242d08991044e197c382866f04f60a844d2900d1302199c34686fb04ce281c447855f0b0e40761fa89d0a037223c07a89d0a03331ac80bc5ed190d402e380867120154056113823aa017167c2d0900b1321404e1668c868bfb0b142fe866e8a33345c24a8518a023089c11c500f811e167c2d081ce829b023c2d080db029a04ea806c22d054a09ea805c27b044e25a27fac59d0b3e1c0e1c8851e8b831c1438185c08c3b187437f86009a3f16742cf8d1f1fea) (ReplayFast.packedGroup 6 0x3244f98af709ba3ee461649f38a86152c25a8cf115c227ca63cc37f0186003409c859f0b42324c6408c8f2012022c81f81d3183205b406490908f7b06bc30982410f7901be1bf800d0272018403780890182184c3778625185613746668c7515f23142615c06118fa317457c8cdc80df0dfc061806100de196465d8c670116090c0608fb71ff130960068c8c983b41c40d74bbd82ba31f463a8afb89ba319a57cc2431fed2bde7dc8c3295c333d424e8cba93e7167467a8cbb18ce16ec1218ae090af0f4483647f7811e04f401080c68fe717a42ff440f801a167c2d08c8919ca023c2074659801a167c2d08c8f19da103e612813c855f05740b08c790bda3242006c40f001a033415786592112023466c86a387223ea47d546599f620aba1acc5a113150abe157840f001a03247fa859f06b2309c69b85f51f9634c2317ccc51a6e152c2a1859f096a34bc24e8bbc88831b94346868b05910d662d0840f10ae0abe207800d019a3fd42ce82af206233ec68890af1a150abe207800d01923fd42ce90992062428c1579033215e33c2157c00d019230748188ff52132103c7fa854b0a8612d4858849d0b3a167c85241ab889a34ca0d0c1d9143904c656d9052801b00340988f8702860e2468d41438b3a0682098c1ab001b103c0068ff51a4e16742cf89ed0a0a27a2054c0611ea500366a58143081e021c03082af088240cc83180c10c221bfc31786471fea19641ac8d2f208e418c15780870b3e168413b8af90fee04cc098800d01a604fc0df81d503b2075c61580a909ba35121acc6591fea0abc04380611a96050c220903320c6030430886ff0d46183c37e8609081e167c3f98d3706b234c404985f5071a41bc61347f38cb23fd4157808700c2352c0a184412066418c06086110dfe1a8c323862f081e16742d082770fee04cc098800f001a034c09f81bf03aa07640eb87f301523f0c85340a998ba30cc65c805901511fce2d0840f04ee1fdc2ce8afb010e0e3c1c690571f4e16ec0548c5d00b232e232cc4412066338c6758659088240cc6728ff5055e021c0308d4b0286418c06086150db21aec30886ff0c5e01b420781290b3a1fcc224811f13e51fce819859d04a6113483b4659888240cc6728ff519ea0abc04380611a96050c83180c10c2a1b6435d86110dfe1a8c207838f071a415c67685bb05d20d54212843e88830abc6a5808700c23fd482e80c10c22184c37f86ef0c5e191c31f84410cb234bc20781b9208e417415780870b3e168413b8af9026600340df81d918561fcc7f88cdc8fe70abc043840f04ee04cc06785a10fe6167457d80611f22345c1208509023241ca32cc4411a5e11046658441055e021c0308ff520ba352c207859d15ee19646a8850913d92bde2208cea8cb30244060860f0dfa19642cf85a105ea3e54120816d15b607440ea821888830abc04380611fea417406086130dde18fc30886ff0c8e18bc30786fd0bfe352c2208af704ee331482c8d3695ef150c2a584b5081e021c2ce859f0b422be457d87f7026604c457b800d01a604fc28681bf18ba41ac0ea81d900b602a461944418a863fd42a584b5081e16742cf90ad081e3fd42a1854b096a0abc043806120ba030430a86d90d7616747fe8cdd1976325c651844119a9325e1c68c9705d233327fec40f1fea150c2a584b5055e021c030905d0182184c377863f206a421c2ce85a119ea3ff424e8af7054a2efa81acff50a86152c25a82af010e018482e80c10c221bfc3518d4b0b3e1684061838f071a41240e99035039d412667a9057093a416a81ac16d03aa41226a5c143081e352c81a8cd99a0603a465f8cd91a2140d66a5829b0a020e448504d4b8286340c0a18cfb02b23fd420790352066352a81ad0312069352e6a58cdea093021c03080c10c261bbc31f840f1f1606941208adaa06b150c2a584b50b3a33ec65f8d111a16400e2dd849d177d352e04380610286412c06086110dfe18bc0dc840f0b4240d43f98133019e035c6a54fd99a160f446344f538186167c2d081d3039e05b40ea8f529a97046c634485784ee262a0a1c8570285346e8188d4a90af0dfc84090030bc9050e0a18fb1055f40c468d41439f620abc0a1903300da103c82390031fb242ac82488569fb334dc8408fd9018d41262d0904890af167467a8ce50b76215a823c38f19d6350c6978d4b1f8716742d082770b762bea6a1c3911aa10abe7d881432066103c0438061055e400c82380c10c221bfc3518d432152021c030814320660abc8019047018201b420785a11f86412613b87f7018d0abe0a19033010e01841578391208e030430886ff0d460e440a19033071e415a157c1432066103c04380610722411c06086110dfe1a8c1578d4399ca34dc84083591a610abe04380610182184437f86a30c5e10bc0a1806d081e16742d08fc304ee2bec8248133026216ec6a1800f1e3e42dc1574fc38c2a1b6435d86110dfe1a8c0a19033081e021c7e185bb210210fc67682e9084a0d527eccfd91a6142ae2ce844d1a9542a630886ff0d46050c819859d214f113482bc40f010e358467890811aa60d6617483588207016c0814d1b82b2056c69941439f62050a17ac2f5018133461048f908287050c2078cd12006346c6974fd98b3e024482b884e9a3734dc6628cd98a96150c2ce859f2151))) (q (ReplayFast.packedGroup 6 0x349c25a8389093a41843c88fbc823701bc08d814d829a3ec461b411b80de046c81982cd05ea023c17086a301d10bd6037800d1906080480d42cd823616840368061059a023c09e9001019e031c1bf82f501820224045865885eb01bc2ce85a10582093c12080610c261bbc31282f5205e043a17ac06f0b3a1684160824f001a4062170cfb100dd0b36037811b0b3a1684160824f001a321a08dc06f0a9e150c08d814d0bda30dc8138f85059a09820a6c0cd00de003480d411b80de046c0a681ab8bda3f8a0a6c5a100de167415e800d1902080c8098c848237046c0a1c5ed1fc601ba08dc0db00de0a6c0068c85191e320408d837f070a428208dc00d191e022c03780610b3a16840608fbd0c26320c377863f1fbe0b0206dc06f001a153c2a1859d0b420af416082cd202e0982037c00d0b3e16840378c89011e04f40178c1d001a01bc6368c890b42023c09e80db189204840678021005a103c61b81390116046c662903319ca325c26e8d37029a050c0af90071a65050e0308143018105361c08d2e828701843de411b801a01bc636811b02be40c4699411b881e01bc67d800d18da32242d0808f027a036c6248121186e3f9c2ff86fd0c1e080c04580610b3a03041bf8383035501be207800d0b3a01bc0a1806d2066325c84582f50b3e024c00685a102360534646411b8b3e024c2d0811b029a0034030859d190a317c7e28c93019a0e2406086130dde1a641c6909d05c20bac645832b06360f442268c9082370e3484e802f0235050e037800d0b3a050c17ac5f1055d050e207909300de024c00685a10286340c6468ccb019a17b409e80db189d050e207806f0b3e024c2d08143029b04f401788628287424c08b800d00c2324c6428c811fba0e24066838d213a0bac645832b2166001400481a6822f167c00680610b3a0e5483f909d005e0bac7bd8c8b190a32346408c83007a0cac06680750bfe1bf431d851880df003409c8ff500de40cc63c85ed177a045c6a28ff500de40cc63c85a1011e04f406d840f186e17b41a9811700c21674045814301820dfc1c183851f1d050e006813920661fdc0a184dd19d5050e30786fd0bfe018462e8039107101be08b8c250bda01bc0ae8c7280df103c7fa811720ba30942d0808f027a036c61b85ed1a2e3fd482e840f022e309404785ed186e168409e802d019e036c037854f0a86099417a814d07060e140a1414da01e022c2d0808f027a036c0678c370bda0184060860f0c261bf437785ff0c4a30ac2f28627029a319461e8839824201c2313c08b00c2030430986ef0c7e183c37e860903aa003409c8f8b0a062b6c7ca81a9069e000c0b78243013a318c0f68c168bcb01846348c4315f232fa17ac6271946219208bcff5081e003409c8117206631e42f68c37177a0d4c8188c790b42023c09e80db019e17b42f2800d0272018417a808b0182184c37786250fee20e426e907920da317241cc061187e215c67847f795f631f217ac06119da31d46288d53011204841e8909e822f003408b82af071e33d208bc40f1fea417468d85a1011e04f406d80cf005a17b461b859d00de11347fa905d081e346c04785ed186e168409e802d019e036c03785e500c220e406086130dde18946718ff5081e417468d85ed10721684047813d019e153c2a18265186e17943fb8117201e075417a48398a86152c25a808b1aae31d46a98fe107a220e217ac5430a9612d40308cd91f16127457f829d05e9045e6828fcd18d23f6404581168fef346c04785ed186e168409e802d019e036c03785e500c21fdc4f98865011205cc7f08f9480df167c2d081d300dd346e2f2800d0b3a324c63c8c8f1902346c22482ae9a37022c0068c85019a425a688c5bb140924ee49e893b05422542627cc731a22313a68bcccd18ea3144688c2430242000267ac00d0b3a11341574c379f7242223fbc2e90702022c84985a1011e04f406d80cf0bda0184060860f0c22184c37e86ff0dde17fc2f386250c7e1fdc61b8ce398ca30f47f7906c986f1684047813d01b6033c2f6806102e6004c01c8c3704863e423fbc5a1011e04f406d85ed187e319c3fb8cba992f412c8318cde8fef04847f3440f801a04e42cf85a11fea1fdc6448d37011e04f4017840f09ba30766988863871a0d9a207c40f0fef3fd460e886320661fdc64b486390c630743fb8c248c4f1684047813d01b6033c2f6800d02720184045838509ba32ec61f8c670242090c08786270db2185406080c915ef3ee460f4865801a0abc2d0808f027a036c06785ed00c233d46b08c2b01123e1c31386d90c2a2bdc0604863983a167422685431fea152c25a905d183a0034030859d0b3e0abc431809306ce00bc17082eb1ef6322c6498c911fba0cac1c485bb063a219434c86ef0c26030406485f51831218e7fa8c1d0fee218a66cc5a1011e04f406785ed001a0abc63e907919ba090c08b8af781922bda431c5430a9612d4006859d192632046488c790b7612740488863018d1fde2d087f698f300348344c1d98f203147fa9033192e17b42d080c3027a00b42a785431839325e0068139192642048044c79801a0e3c06181390b3e168463c8d43191a04f401681d319d613748408d4498f3420400682af1fea417406181390a9e150c2cf85a118f217b409e8265005a033c06d81d300de) (q (ReplayFast.packedGroup 6 0x3ec401a404d8dfa18b201ac035011e168409e802d009a02062cf85a103a5013601a85a1011e04f400c80210252013409c4079801a2fd2026c079001a30145f684dd1fea305201ac081009a323c6468067070206fc6428c89190e00345f290331906082c7e2806d01b601e463f8019006a012c02881d7023230646458c5f01960db40ae80ba809b02a404080c119f600345fc903319ca34c403685a70b4a036c03c8ca703ee01340258cf900a2075c6248c27039e34aa060c00d17f240cc03685a70b4a045a054c08100da0b8405482e1059a09dc0409033037e325c0ac8fc500da169c2d185a50b420b0c16f80db00fe01e40fb801b003201340258cf9018204640e18241209e19fc35e8635023634146288c2d1836050448a411b8b3a112408d41c380da152c2a1826f03661334255411b84ee056462b84171f8641ca08cc06d04a60462060c2e1010201b42d181bf0b4e0b7c03c804b009a006c03f83252066036c16182cd04ee325c0ac8fc5036206bc08d84950482094c803904f0cf619fc33e86ef0d7a1b6434c86350c96315c0e18caf02e203020e1c15903860e0c20b831d20e90b861668277010240cc2d082e1131600348038f2285c300342ce8c1508920bd2166c081206606fc036800d17da33b466f85a70b4a036c03c81f7009a012c67c8051187e307c60d8ce7039f0df40a0836d122d06fe040903300da169c2d281bf022f073c08b821e837f06fc11042af80620c520e7c06d009e01e20dfc00d05b22fd20d0c1750339046e2d0876a822f3e5c0fe4081823602048039069001a045c5f240818236323c04580811912320484981a1190a00345f285a70b3a16942d080db022e31fc64181f703ae24ea0d0cc89055e32140328c9120be00345f280690586036c63f81cf1f2e306208dc081023634c48188d33082e00345fc80db022e33ec65385a70b4a33940fb81d7128901f6034804f00f9046e2ce844903420204006811b180a355c6a985bb022e003460280db0599046e0df81a101020034170811b06a2045c6064351870a05642ce84170b76214c0548087001a06ac0b2816b027e053c2278bdf087e034c35f812f0d0218da17ac00d17da3c8c7e18c0c85c3424c0ac8087001a153c2a18c1519ba35840348065082e04c406d824104ca32e40b2816f027e069432086bd0c6a420c09741bf834202048498159010e003416181bf180a33346828d5300d2036c0328f87195e073c7cb8c2c859b32bc68285a70b3a16942d08ced03ee09dc83341bf8102068408d81bf0356050c0068f23181a16ec2ce89ec839f07740658f8a837f073c161909302b2021c0068c151ac201a406d8f87037e3e5c61941d195aa12e456941bf9972032c0ee81be839f0244006859f0b422fc406d81cf0036012c81081d0839f003479b8bf08237020408d41bf99ba01947c541ab8122169c2d2859f0b421a540e741a18b3e068404885a103a6008c80241a18102424c0ac8087001a06846028ccd19da01940b98277028603066768d050b4e16742d285a103f630b40ec80cb143a06fc51086470dfe1844060843b0892354a0d0c0810b3a112408dc1ab059a046c0a1859d08920034791827706b1046e13b80812126056404385a70b4a167c2d081fb0342046c0ec80cb143a1e9450f841706a2335406081730c2d068600685a11e4606845ed42cd84ee1674224800d0b4e16942d08bf11a16105c06d81f7193e28740ed8c2300963e247908f43188633fc68483c315dd06ae2ce8449212605640068bed19be32ec67880650706105c0a1800d17da16742248cf1010e307c06580c10c2a1b6435d81ab02ce113c22b843d19de0f2467541ab99f23cda0a1c04b1e6d046e2d385a503f616846118c2f082e287460d80db809e3cda040c0db001a2fe408b808081b71684040859f0122074c0118ff501b6046c08fc38f018d046e2a1854b096a00342ce8beb182a300479190031819045e2d0859f0122074c01180db803601e205dcfcf0139020608d8ff520d2150c006854b0b3e168425a808117f234c46628d2f1a6e01a424e84dd01b618ba040c5431fea152c25a811b20d2153c04082650b4209dc05d8ccd18ea355c7f08243155102ee08d8ff520d2020481882770a9e150c1328117082e02ec6b0411b9fea41a42a78543010209946728ced1976319c121854b0a8633ac25a8ae1082a2b5208bc5a102622a9c57882d9116e043463540a98152059206dcafd025602a449a40bb89ba423a054ccf900f10206035854f0a86047c793825c80df0144040400d80de3ec4054800d059a01ba054c06f001a40cc05482e11f7218cc05d8d1f0d72306a05dc00d00de0b8407480a9011e01b42d0859d0582031c1cb8259022e31a40af8d0a815301bc006859d0b420b0412c9033022e3cd48038c78801b01bc0d5811b0126036c08b80b3017601bc006859d0b3e16846408c850286320c15e82c103a60b0c120803101520d9a0a1c0db001a046c03781390a96150c8458d27096a3f747e3894b0bea18ca08dc1430235053636c861e8237036c08b80b3017601bc00680610b3a167c2d08c81190a046c0488f9f03a6075415e82c102da3efa08dc59d0b3e1c0c63c411780de046c0a6811705c20b3684580e8829b053403741178286046c06d806f001a01842a58543190232346428203022e) (ReplayFast.packedGroup 6 0x23c39787f10f9e08b411d865f0cd2208c2b8810d048e379c13b8de499bb15c47b44cd98c961aba66ac0170052065a668c027023933362ed85d09997005c014819c998b19f43834cbf82fa06c265dc9cd136e0bec4d643d38a5e14cc1e94183830606142ab4caf82ea06c2653c0ad053202aa1c2c38505d212741914ca381160e0c3334c9f83d202b264bc283027532462b385be99170b6410e4c89858e1a143438f750dea3c0a2e0c5c10de1321e77c8e8b093a3bd2642c4c1090631fe78a858498fb11842404c79a10a031c0478f5098eb2f942704c738a5231b62fd86f898d704840938e2498d309a42cb4c679c7a38fc24c8e1898cb105c1aa4705819200dc0b48455074204fc38246bf808e1afa30ec333078601cc30e80fc98c7179c300463180c6427a096c157025a18c40884c5f83b205cc8124c5d80ba00ca62bc57d0aad314624884f909f602ba627c20102e2075c0e04c498712125c18e4c4385060ae261fc283039530f62708c37853606e41424c339ec21a1a617c1bd0a0a3a5a616c2b1045e0a12615c96b09822592613c45f08f904262ef85b4820b042400c8104984b14142df4c238cee1b5218bc23d0a6a1202187c30f003a0c5a36bc6d70c8e077a60ec4390831306611282a3048d0bb62a8848d0916017417683108c9f18ec32746738ce63d8480a44e38a0a138a60bc46909d5305623680329823157c2c34c0d8de6161a604c55b05bd3016045808909c5300614885b497fb402c16341e1842e07825fcc3af08312fd60e384ec97e3071c1424bed844e09f25f5c08b01122f8a5f2c6f50da92f8e23084e497bf08b4152827e97b70a0c160400980ca1a747c68f991f3600240d34bbd811a031a57fc019032d14e6320853895fb015c0554afb80b2067257cc31d0fe601d2579c55b03392bc623784ea8087032c1b6804301752b8601e832b063a1fcc0394adb95b63ab41998ea895b70cac1978eaa9553378c24e8dd69443012c0554a1f81c204724f9c4fd06f924d6237851e868301441a0491782ba090c08746eb89e61baa48ac34500fd098e1a18262916f00ec03a42cd88ea0b32432c4570751218e11082d785ba0b5c2da41f9871e0d141d341f383e607e242bc3cb0221214e0b7904d1f4a069241cc45502d51fde815809a8f7b13d427847a59eda0b123b5c469091518e615e82bf052618e2382c36901351c0e168822082d311540b4470188ae3d1237fc27702b204b237ec2bf0c7308bc7a8419182e2070431c81908def148428f86ef88de13c2376c2e306351b8e1cb86e28dd711a427846e788de12c2371c5cb0a411b6601681068da3089c13c46cf87561aea366c2391eea1b2634282c48d8f04447a485ee8d7f0f0c07e414d829a17ba35ec0751f4a189235dc5f70cbd1ae62e582bc83f30dec05641f583f216cc0fa46b78b96112a35ac4f50b69067e016819e8c07180c03846ab86f202b2351c4f703f51a8684680748d33195c16342ef85de0bb42ab45c58b8a0afa324c5d71e5518e631c86488d2b19247fd862484c7164426b413d874e04f41d1425b84b6152413140078116001a05dc08501751a4e0328f94800b019c0024691810a40b2346c08515e51a2e1048fd48d030034791467f8ab23cba03ac06100e901c6030807080ef018403b407380c201ca096c0870259069603281a4813b021404e409f810a027a0e0c089038104be043812e8267021c099431f80ce0c7a18ec06706390266042809886af022c1ab431b80ce0c6a191c06706450c860338320834f01940d341a980ca06a2088c0630221044e0318112822b018c08a410f80c6043a1aac08b06a9026e042809a8cfb1bdc375466d8dee19b233bc6f70d8d194638086508bd71bbc2f546398dde18e2333c6fd20c9196637e86a08caf1a3434546558d1a19da325c68d0ccd191e34686568c831b8c367463f8dc61b222fbc7050bed18ee38286d08c6f1c1436646358d021ada317c6810d250ed636c83b48c5b1b6435a45e78dfe179a313c6ff0d2114e637685388bef1b9c29c43b58d560ed2009c5f7002517ce2f980128bdf17bc00945eb8bd6004a2f3c5e7002518960328cd08c3f035c0318fba8c2f15647ae459b8ab2166a30ac5591e71184e2ac8f3a86bf024c1af40af811a02ba056c08d015912362ad848c835f01b40d7436181260d821b2c09306c913b62cf84ec836701b40d941b180da06c20dac06d0369074e04881d2839702440e541cd81220732308c0911e3117562ce85d48ba716742e945cf8b3a173a143c5a1050d17362ce85cc8ba316742e845938ab2164a278c59f09e101fe034807e81570234055448b8ab6122a249c55b0925123e2ad848e8923156c24844ef8b3e13ba275c59f09d516562ac85948b3315642cc45978ab2165a146c5a105190a262d08288850b1684142460f811e3c1a09bc08f026d04ee047813a8be30d3405440818122020219fc051067d06de03681b68bdb003460a45e5801a30322d1c00d181114660068c04889f0034600443f801a2ff221ec00d17e110ee0068bec881f00345f54367801a2f8a1acc00d17b50d4e0068be486a300345fc42f5801a3042170c5d90b690b7e27c85b4859b11cc01941cf86f20e8a0e1c6e30ca906fe0668fe6827b0dec22d411b89fa07da08cc4551e79045e0a780530211030635e867e8153)))) (q (q (ReplayFast.packedGroup 6 0x3d7421b87b70f5e0bf41ed8ee2886f1a341ed87151bb104ee0b1870c809b35d4034844f02760b54026413b864a1c047c24133819a01b40358e3b1d0e3b641018f76809b3c9c034844f064a01b4035805f1fda2b6c0668f8510ae38ec743812101a206fc10185ff0c42013448b8ed91a6e116c22a813b1de6394c0ad80870c3e199c0888241086e0ae413a813290af0c94062806d00d6049c1998e371d0603440df85ff0c420e9c0358e3700da3a0c48b8ed500d2113c22d845502763b94728815b10ad368e0a985b4866b0cd469c4d7b8042080c10782091d4a325c747414b800236940a54731811205cc2f3414b864a34dc034814b08ae368a140c16304e5052e034806b1af6048c39840fd807e050407e413b8042052c140813a9b4b3544034806b1af6115422b8da50796368a6f6c0c506f60e8a41ac42f018a01ac034802500420d9c84e8f7b07a21a0441a4de78b1231b42934d7388ae35d26b8c1dd013935be233848a9a971be42c447b387a21cc20cdc489033506960b781a486e306f477e41018a12127a000c3250002010e062907a801b158c2c34001864a01ac6b8800d1aea0004195832f1cae010c6f78e3902020dc2021cd4b1f0e00066a58d6f1ae235cc6ba8325018a01b403580011d0e37cc70c8333066e0f2c0808e8300863a22000cd711aea0034192806b000231c471d8ded0666040471b83719c16116a000cd4b1ade35c46b98d75064a03140008df915b63ab4080833707963ac4021c7b3074500066a5815f1ae235d40068325018a017c0118203000204947038d470202116c7058ee3027a0dc41d189f31bb23bbc27a8383039a010c38ac1d91d3100061018d71019a352c0af8d731aea000484a824118361c52390cf790b091c5600683251c0e351c76c81011bce16d41678721018a0e8c27e87149bcf17842ec82be9ae735c46a5806b1ae63b0c7c38e2a9ae7352c035832f183638a26b8cd4b00d235c46d1806b1f0e35f26b8cd4b00d601a441f8d7b18370f2c3c0483f87921e023d9c0c500d2008c7a68e0b1e560de40ff87b3107e16d48438c1b087920fe25b858f0bc2176441f880110863bfc636899085ab178416a85b49adf0c9406280691e8a379c7028d7117ba35cc1938d6f0442382c71fcf8b074d38166f38f45064a38fc195832f1e46381469b82211c163e2e240821e9c7f352c0358ded1c7e381a7c4c3cb0e613e1e1e887809c7f0f2c71f4ee79f0e3b8c19b8ee69f0f0ccc19a8ef49f0b351c1998d389caf3d3469d4dbf84123f4238ac2170e291ffe10b87708d1b085c3ff4603819a01b472b8dbf00760774301868c9eef057484a4101804200540a881009edb15f41354f698ae6164a7aec801042e1eca7a9c5110b9d3d3601280150ab60c4a7a2c0c500d2009484e85f18be214621e9c3d3093d0dc606283710745352e6f38d4a9c17009400a831309f20c42704c6f31eea1d126a5c0691a9635c4704806b1bda35d42298e07024a1cc41ed872a9aeb0c9469b4d4b9a961e246ba832f08aa115c7054f3d818a0e8a6bac0691aea11546a84f3b8bee1bc279cc3cf0e613cde233848c9e6b136426b846709213cbe22f847a9e57122457d44b39eea08fa257c4b30a8a12ba791c025002a156c1898c4a9a8712246a146038c061832790c55f0b790d5617483549e333f943794f07831a120a57cc6632029000e008800315f1185e2b986169e07108c3c44ef98aee099c67746cd844a1b32570c2e315c13a5e6138e8b8ea608e271fc1250e61379e0108015020d20860b5829702cd1f4641080f50fa124d6062806d0aea12c449a84b2980316846004de58a1216f26b0c2c51aaf195c38547419eea08ea386c7410e191d963898781021a1d926a9c06d1a8935463c48d4b88461df26a2c4670961350e00a8023033934de06283a6800b00140d34d33845e34c614882869a5f0b8c193831a817f0c7405f81a69a57012c03d45cb8a2611bc25545238b96148a68dc37505d60d7a616c57b0b9d24b60bf81ae92370a4c2da42f385e6155a451c63b0cbd1f2e82082648e970a3c61647198e321d2c43980f512591d2e07880f711b51c66451891b01e62a02386c70d0e5603dc38c47418f961d0407a874a8f9703cc07887ca8d5f1bcc362847a8d5b168414785b48c9715e42e645378ac2160a240c5e11e990c5e17e8317078e14cc29b84810ea608ea18bc6ad0d5e18fc32583169a2f0bf4685c46108f533362bd82b5199934262608d090c7e11f429785350b0a3ddc11e4d098cca1be411e85310b0934162af858299db119c6764d038a06118c26f4cff853213f405381fa99f70c14185803299f30a8c16346ef812602443774cf59b0a39d41958e7699e339b473c84dd1d011b7e33b86de99df177c2ca4ced8996122a3ebc29b0b9d1d663eb80f70eb133ae78585be99cb024c04886eb011a00ac00b84f519c9339e28085be99cb0df41cf831299c708ec32586fb0b0d337e2ad84fb0b693346046809103f607d427d8cca904713042b28f168f9f11f43a9c63f0cc91d3e11280f104751d16112823a8e87023404781548e5f118423e47118e220a5c38dc08d004e005c047810702a91c4638887530e8a10ac3f047118e221d0c38d80f70e5d1d0e07980f10f9d1c46388874301ea1d3a3a9c823085610743a94823804e005c0808cd10122) (q (ReplayFast.packedGroup 6 0xbdc63f4f5d9e2a160a757ceaf18f93d363e7823e9e8b2df420f8b589e7b15642d0822f0aee155a6d4cda903993ce6519841b14693cae1d78a308bf317e42c24f23831a0a8c3664c7f98fe342a78cc3af16dd3bde1d58b9a927b063449e4b5f883a10a45af4a75883a10a453a4ef381ea345a6d4c46d1b512ece20e84231765246e2d0891a96cb10742148b649de308943748c0c973f10e45cf4eef883a108c5474b5d883a10a42118b5c9dcf10742118bb69dcb14ec29f84aa8dfb04dc37e82889147228c11c4edd845e1d2c158857704ce06fc12e46cf844a1b3a60ac493091a0c3460a4ed585363dc275dc2f315853abe3a9823e9d4b358470a4405880a164a59bc3dd07e22cda74cc461044a15ac17986650cbe18fc2fb83bb18f93a5e0c68e4d9c9a3c12747c5870de61b147ba8c7d078a08fa5a3c1bf168d3a2661b85be9d0f15cc2e64e83831a0bce112823885e30bc41794e71851e08bc15882869cd31d4c11e46638546198a730c29b0589396615b857b0ba1395e34c870a8dfb04dc37e4e53957a0a8c5be4e518abe159c5e74e4d844a3c62611c4c31845391e2ba84b49a2f345c2c34e3f871a426a71ec435172d38ee14a81089c6f1b5433b8d0a9677175c59d4d7b854635ea5f6c02d03a504a60948bec9c5300bc00e81069c4b03d411d4e238ab217742da4e19842a0b2231dc63b0db538562b582a30b7d384e075812902a9175615b85d4809b118c2b0804c8bab15ec2ea4e0b854226447b286d0830b15e425a4177830a05dc2464d739ae61c1a29bc4bd0a6d38267b585be9c0f0c2467640e181c204da702cf190b11198e33187449bf313042944ded8992119c6f64d6f899235ba6f9c6d31bdf1b742934de58ace37926f6c575095537767b0823e9bb710cc21a8b669a2f12cc3794c2388c2308c68b4ba188722e826ecc4391d75372e00e819c9b6b130478b41098ab20422611cc2309c936ce28284c105a936a60bb84909b4b0c242484d7f8a0a3e0a6bece091e0935ee5fe8f049aeb0c340ca84909ae71bd44c84d718a1232423e4c0010f912f965f284e299b3336411f48078002201a6a1c4c31a2d329e1a184ae992705f40e94b3b8ae617421f5c3eb07da0f6459d4c8f87c22352646c4b91d2d027625d809c8203159c080413389ee04ca07ec0d301f9320e0208d708e630194398412d81ae04b260ec3af18391a4601b8690990303848204c278972309a33fc5dd0cfd30b6043808b191e32340448c832066320483f8c930a96150c616483580d2113c062859d106a11342f249ab8bb626aa60bc4f3182d328e2eb8f68992f175c7b34005893a0012635c08701122fb2616c49d096a1e4260dc54905092d2e0c681e296932d243dc84f30f752d2627d84f710bd2d1e117825c95b715a42de49b38566173a4d5c2b5185924a601680190339245e23484f3091923362968c6d0b1121b6066800490af0b8c18f40058006001235bc3970d6d214e2ec85d0907f1074215842912511f46437886d07e221da3dbc56d0ac615a45ea47b3883a10a446646af89861aba3d7c4c3097e131c5e747158afa119c255470d897a26ca382c9b10d5f131c4fe468d85fe0bf44d5461f8972130c2608b4a8c072d2425e8b4687c7039c78743378aae0bbc238803285ab157c7c085bc839f0b0415f828f1ea106fe0be81cc827b23ec485818d11f904ce0e381f681570f7c1f183e9170502762b0845f0d5e1612026cf3b0b0900061928d371ae60004026813d064a02ac197806b065638e47058c7700d20d9c16a83311c82027471281331b6a116c6a18e1503ba059414c875c815701ac0348d7d1aea115441f8d7e808705240554001864a010c000419b9f32069a0a5c197092104ee1db8556800304ec00081210e2504ee000813b009a048c79c413b8276013419280c5074e01a422a87b31b5104ee034804d00020c9409d816b08aa36a41e887d0827704ec69b413d800201a43898d73027a04840918d9a827b35cc026806b00d235dc1978e2a826703140e7409d9c163d340628e3f0441017e0af83d1022101366b9814b000201ac0268e2902420c947618d3708aa3e24762404d8296000419280c500d63c9c0268d7300be31ac7568e23066e3ac404e83a108aa306c757409d80d2113c09e8dcb01920da404e8601209a350c730409d819201ac711806d1ce200e4010860b013602746a1813f0282398472681db1af63a3c4298c9704863a9202fcd73064a0134000814b00d2113c09e819b01a204840668325018a01b402f86030c3e1c3409983371d123bc410181bf0bfe1804310860b122e3b7416787050d1a3bda099c121019a0314036805f1d0e04cc7778203037e0b3c2ff86010c161c143468ef28e1b009400a870186de0c4230fcddd066e3762301c19b064a03141d1836f06d20484066803900e217fc30086210c16350c30182030c3e3ca4380461f8046026c04e81411ae207540ec861f1c8e30fc72c470180be376c6eb868d82be328a0cdc0cd007201a4227832500d600540118e3b024e0cdc0388e3d0c02182c09e8db31e7a0da404e81d503ba066c709413d9e9a031400a813d06f2329a30fc06b1c2639a40688916809b052c192804d00863b9a026c14b009a000221bc217059101367938325018a008c0218adb1aea01346f683a309f213f427a81cd0276) (ReplayFast.packedGroup 6 0x15ac52d4653886610d447144e188c213820f1c18d0ca6078a335c42308362dd2123c66b0dba091c60d85269eb30bcc3a9872e9e7b089477fc18d1d161cba220c4410a59394e10b8eff1ca60b1277acfb1192d3b9e619823a9d770e6406347cf847212dc3e74eb5831a3aea646c22519193ace2b98fde9d47122c02e81969ca717ec3444d6f86323bd269bc5790b9d306e280829b192d2cfe10b8998966f085c4ce4363871a0d8a392c5051f851b667d186968297052c11ac2350b1b108c20d8a7c846b29fc20e8a8e8297052c59f858d029608d42eb8fbd084a108c4db4337842e28ca11bc0ad00ae055211ac725046e0cdc11a8b4c8d8328cc58485051ca508de11b8b4c8b8b33ec24544058a0a385211bcb3709f208dc392858d080a0c2460d4405880a106c2118b7c880b146c20d84231e7214145958b77161212fc10b821d1d6908de7d4858c846b052c2ba8d5308ce0a4c27c8fbd166e381c246848b046e0c1c7f1823502ea17142564337829615d423382931e7a0cdc36c8135080a1b042d585951f56093c258440588ce3cf42ba82ed0b5610125c5c1bf137b093c1424337852608bc5a2846709f22cdc2458307066d1c963928b4c908f0afc143472582963ef42c787250992163428d8423108d212610b8528908f087420d8f3916122df410b85051d451c962c68725084a108c5aa47258b1a052c2648fbd0b1e108c28d821d161628ec5c88b8b042e1424751448f8616123a2c6c58d0296175c39245df856e3eaa2c6c14b0b1a177c392cfbd139610a44de458d8b1a2d3236cc22f0aee3dac2bfc0310afd16360a5858d1f4e1b6420e8fbd10922cdc77388470e4a1414759458d8296163459fc5df1f7a2d322c6c58d16991b066b78305076d16360a5829309f22cdc7de808f139610745d98ee7148e211c58a8505042e34dc759848b091a0c1c0c386c10b1a3f841428ad105361b322c6c08f166e211c69b84f91f7a3acc2458309167e16341f988ee9d67291c58a82170992163c10e851b1d4516360478b37108e34dc5238b15042e3ef42c684f9026a3cf42458307076d1636264858d043a146c7594c3d8dba1b6c3698f0b0b7a170c2978c3c9eaf1b7436d86d31e16138c61b8fba9e77108c2128a729c7f14142b585bc8297052c5a64b5d88ce123a5a6cb5d169902b605681549b5314142934b4f803600c41884b4d969e109420d8b4c98af156c2338c56965b2c8c2128b2c9a6f11b42358fe28e4b0a4c39284f9091612341838f591fc52036000880c98eb31d42c245378ac2118c79d85369837122c249846d032d2cde27c801d01460c3471f4235a06e065c11a8284915b08942b282448e4b154c2368f6a8aa3108c2a846d99392106c4e5423781860e9a0a5c237029511460008724846f22b47de414b829608dc22845e3811e007c7f84551883a2ed211bc30d0526154411b8f6b026a041a11bc237020d154618686d888a3178c0a5830d06120c1c7de84f90526114436082d318361542360c1770399154614987430afe34dc7f144518bc63ef416d814b090a12dc14987430bc60c2418683071f7a0fac169855109ae0cdc2a4855d050e04d422843378afe3f8c01083b7066d15fe01683b71fa1154603681bf07ef3f8414243378ab63f4419b8f4700da147c25a43eb8aa20fac1fb88df01562dba2a8cda9166e15fa228c14b061a0c242018f5700f604742a884510d821bd42c184231bb7106c5bd445188a2108c20d8ddb16f93d5e27c85e302960c24738874b026a06fc7e3857d039a135c0bb4da996d22e0c1f28b2c8bc7178c7de4b45811e00a47b5414b9f7a052c456c5db02d515fe5a283db174515467158e7b1b3637fc75c8243024222b20a5cfbd09f20a4c7ab8e070bc6052c71f8551014636a43a5857f1fa2065c248855302923daa7abc4f902963d5a7f3d04104b53d5e7de84f9052638fc04680a31b5234dc7f185e3046a0b4c1424551852615442aa83b7092204d47ab414b80620074235814a9fb315cc1598fd91fce325a7fbc4630a0613824acc4c712b13fc6143828901223f827f7c08f01220a227f3c39708890fde1fc83e107ee23127f1c2931fc200cc09a8f6a9ee30a4c7db8135052641047b84fe1846a08dc0194e3f9c7e0df27efc5d718d13dc611782b70af63dc41324fdd8b56173a7ecc5db056617427eac2eb06c13f462ad85a1046a11b42ab4fcf8a0a3c82648c4630a1a30f46484599899216627e6c5091ebd3f2e6b085be9f8f0ac411787ca95b710e456d4fc58a0a1bcc37886d31e16138c2068f209f8731cc4c84fbf8a1212f42934e53957a085c7298ea49c0f13e47034fbd8ab613e448d4b4f96e6107c5a74fab8aee08bc1498faa9bbb14142b485be8ca737743294fbb8a0a137c29785be9f6f08bc15b82869a1308bc15b8284990b063464283c51a113ec628085289f570a1c1428135037e1f2a7d4c42308362de27d3cbb317010cde2d08033046a0cda5a3c74b05622d1a7c8c55f1f213e6e17583649d0f175c7434f99963229345dc8ad71f2f085c7cac18d0d993e464c88f8f9e2e1bcc29a8fe4990b06342608c851e0e3e2e2988e8a9c7b10cc71e4f89831a251a7c3c0f10cc53e165278e8315b13e062be84710aad3de60c6894e9eef10e42198ba29ee306fc1424f6b839a3d427b4c18d12893d9e2a982849ec3))) (q (q (ReplayFast.packedGroup 6 0x91c206822f0dae11844668a33141a285454d841a94b739344ba48cd8982085c4664a53883a10a45b046d794ca288c74b8aaa8aa3294c54a44ff94763a5c561440d8aa2091c14984ff081a1b5c52d4a41883a293236bc4c105261b5c2c4841d0de6294436985051afe30dc27046d788c2130454184c1042e1b5c35dc41d15311036260840d150a28ec5c8858d831a3e42206c58d081a28fa2c6c461098210345418a8889ff1aec20e8b0b09fe288a2a8c2470aa216345208a5b883a2a546428a4c94831304230841d1482283c2c486f30d8a342c1dd841b1ee2285a520c4610982085c541841d0982052c2ec8a8b0ac6160c37c86fb0bf6195c29485010a062904549458d8982296c5428a3b031a381429a858c94b7118452d8a33141a2a6c20d8f711429296e23084c1042e296c541c18d0b19296e0a585d914f6158c2c186f90df617ec32b85290a02140c5418a418af239842e74551848e1304520841d14ce2c642a88a24948313045328b0b144615460c68550946b15f4256440d8982341437c85fb0de61b4c2308db30a0a14a426f840d066d1aee58e8b190a0a13047c18d0505361bcc35d82848daf14146398d0489ff2c245878b570982157c2828d05143214a40eb8fc4848f2b74123822f09fe25ec36b8a2b89fe25ec230841d17360eac568497b96de28f45c78ac516f60ebc56d44ff952e10745434247848e13fa366ca6514b22a245b98a0c848f052c0b182470d9a08bc45586c38d86107458c8bc315ae0a8c7cc48ab96162e4451d8a8515861b3e10b8f228d9b052c117854902c619f434186c3083a2c645268b41031a085c17e84c30b86120a361c41d15291a0e5858b3114762a1456182170986063475a86cd0cca0a6c2fd8ef4848f052c0b182468cd710743614247829608bc11182470d061074335467d8bba1004634466b88c21b3c1cf866b1482285c5bf8a51075619f2335c18d0cd61f3e0c68b431d322aca367c39f0d851a0e0a5822f04462abc20e84610d9e290450b868314551b3e361818d0d9e2acc45582fd01ea28d2367c97b1eb2130c59a46c388c22a2c52e8a710d070eac2b88fa11a85091e230814b045e152411182470d821a0c3618a9b144628c451f8a150cfb19f428287071c291b0e23086c10d06177436184b70b2610042618ab08d8706342308b951eb21cbc55d86c30ad20ebc2fb468394f6299452c8a8914b614141d78cc51c29091e4a084610bba1f3c1238593096e2c041e2ca7b14ca296410b83af0ae217dc34186db0789091e20082470d9e2ac40c682170986170c3974ab188c22ca455f8ab0848f118453d8a5914da22741d785710986043437482468f9f118455e8a7d031a1f3c7ac840109862caa580c18d0f9d1b3e5838b0115560ebc26186ce972b2a2479e8ac697071b146f74b818986085c2828b570a512dfe20e8a2496e70a8c72946c18d822df2335c2fd0cd51b3e2b886ce96c7058c0a54b1b873e1022527cb8f0daf10745e0452b85262c6c5278b9b042e15a42828a97031a14ac2df829b050a06e436b84e096af141461e840d1ead2c7e6ab85be962b15d458a46cf88c2063411286ce962b177420084cd0b252b7656e84ff16232c4420e841f16ad2c465bd842916c52b760a58acb073e2036406841d100d2b6e230823c95a32b647ef8f8495970a4c5a28a8d02952abe2008eb289ff0a4c0a585a109fe388a54dc3ad1e552a3e1d68f18951b0e6c0634a7f986e0b12529cad71d2e293251ac18d1cd231f2508cf8b08f9278e28282170a5616f24a3c9cb083a278a35dc1b90da613822c6c58d08f919ae7458c7c847b063411286ba829708f40a5866b128e2dfa335c14b047a19aa2c6c63f1a951546508858888371594778423d883608f42c68551146a3e245d9841d14a6158c5ca4a539d1e291e1df83c11d5d28d620d823d1dde16322a8c23d0aa116365c08b83146a29fc5238b688837108c11e8ddb083616347d48f3916ce291e0c684610982290e2b18f169433160c508cf150e5d27de1fa83dd11c9267e0c6897a8f9f1f3c651497b844a11841d586ba847b08f47d8814b16fe08f47d8814b128f10745d748a399d61b6a2efc2a30a0a3a9211ecfb1047a3e9a2e1c6cb0d8a195c36e83c5858a306c294423d9f6227647d885c31dba11847ec85df047a15a41d78439046a14142de87070cfa25ea11eca8f148e2e54568818d0ad208945b98461075617dc361865f18fa0f1411e45df976e2b7452945c39f62177c50c8fab0536267c52189f71422251c0c682170a0a14ac2e185bf081a14c44518fba9423284454682171ac12a3654d8ddd1519290e5238bb71fc6085c282852a943311845578acb1422294c5238a43143214141d78e150cfa1c1a565c21716222c54282852b1c2a2b6c565452b8e1217ec2954b1588c22b7656e8ba5157e2a6a588ca8f15a23f447ca4aaf963e2c545888a69155e38fe2b483af087238fa7f1cb951bba2eda7e8cad105462eda55fc18d044a0ebc35dc5710d760bca367c5f70d861cba2efcfb108c2177c55f86cf083a291a367cfb108c2177c55f8eef083a06345ca8ad105e615c43674abf96e629fc5b48abf1fa20ebc7efc571044a1aea7e8ca351d062afa712c2251c493f1e0c689509f63106c21189c88cfb08942b8867c9c7f08946628e3e833f01640cf4a5b8ad2) (ReplayFast.packedGroup 6 0x2dce4fe8f7912d52c16582852c84ab130425e89f882ff06d40d8825502fd035e06b8110825f035c0974b6d9f5e0d4a5b2c2e907020c725b1c03700e509ee116827a96c313ec2454b1d853213dc7114a1188ce1324246469382fa06ba008c01900f5002e00580110d2501962798b1c80c7018c03282488e8303d43a047098e1214bc50847099f1e161236fc1ad032d14e617d85270dbe11ea24fc539093d1906320870889bf37cc26f4b5786e60e925a2c5dd0802164a436c20310d92d0e14982870a820a24048891b09ea13f47b14207811e081a5a0c06120f92ce6048808d03ea1d7a59ac15f079628aa598c3871a5d03fe3118fa301fd2cb61c082e90635187601c861c964f0b4c16585b496430b8c19383c306012c7623484ec9633033403a480188de2b723f1c80105461f8a589cebd093a3ada587c293050d2c362748360961703dc3a24b07844e09ea582cc6d0b092c0e6318074960308b414e824495ff0a445f84ae395ba071c7b34add89ee2fd256dc0a713e52b4627e8d7482670a440994acb8196320a547c4fb151d28a62d08a289587011419682e308f20f0c1814385893a0e1479881a8957f158c6064ab395ae10745614ab197fa1612557cee713252aae6ff8d9b024238aa2e0c5c11a092a860e981fc953f0a847e54639811a024c1be45e38526023c04886390bc5291e5238b0508522c2240cc41d08522062254c4a90aad2a6e596842308522c9a54cc57d09612a561b28034951f11b40c9848c82ef05dc0e94807806604d47f847b78f6e201a545c2a11c12404212bc2570aad2a167338dd103b63a52523c41d083e2c0a1acc43d148e0d62541c1d7058929c604780911ea1297652a8ed69483024c5204a5794ae3a446e681db1cc5295e52b81d703ba371a52bcdb903b2396a4c3c9870852262252aceeb0b763bb213cc1bd04f1238e234848d11c6293e02e848a948f3e7c68f81d9087505e62a981791d45290e0168afe94830bac0194a2b81a20442514c02d1e1d289e84e803493c73ddc5cd84351769267e2b58c1893270a841634985951e3bdc5bd48c7918e380a4bdc57d11ba155a479c03900e523c64c18993053a26a2152c2a520aa25c2477c26111d303942ab48e593aa10744f648e388d213c481b848c91bb08c446e46ab80ae1aaa46ec23300650a9615182a5130919ae2de866a918f231c71948c9854209e2463c1211b3d194e32988ef08722392460c8f3086223b245dc05b020d22e64ae83dd12bd037e336870681bb037406f8556915709a42ca489f8466097244bc4f1072a148244ac39506bd224e2b189e0900f15845d547cf844207da365c95b08522572361c8cd12e91b066b98f20866f1b0419b83f307b623b2360cb7111c20f9c599468396ca3d12335c6c3161916f6360840d87ba1b041fa88ba875f1a0c1ee83f511c50cde59e83df1191009600a802500d20c541a5402396c6008a11ec18d1e99008e1238023100e0ebc8068a4e8047091c11e8023045e10343668337083a0f743e78b9c866f0a4c19b85bd08c213043658a8916e2063452145bd88c229945878b07031a157c2608505087211f47ed85bc866f2c245be833709821c92206c247081a052c4a0839f1125103611e83af004608bc335841d08191b2e10b850516ae37e2360cb0707d222e2341c8d707d22d9a335c40d17262c345b785690872278a1d7c24707ae08f4011822f029617742bb8fab0b260a6c25b8683075e19ac52e43af875e1b040c68a46875f118414989c9075e063423e86cb0d322662411c41d13391b0e58983df1181008e149822f168a052c0118d08847b08f43618246900f290451d47dd89820a8c0c047cf8abe13041df8c7e8f930fc41fd88d48d871b0c366c6cd07ba0fd444b46cd94620fa444a46c38d9a1b0c2308b6d07d22372361c6c314f62aec0c688228d9b0f741fa88e9113e22a42608f3c8d87158c1f4889d031a36d2295c52b07e20f74514452b94620f9451343c5878a0fc41ee8b34878b2d9c1f28b2a847b0f1411e8a2b0a5508f611e8247078a1b343618a3a8d9b11843418893141a28fc5188a151c7e28ca11ec3c5048e08f4361823d0d061b0420e87cf07b60fcc47146c1883a29c41ed8a8a847b052c2ee83d7115608f411185490b2612dc77f86cc847b1a0c45582930d8208f41d7ca8914da2e04532423d88c22ac452b83af07ce08f44534683873e052a1e2c247078a29541e2814b048e2abc4498940878b091c1e28683083a23c2341c97b150d0f160a58247155e0f14341866b950623a41ed88c6878b091c1eb814b194612dc55783c50f922b2c1118eff0cd51f263e480010fba267c40543c588c2091c1eb814b194612dc55788071596088c77f83c514f9224e542889707b6224a542c3f307be28a2541c3f307be2ce252ecb6d11ba0f9c5984a57960e2e045b84a55947a29141ef889891e32dec5cd83df11e11b5e0dc86d68a572b8c5908bd7054614aa36bc34d09c9154652a818d153d14ae52b8aa115c63e5c590402380462a3227fc46109bd10362958bc48047008c0e6424796c6091c206822f0dae154452e841d09fd297620e8a84919b10742148ab68daf1b5c206822f0446091c52e841d1199297652e841d08c2285c260856508360eec63f4a5d89823bfa466c46114ba13042b28f0518fe1bcc1dd86e88daf)) (q (ReplayFast.packedGroup 6 0x1a8e14881c70d451c562658714961b0e545864b9f81223d02566c3cb01ad2b165cf8bc891633c147868e1491533f1c4b648a7914e2b1445883dd11512b161ef83f51599229e4538abb07d22b12476c5cf1e821742462c8ed11892f3672b8d70978b0f241e58e309763245c18484d6974715943904b9989963cda5c8c2a111492e16184852e950f35b40928dea94c302340fa48a5858e402c4c8489b85220a5415e45c5951e1712435ca6110d6226a43bc877170a03cc0788a8690ef237c43b80f7114909ee14e827a970713043844b7f88562432119c55304661712435cb7f124203d44354b7f81ee03c44594b6f8a9215042a7855503052b3e2b2855f159d2da64f18bc4842705841094101897204024edc20318bd18ce1c389da804711dc011424788ee091a1aac38106a90d66319835896c711bc5c84b1d8b3e2c725abc0c916c52cd601b8b7e96630e345ab4b2982462cd2578c3c91661178e0369084805700ac2f147b78b021eda28bc5d90a2d1dae279876a9557167c2ce85430a9612c428d48078526201a550c29515410e1610883848bc7005c2f147b78abe1eda156c2311f01035e0ab80d68427084c15642458cda0912346c5db0d191b862ba8d450dc23cda4fac4fd180123b6282850917a523165ea850317ad19065b883f511d9040622f8de50c820402461c5051706342a451c52109d5206645185268f9320641f287c8903320641f483f51651206646183dd11890e8622b83a0812b025440c8dae890f121c26a468d8d1a174248dc4f5123514be27989f488fb06343628f7517e211f222ec45d0a5e339c27649b1a0763042358c343075118de25181b48a2f15e422185170b9915b61848b8e897712ec2b08fea87a715b4358863707a51a362ed8f410b9d0be634682f9137d016e02d8e290625025604a88191c1e077470e42f999761a3417c89b08d1b1a3465d46ad8bc21ab2270c50509c11876069861c93ef0e0c63242d5896a12c428084b705a923d627881fd072a346a3d7c9e31799180e3d7860287c70a0c1f148eb89ee071c14881fc91a327a423089e4891f119c265848e87f3158c4eb43ef81560fbc1fa83f916d107660ec8dcf1b76075c6e443ef81562e8c05583ef16dd232e5cc843517610f6646588f511be0f6447548cf9556233c6f481271aed233e09281231ad5232e46589f711b1232e1f68c8e912f232c46783ed11a1151e2a3855504bd199e2bb8c8104bd141e03685068cbb1404032461f85ee0d3456d437589ee071c27841db86ea3e6a0ecc1d91d26076c73241d983ba076472e46038c3e180a322c8970a3518161ad84f515e1141e0ba893c853f115425442198112018401d81d702e201d42ff86050c8a1974627902504320a7c2838666985f115c2054aaf8d261b840fe4a098a062822538c34700fd27d6234849091d30e44474484586623122254c3930889002e2dd8844801300240058322894f129c25442578466039412b41838306074a08acf4b0229276e1e8832091d30d0c83d40e381c623a20d4cfa5035124f61778c5c91830dbc7cd484f93aa0a844c448279e0a2b7a40cc81903b6075c6d848199b5a076470841a18ab6068240ac4071a391fc66b18d4d093a335a157c3cf17e9006e2ad801b055d1fb643d888301ee21a23d1cbf50f3b15643ce89cb07ba27d23cec55907b20f844e94797939a27f41ee89da8f0f31c46a38c4d11822fd23c2c7850932126c6a7478599b6125c66447798ab209ac690476f801e0c6a3b4c957127a26823afc7f108521fb2388cf051eca3bf237bc7970dd61e3200fc6f7003e1304263878d0ef213e461746f79032209c20f8814804f00ac01383b6889b0a3c538444b89fa3c72167c227155d007e3ce82cf003e12dc2bb816b0bba3fb42c9401f803e0b3c134401f859e024404784b70c2e0afc00f85950a920a34061844d057e1dd43b487a30ede1e1c3c2829d1bb1007e25b86170186007c049808d0056005c048808f0b5616b42ee86f71fe2112c11084ef03f608843ba87a30ede213c3af42cf896e3be438884b71df202440478c3d0566073c2a482cf19dd30de2ad84fb090130be184863885170244047822f0515216e61b885b1aca075c6b4485b83b2076c6c1484f8542024410b8c2f1d4e216c219884e987b0244047828f051130de6b38d8103ba361a60ac4f91829306627c848a963f3d746854aef9246108420e89209247248c2158aee85c3167417046eb8122024c3754539898614e2115c2a1163e264a077c22b01de08ea23fc6c51fca14d423f4c0d892a134a089c0d102252ff62b28fe905e52fd61e089c697e314d411c4bc38ab6156426c47f38fe62cb234ec1c70e95066e34e816f0406066a5dbc16f0406069a5c6c7f300ed2bf61bc8afc970f05745154b85926203d448e4b21970e12e45c64759897a13045c2474381d616c42ac87430eb220c2473c3f511cd23de0238b2091830f3c1e58d488ca7194c46088f6976b15f41324bb3837a09f25d2c4f708de13b25cec4630a0612f463a48ef84c223bc82047d7858a14043eb4b95831a1c225c9c4fb09192e462bc851109592bee0ba8afa971f13e42494b8181224012002c38900092dfe064807496fb146c28e83970ba117f677e829d0bf911ee17d847a8dcf147c373852086c30d84017811c84ab09544fe84b91405) (ReplayFast.packedGroup 6 0x119c035857b003e12dc02e848b0b56203a22ccf3b12c508de11b89af0e1a12dc22c4237935e156c233801f15c6123c035859d096e2d7418288071e6e13e42d98b93076e3cfc0738237107d15b62f08f1a80d726bc25b806b0e1a259c4f8888d07ea03d43db8d17030e11662b684bd0807273c21489c080d709844d7871d00d613ec5218f7f0b4a100c1db8c56880726bc117871d1656381c0c386cb130e26c4341426184c2271c1f4888284c30f741fa888480d715f438e89af165633b42ad8305096e100c2c0806b04e6098470384810b3e0d9401a824f1a890986676805d0afa065c4da8d4480d71c744d78b2b19da017400f806b0ef6065c06d8079135e33b400f83050f1e381c233857d0806156c40380dd01ca097c13088cf0f66220a130c4590902300415e406d91061074443406b803e33b4182805d0f1e119c2be855b096e26d40368261155601aa595c4c70e4d1c764d784b71e6e100c00f873d0e3a26ba592c429137120fe41f89b7085a2412571c9af096e3cdc38ec4f9098e1c724cac4c71329100e20189d88b8b13ec2e24967897a259a446c4bd11192b1625e89a293e312f44e749d9897a27c421189ce8e1b131c38643e193b20f82201c9af0806124e7038b4c880726bc25b846715c613ec2458403060e2a6a201c58108060fac25b89af15c613ec24985a308ce2e4c0ca8a8f0afa156c00f8033100e03740728ac504e60a54591c2db0b692b8e57189af09f22a6e2638a9a95c726bc25b8f3708ce122c02e857d15c6065a57cc9d50856244a571c9b50961272e4e58034958b111c46786531d99124e03e806f092529065b5841d172d239e52088e716d52a365628bae94df107421489ba94db3da44b049cb8be20d621f0c9c707c2272a0fdc1f700aa07ea320c64111c30f741f488e0935f13044d74a57999a0e5c4d54a4187d20f7446d4a35a02230cc811483b8bb220ea4edc517018d26be4e6841d13c926b620e8af492f73204132493d835a2a6249ac9cd11db10ac48548dd85222b8a452c2a31149216e0dc845c8a27144c06340e181c20992421cb7d0b9d20ee3f185cc8d23050434848379e1e0552414c2f3030e20a231dc1bd0a063fdc31d8848906b1f8c74348299c321e22408c2150f111c8614c8720800300045cf470580021c12407c00111d9171600085c484670004119468d80021a32406c0011f91202e000893c900f00044bd47ff80022e021fbc00107ed1f8e0009004840f0004103479f8002201a3ccc00114811e4e0008a8c8f1f000446e478b80023aea3c0c0011fc11df60008c148ef7000467d4777800242123b8c00118f11d960008bbc823f000408f475d80023d02063c001018d1cf60008f1280670004019402393ea246c011473b81e22be239bc4fd1e9d0b1e00080a715b6081c0aa429d853a0b1a399c4fd1c751b267ba82170d911c9e4d6841d135d1c8627e80a703f91c7638e8b25083a2c8a38ec41f08522caa1bac1c71ece0dd2389cb3d07ba2cca373c6dd10910b3600082cc8d2b1494162465d94de0f7453645618a2220020c2c1b90cb9038e27b85b4818b051c0b240958d2a276a036c1ad146901ae07190408003354439e8163000101a62608b94804b03c4390401590b6295c0928094800300043bb8d5118d200542008798802b0054000806b0f1e31a43cc84cd0eed0056012806d0ac200542bc81851aa612bc280800100d20314405883b106e1c9c1a5852705ee1b74228c6c51a1503160348563018a114439b8733069613047b040c580023c2437c85fb0a4e1304414880e804b158400a85791aa605ac651800110220e7c0124015802a24d403684af018a3db437345618f1e01ae389878b0ac21d74651873b00d61c7239dc577101a2d140b5406b8ac21d746518495018a148425c8ca300da01ac62e873b0eca386c24e8e448ecb0afc0348125079e36843f188428e7701b403580691b4e0494633471d857e125406285210ee21cec38e84b90a120a8c770475d98d21e622b0cc690f3212dc00a88350ab2163c3b2875d0ac2112c0b247658ee21ffc22045618ef61c4c3c584b70ac21e4c0b280c5163a0e922b0c5030ac237ba389cc6900021c4c3bb84cf0f311c4e6348799101a01a41a58309018a0e9424a806b19462d1429085770e261df43cf87810eca0f7c2848e42905320a4012839f1e052a0e14e8a831df931a600a8c658b0209ca5e4cbc91c692e8e1128ba28f130a6405384fd03fd1cae14c84fb1c451c9e25b84c11aa620da059c0b300e500862ec8d36802b00543958015101a108c2148789073e1c9a00ac06b00d2008400a81071fda233a631c4091d81317e20488ce8e7b1cf4215877c98bb01b4643418580da11bc2888184989b2f247194c3d8aa615242a78555125a12c260dcc1b05892fc61848c18815b039c0564bd78a06149a4dac46d02ea1232382c08f018d1abe69086338c66130438246338d5e26d2188c313062213e479b411582be0f4408a863297ab02140458db686430e241904bd385220a12567c563159d0fbe0448085011637121ecc3ef07b12f265e483d107963b625e4cedb079e3b7a504c50914112e761e18047060527661ee83ed13b1269e4a78217134d040e82881030921158636286d31a160dac68141c18ac22e720cec375072a2b7202ac055033905ce0b982090381))))) (q (q (q (ReplayFast.packedGroup 6 0x2a9a076c42b01d9062e32e83f107ca29ea0a6c3fb141903b620e892680c713e479a8b8e8027004c80680ec802703b42c088a70aca09242c286f31eea03b400983c10e8a22e2009c883002603b4124806307ea0fa4518856501df161437d8657086d03560bd8a2c80c703b41fa8998804b21bc1ee8870802705340768249004a22e42b285850de63dd41128bfd0e8a061c009871909f61c4c2c087d110de2e641dc804d10e9004e2b285850de63dd43a28bfd008a1bc4334822500c61b4c2308beb18fe062c06a842b0dd203bc216842105ce17bc00983b50c5e0f941804025829a03b412483e907ea159453d892b044a00920a6c0ed117209240768235048e15942c286f31eea1d1409f822505e61bc4334806301aa05342ad83e1053213ec1b8414d8782236a06ac0450b0a1bcc369846117d631fc0c586e901aa0b9c0a686be87c30f8444e83ed11410f862b285850df6195c3798f750b021d1441488970782109446c437185c23c2c222424781da0fd41f489c6846b16f4076c0ed130203b444780ed12d209242b285830de63dd471289d101db03b44ba841d12f103b611a80ed049215942c186f30e9e21ea11ac0ed049215942c186f31eea0f840d340ed81da092411a824706e209242b285830df6195c21b887886e313ec14c84930ab615942c186fb0cae1bcc7ba889105c222242128881105221ea123c87f046b0dc4123823501da09242b285830df6195c37986711eea104c249895d12da17cc2ec8fbd1195104e712880e86e3091c249823501da156c12485650b061bcc7ba829909f60b844ea8e2512d9091e12485650b061bcc7ba84fe846b08d412485650b061bec32b86f30ce23dd4123877d10522d32123c2490aca160c3798f75084626620c7c2210f1103b60768247031e1f2a123c24901da15942c186f31eea106c0d3c8fd08562572076c0ed034e222a106c34309b1069e076818f849215942c186f31eea2734712896481db063c12485650b061bcc3388f7510d203b40d3824706e103b62b285830de61b4c5f586c51a161cbc37886690ce23dd4365841301da0832434c88b10f6104c441477d82960dc20d3c5650b061bec32b86f30da63dd4414888d12c903b63be80ec831f09242b285830de61b1437c85fb0de221fc3b989a112ae1cbc0c78bd7034d1d3e7ba83e110d21c4e585888287c31d3c712890486e30f842f98e2512820dc44c445f3926e0dc44aa43e190fa0f8443c44ff933221fc71289568837104c441874f1209069e23086690aca089420d8063034e266a211c42314d2389445e44139e0a1bc42b282250e250836741804917d611842b282250e8a062c20d806305ce03542f985ef0c9a0ed4208841309fe2f8c13d820d2049223650c8461163e061c17b86d68efb3c1437c85fb17ad03b63798f750de20bcc076874488d701ac3be437585220dd2035c46b00d521ce0438bd48103169c2d2808103f9199e47a84ec84cf099c333461d80c22c0a10cc5dd115508061008218872713243704361824e1872108c39306c1001610880048faf13cc47143f79fde0fda076c0450cd2089403180ec8daf1c8436b8ada8cd717641fd46418c820f741fa88b48c8322cc1f48aec888b2b3c2c08641114e4034222866a8e27118463f83bb0bed18f60908e4088cb1c4c1f283f116e10ece1fd8584834f0ecc0d343fb8df6195c37c85fb042e1f5c42443b1854235fa056c5a50aae03740564249809e12f4124897f009e092459589af1c0e1b0a076c0ed034d09261fd84c110e5069e334810d19ba09240b7820f034e18f42f38465076217da439c581139a30ac12e888a8f97236c21588728927141445843fb96560fec24989d907f72cac4468e0708ce1f2c2b2804f096e09840b185870df6195c1fd81871726203c465c429110209744ad43fb9c9a29d41fd488d93e2259c12e888c910b16ac2d681f690a72cfc4a047cb8f9627c425e8b7e8f972cac3e58e07107d203e4a0880b886e26623e5c4c112690c0e009862f06051ede71381251b291ece26088e68e3b38f454646838a8230f22a3cb5f08672d4420f8b74846708cc560434f919610cc5d041bd869e06f404b8dc48a2f157c2df44598ab613e417043c5883a0f12222c2a318490fee52d895c87c306f4388425d8aca089407a83f519c508de1fd83f111b508ce20e8ad282f710a420f8a3282f30a6466f406b860e3062027c9af00d608dc0bc82330e1a156c2ce857b009e05ec1cf85d919be0a6441f423382f201ac28b801f018d05e64ec89af02f22564703845882f326bc24983e100d605e415a829b046e061c6448994809f01ac0bc82b5053608dc0c384b700ba013c119870d12ce2b141a583d7191108ce035801f046e26bc25b805d08ce30644ed8b4c82f308dc035857b0b3a26bc2ad8581003e12dc0bc870d088a05ec27d8a8f046606c412e8f4f04e505ee5218f7f032e0edc0bd44458e1a01ac2bd84b700ba013c1a589d908a6214a0bcc06b003e276c4d78467046e01ac2bd859d0ab6160400f84b70d06151c38e848b088a09cc0bc8a8f0f66315c40580e504bd1ece4d7801f096e08cc54d4179832e05e40d6825c888b295c2228ccc8e3b15ec27d8a431efe065c3c781ad0f95151e233857b0b3a156c00f84b71832351418381ad100e065c01980e50a8e1cdc1394683935e) (q (ReplayFast.packedGroup 6 0x4063db874b0392025c279869d1ce240e40cb805d040e0df204bc097009e0a3c121869d0562099c26981990f6e13d40808cb51cce13fc35685db0e26013c2ae8585088e1bcc73586c5069e309c21841018f6e099c12184d3051e1d2c0e481b10562040427f81a505b6096a0d2cc811ce1040604b87b7009e1d2c0e4824303620ac41208d3519ae083c080867b1ff60692080c04f056234d429f84f504ea0b0c12082a7055205842db8d5f053e15aa04bc2430d3a099c04b855b04aa134c0cc8b731969025e147874b0392090c0d8859f04c62c8c15882430e9607240d882630e3a15ec738869d04ce13cc27384f50202134c12a8137003202bc0cc891113fa253c4b580971389040613381630332134c12a8435088e11142498e8d1cd61544454849d0201098e158828f045e0fd2121c22f089a031c30287b6835f007403d80790486007403d859d0b4200bc01881af04c62aac1608035089e1e6421f832711d2168a131c1af0486007403d854b0a8600bc01882df0be21e6422784b5087e0ca413142df803a01ec0d782430b3a168421e82df0bda152c2a1801d005e00c43cc844f096a10fc2928263864e0bd413185a2835f00c40d74243803a01ec01881af0b3a167c2d0802f0062103c16081d306a210ec7bd835304ee0474551824306cd0b7e7c9803480c716040318636852f0a5c2ad859d0bb60b7a2ccc5750b3121fe2808890833b11a40ce46678aea223a297c4fb08d2199c297471d851e1c4e11787130fa11b9e23e86e68dbf13ec2ad8f4e862315f4233806b18320c3425886df06211bf643f89a08d070a440e386fc894f09a42bb827282ff05fc25384a3049a1a0a0a5c14b1f391b361f58012886310c438e8ba888bb14d4366845c917b13e46d248b58bc23022459c2490b091dbe31085e907a20e1c3b7805e88631c7421848b1978a2f22152c2a511e122ae6fa8d890242387a453c943042e266a450c8c7150e049c0918d7886270064189489f907220ea2dec5770b7922761c88520913315ec15a877c912f39dc1c38e7c9123013c0c0488f8992165243fc217129121e60b183d888d721e410b887e886b10d45e84033951e00cc0ca846a88db13ec2368193092110d621a8bc6911b0e4445146118ab2184221ace51174e2f3c21a8fcc8c2316742eb844a87a714041e9449f8b3e13cc2b6446388c6127a24dc46f0c22126a07bca3d01ee2462444c421120922067d8894690fb118428285388c3f230c30f84de8ef3159c2b489dc84bf1de443c4231805a08c412f4267845e0ac41338e7086cb0bc41b24843845e2bfa3d9c781056e210a3c0c22f056e2bfa249c44709251de60c6887a81c7167c071477181222982239c3eb002613d4173859f0b0211dc3b8847305320e7c26c84c10ef2116a239c78108ee1ecc3c0847708e521d62628b948f0316041f582710ee21e041cf858108ee13642608ece8f03160458d87708c0b144c302456b8ad613aa3b8c3eb02d51aee19c833b1d9d14568158b3487d70b9c14b87b70e3614542c0847704de1e2c1f5451582c60b9a277c6bb15110d760188dca814b13d414881c711d602941ae808d0f021dc428a835b09dd193614881c711d60d7405282bf07ed05ce326817290e32744215890e90df1be42fd8da8833b0674063486b830e1c22434c3fb1491216e1178828909f17642bd85150b9a110c063482995fe3b540994819853608542fc47c39c160a8442d46cd83722322340c3fb141d025e0c680971b7511ce36688e7172a22e2163c299058d0d76239835c86b31674224803501520d647dc8680881704fc4354201819a080204ec40b0139144628880208f5710ac4ea462f885218ba1cac565158d0dd61ba88dd072a031a3a7c74f15111ea63e187a905421eaa407c2931a111f46117897b050d1f2e1398ece8f7b25a46bf896c8207037408147b7907e058c5a647af8ab612342a585b48efb227c7f3468d856a15ec346417b82f624fa3a7c42914f11c662658b5c8ccf0a440e38666841308240c840e181c234c2389ccbf13791ba642789988be713e42f946b58122007c04681d91671197637585148c4b18947e981728c6f29bc31b464588de12d2183cda509ad018e18380628a2b1454063422d845a2eca31ec989083a262a31bc9b70c5f107c4e441838b3a060a1d6c3ad075624ca0d9cbb10a5d019627981b300ca26d2173c2e7084210ac4e442b985722d8a2f9c2ef0921097e2bd904104bd0bbe177813a87eb0fd4143456b872e228a24cc50910910ae623785110af2184427682b91fb909162b585bf048a1c1a1a7c34f0931091e5bd8421126103b607682468bdf1edc75c45bd8bba165a27fc59f0d69126e25184ec886340a45dd435d86ba1ef21a7c34f177e10c45d54499869e2f2a249cefb088b278c3d78b6908622eb2211c1f503fe13dc0c143eb89b218cc1f5440b85f60bf451643eb88160faa20dc38f0745104e706863d1b5503fe06880ff14550f0629583c0862700bc18943f59902096a1f5c3eb1d9d0196349863700c90fb639984d887d339ec0928e1687cb0f9424c849b1d910f9673b84971d010b3616685210c8a11cc7a342cd89da13bc04982cc87c323ec2158940878322641f38a448773141440c43b5943a107450d4371923e10ac54442e7921210744824247924a10845844235a022) (ReplayFast.packedGroup 6 0x11c73c8e770702000c1b480071cea0db46de800f19ea02ac73e838f01f9010e34d869f1e92181c0598a2a801f028c6f880d1008e39e41c08003009628840218f43027e392473d8157064e0f3c35f800f0c35001e70b83691cee01446de80071b0a0cf420d8e7d02be001c6c2833f1cf60f3c0518df1008e39e40018a2b0c561a7c596832d068239fa003c0471cf2000c02b80071cf5014670b8369008e39e473b8381014637c40018cc119862bf40a48e4902ae01447378f7d1b0a00e406680531cf6015e19c886480a70cbc1e78073001e17fa028c05703e6218a023c051008e36f41c6837301a5011e0388051122a33d4051805100e237c41038e49028224546c28e75008e000c0298369021102ae02f83d10c561a7c376407180a20e3419c811080a30a7c73e80711c9201446de8e7b06e639dc41f813f015503f622a83a480e301446de8373107e01440a48dbc80a301441a68071017b046473e405180fe39dc73d80a31be2000c1928051068e39d473f83c3017a385c07f8e7d07922bc434b869b1f4618b407e83ff1c92013c50f40ff9072184c12488de817b39dc17180a31be20f0c033803f010a000c06883cf024639f40978d2f10ae02f41f28a2b01fe1b1c00086230c5608a473686270c6a05c45ce84bb07fd04be1e1803f0d2e1a6c313862d060210941fe412396523d2c57840719b0a032473c8e7b014637c46c28039000601c42ff85e91e3e39d45788e7682230dbc1d04109814637c472481411b0a032473a83611cf60e34069c457074901461758051067a1c02055c0a31be2034c0018f1f1cea2bc436c86be814704140518e75027e22040a38e490356000c0ab845508ae39f473d8acd0c461a9c09784171e3e39e2051c8810146115c73d40a38356028c1e78e7681472204055869b014639da055c0031e92035c0a38e4881472bc422a8e7c80a72d5c06487f6801f17a4310831b001e0442016c003088e194c73e4007865e0f3c3f98b568007001c6c2819508ae059c22b80031b7a001c6c280370192330c09f805302d60e9c1d4837f071a0e441b48e771cf23a0404d82e90c1a18247c68659108a0d5c73f84db19e2052c01683ec80a70ce473a8e7705c60d0c73f8325027e115c0018dbd000e361459a80031b7a001c6c28037019217fc30085e90c16312404d8e8106d20e441d24007922a001c22a8e7d1cf63df473a807f068e39fc73b8af10d2e189c80f80db1be22b0c72a4007800e407c6f8400781d639ec0918e1702ce20840018c8102a9000e6618053029e054c6f881e700060da4051837306f60de473c8e7505ca001c6c28d2b1e860c9473d8e77070223dc347816b0bd20424055831a800f000c1b98e7906f60da40f38053029239240a78df101a604fc6608cc30242049c70b8e7b1fda05640ad8b2705ae39f47398e6f0706105c10280cd000d000e0f383a900a6053c6f881db1b0a048470b81271cf6079c7f6815b1cfa02341a18e7f00061f8c16882dd1d02174c1f28ca71a2239ca001c053029e37c40ed8d85024e39ec73b83391cea0b8c1a18e7f064a048470b81e71fda056c44b81491c9200e404380d3011a39bc066861d00061f8c1f241db83ce014c0a48e49010e053c6f880d31a56012c7be8325068a0d1c73a8e7b1cfe39dc1e1806705c6076c73783a50722149474041e780a6053c6f884571cf6049c0f34053828636140b384571cf60fa409380531be1079e0a18d8482b73fcc44c844682b305ac0ad81591cfa39cc7f982b5088d014e0298f3283b7036c64f8e551cda012423c81710605065673d83e9024e06520d5c0d91c2d065606c8df08327316c62c85b482ef118430f417389721b9a094cf7f14860eda08dcf750d0a10da083c56f054614247e5410182aa06e409440a98e1202a422040e98b223ab2061c46d151e133c5a740a9830e2042049c5750b250206482895d01e2220a035c5210cba1472019c54b09f600cc245830906f201bc1b789ca8067167c2d0803300d6064c0e9406b8b4e153c2a585430a9a13ec133834106f207fc1b785f08067152c56885a70b3e007427d803303fa314408d81db015100ce27d84890c7200cc03589f2806712242ce801d06d207540f885f50cb6112401a843f16da10ec28c85e51fea03a417289f71a4e103c35484dd02e50076053829909f6156c0408093005e007422d85a10065024e04080a7053213ec2ad839b08b63ecc5134081805a05aa019c107106d00b60498033005a122456d806b871a031a016c0a70f120a6427d855b05ae15342a1854b0a9e02045148267005a22ec0aa40338126096c053829909f62a3c03580330202006455087af05a61e7a049c0930186058c0d5410184b6156c39b84fb01b605dc67f82d705ba0b643f185430a960bd42f68595095604020bbc0a700d60654547825b09f6079c0bb41ab95b60c241d341778ab606ac0bb8b270f3d096e2ad87370dd60b6c12d80c706b6227460b42db8b3e13ec2ad82d70f1212244068ada84b71bac2cf84fb0ab60b5c67f825b0c0a178c25742a98542029c4c986851eea19c480a8e13160d0a9e2ad849e84db0dbc18742678ab612442d2855684c703d418b425b8dde144a121c4a3195d083e4588c4c8393136435741a58b02013c1f5826c820309244624097812e13cc234824304ce1edc0808307122d))) (q (ReplayFast.packedGroup 6 0x2243fe87ad01a303440f041db9c461d842ee87b103b6204c0f9c41f10490796440816303c907c65f68f7a83d32c742ac872b089607a4404882d1056204c5f582fb098638da0f4c08b011210a4402881b184620720f2c8810f3607a40f981e503fa1ccc21481f083fb10ac39f41f39f5e30b20f8c42b0e9107a6440879b03ca1f3439687b10e9a03c40e287ef0b4210b4399881283cb07943bf41db89ea302441681db105507963b0842b03ca058c38741e78e72076c39a41e58856021404480f503c603d40e2842902c61d1c3aa87490b420a3c45a41db810a02245f5864f16950766428841d105d07163398c6a837711dc0d7c581003106ae77e868b1601065e82181fe832b00c427b8475038a062203dc07b00f10626276889509e1017e040805e830b311462385b480ab05d402a418387a238e2019c1051fae290c4948033089505fe0b382e682ef2c944e341718ea63cba0b6c56d110105ae0a180db03fd05a64948fd682cf058c4404165920e10ac4e3415f8eb22c820aec93f042e265a0adc96904921cba0acc14902c9054e20085dd099e164c2538f2c829f0a64071414b809e16120a2c56501e71bd44594081810203cc07a88fc8283036c5cc41378982149a097c097168d04b6238893c8257156c2f940ad8b6602b2091c6390f15046e19283c0804f132401341138576167c0d78a9482230a8422e41098aca0a8c12485f88203013c4c840ff8bae15cc3d940fd89e60e4a07dc4bd0b0a1bcc37c86510bf603860ef81851091035e1828cec81a703440c6821703ca046c0a2823e81a3070c344843681832e2c3e840bd842e26a2059cd8b0b22364a055c509097a3f0a051cc0f1a9a0cac69f409f99b20f1a049c4c90125026e04b83ea804f15cc5a286170ab216742338ded004e0c4404d8b5d1a8a3d6c12682ee8137290c7bf83b702fe12c2013cded0ae62d1430b85590b3a13ec6a2817f004e1e4c17640298ae6102200bc029002e33440cb408f949e1232039c22f01c101c645489fe80bf097c44540578b6a150414240538a0a05da025c5131001011e2c081b30c6d010e5c2863680730a6405381010e4100be0668c4f00761a82016c2a1112100961518fca803308740cc802d005e009401c8043172a006410b8956808700e4012802f005a1c2449b4039804a29b43b48039042e00fe20e8940807300e4012802d005e257c5ca8942807300b401785631609009610e86fd004a00e4139888b14e2362c09281271c4203646fb40398dfa00bc10e82731d41009637e802d005e162437d8657004a0b243b440258dfa0664012402f805a30ac02784c112fa222c12e89cc805b269c0cc8b73004b087400cc2731cbd004620383d91ab5003e403892c800f007c0468091043e07643df40038a1214145004001814637c4001800700023df473a89151cf60f0c46a4001801e04fc0008e77014637c46608cc31b0a00e40088325065e0cc467a8e7b1cfe115c7f688e910420b0c7408019004a36f4016836906ee026c0ad8155164e182473e8a1f1ce619e41208212805b36140088e77065e39ec1988e7f08ae1ac2012c45706f21ac200cc0c91b7a0de41d44011814637c401c8007008e39e473b8003171a2cb2007c16708ae00040518e7b1be2000c0b28ff3190239c47b78e4910ee00941d7812b0c81001e00080071fe6115c007816a800f39dc73d83c91cfa000422a80071fe6003e44c802c800f39dc73d83c9107239f2000ce771c2e003c00083cf122a39ea000c00f000e028c6f88e1701a2011c73c8e7705d20e04033808b00962cb40218623216a182c1aa835709b6000473e84171c92004409f81491b7a00fc04f85e703aa05b40dd81cd1cd900461928011026d000673b80471cf20ba41c08e17000e012c19180430c4642d41ab84db0c520304353849500a60004736805702d2017c73980711c9204dc7d68019005e0a3c1fb407184160b0c24a815704ee0aac2db851a80bf0e5c2914057800239b40518df101a204fc02f8e490dfe015c73981630d6d017e047875c80af000473680a31be20344001812d0dfe09d435c8e7280a739dc0238e7905d20e0470b800700960c8c0218623216a0d5c1aa862901822cb4192800f1d0233c4287850d00fa395402984151c91014e03380471cf2022c0518df101a20ba402285e702da0e0485a835709b60c940288e7302ba014c0b480a31be201147d1860b000604fc0a480fb1b7a062404f405385860aac13a80111e1d014614181d28087011c73c8e771c2e001c0258b2d064a0ba41c0800f014637c406880670116000c6608cc30226017c06b8b87048239f47248e7300fa3954022804306ae1a942f5816d02e239b41f18c4317b60a0c61f82d105960b4c2e48fad084607bc6d14043811e1d740238cc109b6010a025c0a31be203440238e7905d20e040018cc10d2e1a6c85a8f4906ae044c02f80d7170e136c1208e7d1c9239cc047875d008733c41f18bdb050617240c1400f9c2e39dc0238e79014637c40018d850072003c02580431659012e00780a31be2361401c80071c2e03440238e791cee0ba41c080670116000c192832f066239ec73f88e91d023ca473e815f00be1b1c311862b02da42d434f83570646136c678850f0c6203340648e6f1b7a07a40e6400f9c2e39dc1e880bc800f028c6f88e1701a2) (q (ReplayFast.packedGroup 6 0x5e407f8909131603c439d90150536197c59d8c97085e0f4a074c0e91d6103464f6817f03b2034414d82b7110e25844f6899d1392262c1138741037a1a1405c82c483b327b42b98eb30432132444389d7032a0f5c4b08979044a15c408689c907561d0435983d50632279a080c101139106f6537861105cd04060e281bd020227b20dec19513da130c0de82c30172065417e84c313da170c5368482837b29f40de8a32838b05fc4ce41c187e6098a0dec21708fa1b9c3428c1a832b0654440419f85e608d20cac16d0e4d05f62c286f31eea4044491416d873e18da09cc29305c104d67038b10824b1e944564107a0222ff45534101885210ac4dd8611121103462b9823103621df205ccb37128902ce5a28880815302cc6c840a58526388a045c19f1fad022600b86b4810f140c5034085830e011a041c8bd0c6d015e6298bdd024a30d201cc0eb007100964b48a77123a2a5c53181bd1425002600480250de6015c0a585630f05015e01286f300121d9c2b288b2809714944c840258096020c0458009017200943c081da804b022c0428187009602e4099852f014a020c004858103c61614012856102bd009602b8215015214043ef8025106502160418009010a03447ba80870f9a0bcc3ef40878096020c7ba808b00121e04080814b1e021f62042c0850ce23dd402b8087011209ec63587c481a3034420e804b1eea022c05c81350f020bcc3f34085810a052a068c41d01063dd4004813510aa0bcc08087e6814b107402580830116015c161800901a2029405c885502021932068c41d0852205a052c04b0116029405c40898f8e0bcc3ed40858ce23dd404380890a6209f411c87c6810719c404580830096021409c87ef01a2067441540d1801202140e2881308e6013c02586fb0cae1f34004886b01a102160e2804b01160214044841d020e02e421581c70ea2029c67f8f271b85041e20e881681a3022c00480570172216c239404b8efe079c042804b00ad02a6045805705860afc46e408b811602a440e8429105902a60b68009049202a2045c16d0012092404580a982fa2faa045c00900ae0b0c00980870116041c43380a910b217640ca884d0de619c433081e5107a034472c40a9801209240b68969172a1eec05484270ead02a6004824902da02a402b41078012015c1618013010e040437986610116041a0b6c16d0f2905f636a86f502f905b60b6800900ae0b0c00981d90f4105b60b68791032a1bcc3388009011207840e081e483c307cc2ad816d0f22065437986510012015c042808903c207043dd8b4905220b8442c8427084a1d5c00e881c83e705b43c880090112070442f41f1845e203c307828c82db0654379816d0012015c1618013056e02e20b6c1950de605b43698c050a02008444040578012015c459800900ae078c0f4c04f02f9078e00485650ac61f920edc1010f4104e663587cc817319c409a813918d602e209cc6710fde31ac09a40b9883a1fd202bc6f30ce21dcc00481e307d602e409c81e90dbe176c0ea8b4903b60a5442f87d518d61fe415981c700ad07a637980b9027200241f586f11e1619c404181e90fd2217c430856503e61fe40e381f105360dd20f8c5bf1ae207c20f9c08701122f7a0f8c501174a1e420f4c0b903b630dc4404139852a00241f586d30116022427184e51fee301429985350f22140409c886103d2178442e8425103e0074213875a83d3076c66f41398cc219c4043808b0112176c2bc864b0b9e10bc14d82b3083209fc3fa40b980120fac37986d30ce2021c04580890272138c7fb8c050f22140405c87e90f72218411685db0af226cc3fc40b98da6301428080891fee1e4404584e50a6a138c31b81e90f4219c42ed82970af2173c14d82b304f202e20f4c7c10f620a5c0fe4139827205b6416841d109904e6043813902d9079e20e87b482db1d8400483eb0de619c4635816d10961fd431b828f116a22020b6c41d084218dc27a882b0ab605b43a641e383c61dca0f2c96918d61fea0edc59f03b5078e37981e30ec21bcc3388c6b0eda025c3ca41e38da607646028501135620cc20e885483b30024045808917ca04020cac009049205f61308588826b1f4c20e87cc81a310bc5fc400980120344210842b1049041e4268c1d107903463a8841d0e9902e63a3842b0fdd00260ec8009110102de10b8106816b16842ab828705e202c607383b6814315dc389404b811219440f0400b8142029c09a81c7009606541664009810e022c04480d1163a0a640ed8e23001207bc0f281491c9500262ac85dd163a076c225800906c60fba004cb1d03b617740f181e510e6022c0428b1d0106377c22a8de1106a1ffc6f18dd7079200246e0817d00a2002c6e94009811602146eb80b1017202d405b8aa90011079658e81db0ab21774225836283c710040f441db810a02242d08c2d03b607c460f41db9f7230b2068c08501120344616900f15ed03460f280d0838b10a40f941c381261bf2068c0d105261dfc0e1841d0fa5070e0e180f5083a07143fa41c3810a022439187170e3e31ac33a81c303c103462ee85590ec203443bf842903b61c5c3948c0909fe078a0edc0f5038a1e9c3f58c0903b5078e0f381db810a022407a81e3038a1fe2068c5dd0ab2021404481db0852081c6048023100603443dc4207810a) (ReplayFast.packedGroup 6 0x15ec4cc80130bb215e42ae85450a7602b42c286f30df219447ba85fb012e246c042807b80f6404405740b38b0a1bc433486f31eea03bc506852b14361d143888b01008a082204bc09d02fe15742a28579015a01944cc85850df6195c21b83e080f703845064065910202742ec857b0af215cc2ae859d03aa05e4059817f0026136c04b8065008e09ac000818700f616143798f75107e11641cf81eb09ae3a5431282f312b901ee009804712ce12f403d40b3910216742ec809d02f215cc123409d8ae6274c05984330af605fc2ae80b50b0e1bcc0598013110217642bc853b05ce03040a78727098a027423e86ca813b027451c40b58af605fc00988810bb214ec05a82e7029e0304295872710ea062a060c325032902d62a380b38af611cc4e640ad896e12f42638bf1165d025e2a2854915fe171c56e408f896e2fc4386408d87220e8a041c0f91af901ee4bf89a3131e061c1798f750d0a0a72031c2a30d3100ae2678b44802f16dc06886f90bf63efa003c6370afa005c03981d5000e16842ad8467045e155c01582b703e2020c031857f076e0734073807b0b5a3eda015c57d002e001c2d0855b08ce08bc2ab808d00c600ac11783b701ce3d4414982e68057119c046800700e607540318017062200ac2be85a10ab608bc2ab83b701ce023c1278b0f05cd023e00b807303aa15f42bf85a10ab6119c1178557000e023403183b701ca07340278bb50c8a0a6c280818111c9023600b807303aa023a03dc57d056e3d4a039c073011a001c188857d002e01ec2c0827300550236039817a81073dfc52180831ea900ae2c0802b037901ee046812e80e715f423380170516156c14884fb00f6013c0ce8637003a220417080ad15f201cc14d809702c901ce14582910b4208bc2ab80b51a622f4c03980e72072141c1be40ad803a08bc145819d0b42156c2ab804f0256039c699829b02ca2be404bc5c1030210e404b842b1211025e2828b7880f7001c3e44017800e1f2403d857d03d21bec32b804f0c7a22040b18017012e10dc4ce409791021bec32b841d015a2664811866b11c9005e03d8637003a00fc03d8637003a005c0f486f30c7a3dd480881871102058c10e8227202a1bec32b86f11672025c059855f0bee03041de8a228183408c45383ab128102ce31b807b003a005c0f486f31eea18f480881871102058c10e8b390165025e03d888102c618dc27c801703d218f403d801d0de23c2c02780b3012e2892059c63700f6007444089db14a1025e1d887c31299020e233855b0b3e04ea03dc01700f62624482842103d21bcc7ba901501e2235a03dc42b083a2422037c42b1201001e003806f08ce020c703801700f6023e2d0822f0252315a046c22f012e0ac414780c080f707a43798f75030e4044046864100f502368088ae708522b9203dc1e90de63dd40c3823900da14c47798187202208fc205888102c62482003c01703d21bcc7ba84670106061c8088e07000e0a2c3af400784c2132c02784fb02820bd423380d70166001c2ad88070b8a3cfc12b804f05ea1604139806d082630dc203406f800e0b0c632402180fa01bc2484017910218dc010808d0536005c233857d1e2225b200bc08f09960234127801700f214f403d4017811a093c27c8021011e132c0c585810536119c2be804f002e00ac24d87bc802f093c12c84f90ab6160400e8481002e03dc06d8d2b0442226c0ff40f798be21ea047c08d08ce15f40278581011e062c258824f08123b3a047c021011a0a6c233857d009e381c003824f095a14040c0874e811b1b2c703818b09f20084233855b0afa07a43788f0b009e069c00e831109de02344b4808f0d820b54280849b182e08bc14980b4811f258421c841d14f502363928fcf02c602e421c88a6804307a437c85fb009e02340478020811b0ad42ec859d011a069c0bc893681a3013c4c88893029502ce5688636815f0bcc0cf841d154902b60ea80b9083a2cfa047c5010a4d0236027857b1102176445c858907f62994012c41d14cd005e2ad8102801300245a0400f80121862003c4cb0afa02cc003804f0269001e2658e0708ce156c2be8d23021e04b454c800f002e034438c8b99091e2e4c18285b3037e001c3bd878f100e039c06e80ad1ed638040578365004a2a1407b4017801e132c7638715021e381c192849501b636741c8801706721aec7ea86151d962d9434f8607011e023442088311ba20f7c5ab408f89963b1c19284950e2a0e440078e07021e005c7ea8ecb16ca1a6c7a4830b060a119c06d8d9d025a348c2ad857d0ef6023c403401788ce2d842458101043e16cc30b8ea1002e1a344d3400f8996003c48b410f8e2a14041308de6811f348c12080cf01ca039c06e8e2d1c9e38040ab8121021d003e26584671532036c6ce812d1a46381c192855b0afa13cc375876b0b96023c06b800f0ef6039407380dd06be06247168e4f1c021f5c81c812103aa1a446e841bd8afa119c0de40bd817a25420dec22f0b42156c477402b89b2128c0de857d025e076401582e683b318dc3c98880837b16841178c57056e17540f88021037e12a460b41018afa147c25540ff88861dda068c6670b562842013c10113ca05fc4f681d9004e221c4f380d1032a27b40bf81d9097e26744eb83e7063203fc10e80b901d103fe4b085d70b3a)))) (q (q (ReplayFast.packedGroup 6 0x156419284d3013302746078d0d196a34d46af8d63019a00ec102807b82c20e2c0044037806e16a429d81190ba2156c29f85590b5e01ec451836f0132028e39384d10145026629f85a90a7604642e880370b5e01ec4518b3106d2001404e832500ba303c6868cb518621454565408b813a03340648c2080f716a429d81190ba200142ad85590a36134c2d4853b0ba2156c65a8d351ac601ec6af403786d20464002809d0ab615641bf83990e4e13440578c0f1a1a32d469a8d5f006e032c0ee8061040a058405d405d8ab615642694049816a2fec0248be6800b017400240578f0a1fc201ec53f0b5e22342754005800a02cc25b834b0ab2115c2034011834a239a002c0b3064a02b404e85b10b5216bc06080570696343469f8d4d007a0b8c0458193002231ec04c80050c022c6204cc09d0ab616c42d7817504a61a4c0fd8198800b027468680cd1a9a335c0028d630ffe33cc35e87310482033c08e408b813a3434066855b15f6022c0828cd71fae075409f8b19019e1804398860b19e602640f68c308023027468680cd1a9a048447985ff0ede357c229801080af02cc19280ad0ab615641a18ccb1252134c24a80d504de3f5c120811f02161e1c06b8057022a315206bc121022a0abc6ac40d58ab605a42ac855b015a134c24a80b3064a03546258c35007a09bc04e8c410482094c0688c3a81ab156c49480b30686410463b8c6f0786049c44140c18166156c5ff8c0f068624a460380c120822f82060c55b079e2fd40b48bdc81671c9c5e180b2815b02b4689805d80ba02742ad85b10b5e06641ae8af3062a0de40cb40ad813a156c29f853b0ab20d7467b8bf3007a030469084d909a60d0c19284951a2a34740568001096a2c6443685ff07023ed468c8dbf19c20f641cf8b0c815b027467b80cd0b6216a42d78243015a34940c28389024e2b82068c20303522c62060c5590ab618cc440839f049227f44e982ff138902d601e803b195102be05786ab0167028c059833517fd02ce194833117f502be6188c2906622f62056c059034102962ac83d8813b0b9c110855905b20272008c559002102760b188791029023e2ac8cb51942021e027826e801f1a7c007408582461eda041cb73187101ee2dd807080e716840524069842e2a7a032c5090dcd0136086840501be267a023c505007f1b543838e8909c100ce14c82a8801b00344404029814e20da006c2e700520a6438d817f001a227a014c2e702fe003401f804707f209242c286f31eea01940148073009a01a452482f308e600ca034c17f07f216142ec806907f62c5a039c5d9010900a60bf804704920fe42c285d9005101962ec8aad07f6285a026c19507e2025c026817f07f216143798f75020e11dc37d86570de219a433884db174603e40328a1d016a2892032c5d907f62672023c065007e025c0bf8073083a011c234807b096e12f415c80ad080501ee23b803f02fe266404b84db0bb200342c2807b07f628540b680b280e700fc2b18565083a2aea032c03f012e0b9c026841d008f00fc04b85d902fe00344cc80650ac6011c5608a371502085c1d98581096e057c5b1851103460a6c0924047807e11cc2608585008e1bca032ca3114f601a45b5404d8ab613cc09c403f801a01342ec82b70b9e14040f486f90bf6013c0bf852900ca00fc05c406581060b9c026829303d2013c2ec817f001a16745ca83fb1332291c20e8c09010d0136032808f010607a43798f75009e05fc04e9015044e02bc0268195149a28cc1f883bd0a6e001c525404d82fe013c0f480650106023c04e80af044e107451d804d00e628e2026c1e90de61b4c027804d0822340a057c5d9001a0fec4118998813b176400683b507f6266420e8ae8811f0194375884e810f07a4027817f10d22c5a041c1e9009e17640bf800d01061074042c68114cd020e006814d133101960bf81ae808f1b2c2a3847d01a900a6006899907f628ca012c4090f95003600686cb001a01940128573010d009600680650af60094239841d152100962ae85730af205fc44085d900ca0214006859d036600940bc81a6804b00940c3841d152603ec507400d810a019444085d90af615e42b9855d0a7600a431b800d008e246c041808f030e06ca047c09d097a27740478abe813b160c379808f9eea10740cf4083873e0f12023c02902fe011c2ae80f30d0e0f8421b80ec808f220400680850c6e339401480650bb215e42ae85450b3a05e40ce8047011e061c20e817c801b18dc014857b08e62904014857b0c6e11cc119802900ca0f7429d857b1102021431b855d0bb211cc04e800d0df6195c37886690de619c426d8e4d010602bc48d89ad016b1c445418209160102be03280290c6e15ec23988ec813b05fc20e8b168067151c214841d031a28ba014c573162222041cf8881013a02142b985d90af615e42a2853b00da00a47f984f3036600841378033119d027605785730af2280c06087270c063c940328409013902be2b989de813b0f6c6b740858af6021404bc17f002502162b98065010a021e20e8a96810b15cc032857b010a107456c40858ae60194042841d173502162b985791406021c11285730af2280c4c280650aba10740ca8bc1097e0c6423140658ae6274c032863680f7161437986f90ca23dd42fd807a80cb01940bf8881013a) (q (ReplayFast.packedGroup 6 0x1774154802f15e900ae440801f0bba0b9c02489ed13ca00ac25b84c913ce159c284849900d21b7436d898b0da63c2c149822f00e63ef464884f3008100ae00f85dd0aee00ac0ea82e713ae27242b48a6f1f7a0c444c589e70a1201a2024c8810b6e009e013801e806f0a6c43f401f93d6003400f89e913d6007c12489ed02fe004c43781e8801704cc40c800a801f0a840078e0a803f05fc4f5801f12f226742b281450e0e00dc0848e1500c6149464d401f8092279400f82e700bb007431b401f928a18dc4f5817f038a00640f486f90bf61bcc328804f01c2061c00f404982fe11dc00c8049030e05fc173818f00af26ec21489c8809325845c189ea808b0fac02780530f6d01065298b78807f0bf4393403d899e15dc5a2403b844204ca01bc00d13d900be00289f4803f001c0d9401b8a0a1cbc33b803e8017004c0e384f705220a2432688eb001620fa008c65f1eea3c2c34286950b7d003e2af8181203a40f42fc850b008a075c0c84009897a002434588ad048a19b42928f7280131b442fe86550a4a1c2c28b4005800a007c1a3800f0012001404e855b0b6216a42ac85af203e036c0b58ee5003209540c98cb500be058c3d1400f8ab6156400d84d90036004400480050ab614fc29d85590692134c25a800f1a39006e004809d005e00dc00d8d5c806f0d14002402f8ab210242ad8559007500462ad8559002200bc01b803b8c66356a01bcbc3005f00141a380110012357404e801b9a0e14946ad40118022001422981f88023001448a801b18ee35646ad80091aba351c7728010803700141a3801e80230f4424b89dc8013001406d801f000a0d1400d802f002200242ac887707b21564140402f8022001404e855b0b6215642d78cb116e6050c0ff401b800a407c2d7809d0b62006c0ff80110ab61564041401b82860012008c00500fe001406d8011001a001404e855b0b6216bc0b58071068e023a008c0050022007c00d8347068a356a00fc07f0009004600485010022264437c85fb0ab604dc47340118ab6004200dc0090ab2021a004c00500360d1c690833d1a260d1468e80db0012328200dc55b0ab20722007c25304dd002623c855b0ab21e5a002c009000a007c3f14009800a12dc2ad853f0a7615642558254800b003c192801b0686303c0028339009202746868b190bfe17a40048559005e114c203402f8686353419c8d3f05c60c942d885a90ab216bc6af8387063a0c6c24a83d118f603640c9802f0722148400687430e7a101a017c4950a7615042d480570b9a096450f81b7039d006e00d800f073a220200dc00f000a156c2ac801b1ab632c403384d2803700140078037003600bc3bb833b013a16c42d781f70ab615642d78085003100be192809d1a1a32d41a58d4d019a00ec03a85ff0bd22d946aa88c10eee00ba00dc00f007a0d2c24a8009013a14ec2d880a5073e006c0d8808900ae1484371883a807b125402e40378ab2156c6078c0d001e2ffc0028be7013a2fbc01b8be903360c945b2880d180500de00780090ab200dc1cf8bf3049e1edc1354037814a301a007c0050ab6156401e84d9181e32d404c8d5a801300240078c0f06862f0a007c009006e125404e800f00820c9419c83431a9a34fc68682e3019a22dc2ff85e9063a2d941c38d55053e357a020c009007b1564617400f801200142ad8559041a32d2004c037092a001404e8559007a0c940048c9d17ce32d46558ca519620334030833b040a012465482e3001e32cc02085ff0bd23ed45b28857063a32b41e7838918c232dc2518c9501a236fc1ec824119320e7c27482108083027458c8c9c801f05841c3800f15e10026004803d181e0cec5fd803717fe02745f78067064a12540208be9176e190c34f8af110ae01dc605404197fe2fdc29d85a90946173c6098041181616ec1e489e0808311540524009807a0c9401b8495013a00ec0048d011a9a34b4066820500ea17fc7da8bb71992128c6a7820100f633a46a48091023d002601d8037007a019c1928495013a010419d8d0d1a6a03341028075001217fc6af85e9053e2d946aa4041807600dc01e8067064a125404e834b008234a467e8205019a01d42ff85e91f6a002469e8bb7198e128c6a0832100ef11543ce400982c20022020c2e3014600ec1928495013a01dc2ff85e91f6a0c740208389197a128c6874077864a027403a80770116049c08b8c4081470b8c01d8325092a14ec2d48559019a01d42ff85e91f6a2bc418e831f07120f343ce8f5f0082028c25185cf11c2282a051c45519a5019e1928495013a356c6038d071a8e0cec01d80cd1a7601d417185ff0bd23ed418e83891aba128c667804182de02fa01ec0050ab61564393803d008213646ad40418e4e001404e855b01322fbc5fb8bff040a019c1938bfb061e0dbc1bc836918062f641c080410196077405d81611e52302a04cc727013a156c2d885590b5e0ccc1978d391a020c3c1bc81ff1852077408d403d97ce32ac1978cb0806f00dc22b8119000a01746af8d3502c2303c65a803b013a343410280cd1ab600246a6402f805e33ca004c32f070e0022017c4db005d00de2d4853b02321744002803707520c9444e805d013100de2d4853b02321744002809d0ab616c42ac85af006e07fc1bc8b31007a028c2d4853b0232174428d80050ab6) (ReplayFast.packedGroup 6 0x24003858109ae002402787c9004900260bf8009001600a4004805d001e23fc0a28707001a244c08480631c2a1bec025400f80520024009800d0f56136c00b801112a600dc4b78249001d00de00b84db0dee0672014c0090052002e4ab89711332002c0098043030e10347264029801200a449c8217001a25d44c180ab12fe002c70388cc805b00ac4ae4029801a2394008c1450d0e33e2004c013002e16044b289ef12fa0064112801713420b9c2b284db03aa0a6400285d913fe22941518011001208e44c68187038e13dc3e74017805618bc00b808f0d9a136c1f5800d005207544cc8ab516b2159426089910fba142437986f10a022d4c3388669100206ac575401780560034014808f0c5e2d6401b8aeb002e2d54282802d107e01144cc4017802e140401d40178c5e00a40068b59002e2d4c047803715d607a43798671174a06e402086d114e501063178029006e2bac0068b5905421edc4cc403b83d21be42fd8136806f00345ac801716a6157c0f486f5011e0a44117804716aa210c01b8800805300ec02c8473009e1c240c380410b4200a40f486fb0cae023c27e804d011e1e244384057910201d4042403b80b211cc0278709030e023c0f486f30da61b1468582f708c21b5c173402980b211cc0f486f3009e11dc01d8187096611fc07582f7125200a4047878101360b1c341402988ee023c02c803b08e607a43798187125212cc0758093053200a201dc057011e063c04780570076024e02b800d08e6013c049842b1226240c5c88900812726644c4800d08e6013c5c889d481234054480404d8056085402682c91331010623981e90de6023c02080590ce23dd401c863c8083020423981e90de63dd402c9015011e13f4440804115de024403a80ec8123023c23981e90de63dd402c823b009e088c2598187202a1bec32b86f90bf62bbc414801f084210746d4892e80b3069c048847303d21bcc362804f011e13f423b8299014e063c0c3848305ee0b1c11080592089024604880578b3e015c047409188e6013c0f486f30d8a25a468582f702b6061c369808f08c21b5c37c85fb001a36a41b8408f82fe06ea044c41d13a5021e1ed8726810b0a443e74057910213f402b407b89421294024406b88ae02141c88ca300f605fc10d80870bba01ac1c88501096e0224063408b8ed225c44d08957191a268a044cb390ec61dd4373878c810f01ec66a8119106901ee03d808582323a1a03dc457072201ec2ee8455106a332c035c09300d5020604087ec80f701ec041c17f044101ee2b9877100f607d407f883a80f71dc441a84430ec900e68089015030e00e2002c005029d01de00280e2804700140114075800a1ab2038c00505c101a6002844a80cf00146d14065800a0372030c0050559017e0028c0080af0014240404d800a0b5a024c0050aad002e04b801f083a25d4024800b003e107417388810abe0924153899905462ac2024c00b0492007c20e80490df6195c31b82e7003a003451f8881054e202a024c00d13220e542c24041801a2be2005c0410e4e05fc2c08473061e002c1f882fd0091002e3938041098a017c4c886f11e161bcc33886c50abe11cc0bf800d009a004c030805714b21f8455a84f708f61c24088818700162a92030c7270082131402f88a50099017e0208473001a1c9c26284650b121bcc7a28f7508522ae44698e2514f1015e0068a59158e163450a404d8e4e01040bf899905fa0fc42c08473061e01261388c62808300340bf8727046e010454e817f0e4e08dc0208a5f02fe1c9c11b804114d61c9c11b8d7a808300340248041009a2b046bd89988083010437d88af00c622fa026c00d00821bcc7ba8e25046501260068adf11f209745c440419822209a015c41d003f05fc4ce801f12c1009e25f8726803f007c44085dd00ae009c02f8b150e4e00ac02684c901fa0122015c05f00da015c013804100560a8c03086c91c49018600f8b75042e177c07e8b7880bf015c01380410056017c5bb80b71579017e02b802700be25e2024c04100922aca02fc06d01ea198c015405780820754015806d0586007c23b818d1102017c03080f5038208fc3938665080218fc36780570aee2d140cc80b9043a12dc73183bf1e0d0186020802b16ee14240b9405f803e01040c6806d162a1c9c0e089c880af11dc020802b03a2019456a404d804e2b4a020c881128a015c0268727000a0104013801f0bba0b9c0a7802b05ce27a446884c30a0a014c29c89ba809b007c02b8041080216f458a82e7053200ac026829b054202844c5404d803e2c540158bcd13cd010602082e70532007c161867d0a923fcc200802b0b6e01b4134867f068e233c07580c5059e211c4c54041800a007c2ee82e7005616dc161805f0082112c0118131057601fc1a84041800a017c00f85dd05ce053c393802b00820a8c55b887d15ad0106393802b00822b5c56484c30ad20ee2020c02b00da0184026804080c32d9c2148b5a80bf001400f85dd05ce053c015806d17722b4c0268b9680af001401585b70586007c1738477004e22042ee805702f2007427d81531802044a02bc06d08ee009c0158a17146603d43314049803e0b9c36184f91f7a2a9c3708ad5097e18ea015c04913d9009e015894505ce009c00e8056804f22040158a49004e151c1738299003e))) (q (q (ReplayFast.packedGroup 6 0x1fc00780118022007a007c0010006026403a807f013602441899041001d00460008099013602d404884b7005202f4072808901da03bc008803f08723baa003c001013202442d18007087e004c22740158002000c04c807f013602d403480d7003e0d641ae909c801f003c036400380ba02ac001400f8032005400783e0802b009c2aa8001006202d400c80250136066410f8881073600f43bb8015006e008c4a4403d80020094440839b0062026c00c8199043e02d402c80ad114209942f180c70e0a2d0c00a80da804f00040188027016a0064012809b0332087c02c80ad00b6018401e88a104ca08bc06981cb002900f600080610332087c056824b009211bc01b81cd004600544a4403780b20282018c001004e02d401282e706f6019a012c0010132026c1878019043e12dc01480eb085203b200cc001016a006401282e68033009c02c8069005e0284450806511ca002c15080191201009e2d1866f06cd00960008881016a001414c8099013612dc056830f004a00c42d0822f00e6016c03082650e0600a4013805103de0552013c22f04ea3d440a480268023016419b801700222dac0428a7a804f0c3c12082f9004e22ac6ea80951d0900c6000803d004a02d4002829900b202b40188037017e154c0508264807b026404640378002026c0d6805b010616940fd403180b202b40508c9316de0992012c001053200940aa8099013602d400280b100620d74041808d023207d402888a1061e016447282f914aa009e00b8011138d009644082990a9a02ec2aa809b0132039c0f78f51003e016408c80a111ca228401285b9087216ec038822b130d0096450830f00b20be406c80171dd5008603a8000803310ac031400f8002041407180750102003c036888100ca10ac47e80190196031401e84b7121a00dc48540198002075410f821700ca10ac00b8dfb012237f40138019121a119c41f8c1909f235141868fff01a1006600b81d50856242c47e813d007e0eb404f400f814a002e21580a2800701ec05b40019102115c0668003110202cc05c80dd073e023c1a38549107e3fcc0368001119e0b040a88147018100060798881017212dc00180f101260e7c0bb800101ba022c22a8441041e085c15189388007220422a8001043e03cc001800b0032003c4a58217012d006600080ee8017009474f40038002087c00180ef1d39000e76280f10872007a000c0a91fe60334064888100020334079851b003202cc047854915fe033403680e10bdd0006020800101e6008402188dd00060e3c02080f300860a447f780c6800703c40668003009a002a021c001019a0384010ce2716263adc0258eb8803300641a380e8803303cc00c8881016602e404784d50a8a13ec0104019810603cc00c888100f202cc07484d502f22bf42448487019a07fc14882c10085010602080a90d26020c07a80ab01be023c02a888481eb02a40da4041815206d4055808f0b5616b4557401980320102079c0ab00f6023a078c0cd11c9009600980251d363df46c540e98172220200cc0e91b32006475f40e9802600946cb40a981ba220203dc0b3110100a603d80f1015200a407440f1802600646c7407b9b1a3aa40128eaa80870384021405b849a01ea027c05b090a013a005c17f001500d60bf87ce800f05fc01a800680d701ac003403d807a001a045c17f011501ce0398006815302a400340ef82fe229a074c0e9000d03b60bf885281d705fc0ae40bd82fe02f2073c17f02b103960bf846a8187030c00340e382fe129a070c17f0549037e2cc800681bb16f400340db82fe1ea206cc17f0dd1035e0bf818e81ab1cac00340d382fe24ea068ca11000d033e58e8006819b192400340cb968a001a064c17f057d031658a8006818305fc42340bf9c8e001a05dce23000d02e62cd8006816f164c00340b58b1e001a059c5dd000d02be2c58006815b15dc00340ab8aea001a053c17f134102960bf8998814705fc48140a182fe0af204ec17f1349026e264800681331334003409782fe268a049c4cf000d02462c88006811f165c0034089800e05fc0e1400d800e177404284b7168a0032042c065010a1b7423e8941000a27442828053007626da042c17f00ca14b46d48853000a274203ac17f04d10196032890480e305fc4cd40659102001c03589d512ba05fc4cc80651f0e01b2032c97500c72574031806d107e001c0bf80f11332220403585dd139a275406982cf128200bc4c44063800e220401e810500da22044e38011107e05fc00380f1133201ac2ee89d5059e2624017821d10a63fb46fd405d88ae220202cc00700d62202027c065117501367178ed307963b42025c3cf13b9011e20e8888808b000c5048a048087365475c80251d6d01066cd8ec100523b0a01dc4610a4e137c36e836b08a100d62a584c9099a15d413680351f823fd425a4039842e195c3238a7f03bd001e003801e806f117c11e402986561c9a012c32f0e4d00661998726802f0fcc3934013864e1c9a008c3e70e4d003e18c8726801b130c393400b933627841518976800f02247d880068013024447e400785ce002400b85811102001c4b28167134200642a3829903d21bec32b86f90bf61bcc3388f75009e005c01c80a709fa263403889ff001636a44fd400b8d463b5442140079102058c31b8881073e) (ReplayFast.packedGroup 4 0x3e4fc8567005e003a004c4b7005626dc4e6803b13a1001600480190002001441f40098022061c00a80190126026402c88e5096e035c0328081002e10ac48689010012159c22f82270cbe004c2fb4017814e0b3c4c640118022016401588e5002e006425b80a500ca25d4076894112ba28d44c48293045e00e437284990006273a00bc88100d6239400c8001096e0084016801f0c7a0a4401780770036220403588e50852273400b89d0803725cc4df89c3137208bc00d401f910201ac472801f008e107420f80a5006626da010c88100d6239400c8001013613ec010805f00ca10ac47e80a3120224343bc85091515008600c809b0126000400280d50a3601142f6807d1971006e2b4801a8033008405688810166115c05b400d801a273200bc5050075005627b81c700ad004e1de83bb02e208ea008c2410041003e053822b1319000605a8000800f02bc00040038002000c04d8099000e12dc048807f01060c3c01482f907460e341d4806b011a3ca4173800f01da033c4e688e511862742007c001013202440008075048201ac03688e5002e3b8c52e8ee91dda093c1288e85070a021c77181831dd5001e0008003013201fc0038f290156220402c839b05ce0054645800f009e0042007c00100060264440839b05ce005464580591e52)) (q (ReplayFast.packedGroup 2 0xac03282990752003406784fb0186017c0e980348007000c00e82e68007001400c800309a9001602c88e50032000425b8099012600140228009001e005400b8013013a014c00540178ace10ac50080531219005602c88e500ca014c4e840138032000404c8059008a00bc02c88e50022061c06b822b00dd) (ReplayFast.packedGroup 1 0x2d000200ac00c84b7014a03b4220400180b2239400881870032000400380050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24118 : (runProg 6 (evenMask 217) (s24118,get4 s24118 0) p24118).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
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
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h64 h76 h79 h80 h84 h87 h90 h99 h104 h106 h107 h109 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u16 := (R u80 Z758 80)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s24118 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4434 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1132 7),(R (R Z5183 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2285,(R Z6004 u99 99),Z2285,Z2285⟩,⟨Z3352,(R Z7135 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z4757 u20 20) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1476,(R (R Z5376 u90 90) u106 106),Z1476,Z1476⟩,⟨(R (R Z2585 u54 54) u58 58),Z6244,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3613,(R Z7596 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4907 u20 20) u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1734,(R Z5588 u106 106),Z1734,Z1734⟩,⟨Z2825,(R Z6506 u99 99),Z2825,Z2825⟩,Z3875⟩,⟨⟨(R u65 Z853 65),(R (R Z5098 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1990 7),(R Z5770 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,Z6794,Z3071,Z3071⟩,(R (R (R Z4154 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4554 u106 106) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),Z5234,(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6058,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3422,(R Z7238 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z290,(R (R Z4792 u76 76) u90 90),Z290,Z290⟩,⟨Z1557,(R Z5413 u90 90),Z1557,Z1557⟩,⟨Z2643,(R Z6362 u28 28),Z2643,Z2643⟩,⟨Z3661,(R Z7695 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z548,(R Z4969 u106 106),Z548,Z548⟩,⟨Z1790,Z5648,Z1790,Z1790⟩,⟨(R (R Z2876 u87 87) u120 120),(R Z6562 u28 28),(R (R Z2876 u87 87) u120 120),(R (R Z2876 u87 87) u120 120)⟩,(R Z3998 u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5121 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 (R Z2078 u72 72) 104),(R Z5797 u107 107),(R u104 (R Z2078 u72 72) 104),(R u104 (R Z2078 u72 72) 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6854,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R Z4187 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4616 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1341,(R (R Z5277 u107 107) u109 109),Z1341,Z1341⟩,⟨Z2427,Z6126,Z2427,Z2427⟩,⟨Z3505,Z7288,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z317 7),(R Z4836 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z5467 u106 106),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u56 Z2677 56),(R Z6410 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3760,(R Z7744 u28 28),Z3760,Z3760⟩⟩,⟨⟨Z657,(R (R (R Z5063 u20 20) u84 84) u106 106),Z657,Z657⟩,⟨Z1860,(R Z5683 u109 109),Z1860,Z1860⟩,⟨(R u121 Z2953 121),Z6626,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4058 u90 90)⟩,⟨⟨Z1046,(R (R Z5143 u20 20) u84 84),Z1046,Z1046⟩,⟨(R u46 Z2149 46),(R Z5833 u109 109),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6965,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4251⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4691,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1391,(R (R Z5330 u90 90) u106 106),Z1391,Z1391⟩,⟨(R u57 Z2512 57),Z6178,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3564,(R Z7515 u99 99),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4867 u76 76) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1659,Z5502,Z1659,Z1659⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6454 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3829,Z7796,Z3829,Z3829⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1920,(R Z5728 u109 109),Z1920,Z1920⟩,⟨(R u57 Z3020 57),Z6708,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5164 u20 20) u84 84) u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2248,Z5962,Z2248,Z2248⟩,⟨(R u126 Z3306 126),Z7024,(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4332 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4475 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1141 7),(R (R Z5189 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6016,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3372,(R Z7155 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1497,(R (R Z5381 u90 90) u106 106),Z1497,Z1497⟩,⟨Z2602,Z6260,Z2602,Z2602⟩,⟨Z3617,(R Z7616 u99 99),Z3617,Z3617⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z4913 u20 20) u84 84) u109 109),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1750,(R (R Z5609 u106 106) u109 109),Z1750,Z1750⟩,⟨(R u56 Z2830 56),Z6520,(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3884⟩,⟨⟨Z869,(R (R (R Z5105 u20 20) u84 84) u106 106),Z869,Z869⟩,⟨(R u7 Z1996 7),(R Z5778 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6825,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R (R Z4162 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4566 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1244 57),(R Z5249 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6074 u99 99),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3428,(R (R Z7250 u28 28) u99 99),Z3428,Z3428⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4804 u76 76) u107 107),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1575,Z5426,Z1575,Z1575⟩,⟨Z2657,Z6370,Z2657,Z2657⟩,⟨Z3668,(R Z7705 u99 99),Z3668,Z3668⟩⟩,⟨⟨Z599,(R Z5004 u109 109),Z599,Z599⟩,⟨Z1821,(R (R Z5663 u106 106) u107 107),Z1821,Z1821⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z6570,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩,(R Z4007 u76 76)⟩,⟨⟨(R Z942 u20 20),(R (R Z5126 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R u104 (R Z2082 u72 72) 104) u120 120),(R Z5806 u107 107),(R (R u104 (R Z2082 u72 72) 104) u120 120),(R (R u104 (R Z2082 u72 72) 104) u120 120)⟩,⟨(R u126 Z3200 126),Z6878,(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4200⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4624 u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1365 u28 28),(R Z5286 u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2451 u79 79) u109 109),Z6136,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3521,(R Z7322 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z335 7),(R Z4848 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5473 u107 107) u109 109),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2694,(R Z6422 u99 99),Z2694,Z2694⟩,⟨Z3780,(R (R Z7753 u28 28) u99 99),Z3780,Z3780⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z5067 u20 20) u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1864,Z5696,Z1864,Z1864⟩,⟨(R u121 Z2957 121),(R Z6642 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4079⟩,⟨⟨Z1067,(R (R (R (R Z5149 u20 20) u84 84) u106 106) u109 109),Z1067,Z1067⟩,⟨Z2194,Z5842,Z2194,Z2194⟩,⟨Z3256,Z6980,Z3256,Z3256⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5345 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2538 121),Z6192,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3572,(R Z7532 u99 99),Z3572,Z3572⟩⟩,⟨⟨Z436,(R (R Z4872 u76 76) u107 107),Z436,Z436⟩,⟨(R u1 Z1672 1),(R Z5513 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2761,(R Z6466 u99 99),Z2761,Z2761⟩,⟨Z3835,Z7804,Z3835,Z3835⟩⟩,⟨⟨(R u80 (R (R Z808 u72 72) u79 79) 80),(R (R (R Z5084 u20 20) u84 84) u90 90),(R u80 (R (R Z808 u72 72) u79 79) 80),(R u80 (R (R Z808 u72 72) u79 79) 80)⟩,⟨Z1924,(R (R Z5754 u106 106) u107 107),Z1924,Z1924⟩,⟨(R u57 Z3030 57),Z6720,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4132 u20 20) u84 84)⟩,⟨⟨Z1105,(R (R (R Z5168 u20 20) u84 84) u109 109),Z1105,Z1105⟩,⟨Z2252,Z5978,Z2252,Z2252⟩,⟨Z3320,(R Z7043 u28 28),Z3320,Z3320⟩,Z4347⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4506,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1148 7),(R Z5201 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 Z2300 46),Z6024,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3384,Z7204,Z3384,Z3384⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4767 u20 20) u76 76) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u126 Z1535 126),(R (R Z5391 u90 90) u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2611,Z6284,Z2611,Z2611⟩,⟨Z3633,Z7639,Z3633,Z3633⟩⟩,⟨⟨Z515,(R (R Z4919 u20 20) u84 84),Z515,Z515⟩,⟨(R Z1760 u106 106),(R Z5618 u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2862,Z6532,Z2862,Z2862⟩,(R Z3976 u76 76)⟩,⟨⟨(R Z887 u20 20),(R (R Z5111 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5785 u106 106),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3117,Z6835,Z3117,Z3117⟩,(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4584 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1276 121),(R (R Z5268 u106 106) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2402,Z6094,Z2402,Z2402⟩,⟨Z3445,(R Z7258 u99 99),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z302 7),(R Z4811 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1580,(R Z5444 u106 106),Z1580,Z1580⟩,⟨(R Z2663 u99 99),Z6386,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3716,(R Z7716 u99 99),Z3716,Z3716⟩⟩,⟨⟨Z623,(R Z5019 u106 106),Z623,Z623⟩,⟨Z1828,(R Z5668 u106 106),Z1828,Z1828⟩,⟨(R u57 Z2941 57),Z6580,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z5132 u20 20) u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u57 Z2097 57),(R Z5818 u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3206 126),Z6906,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4215 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4643 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1373,(R Z5291 u109 109),Z1373,Z1373⟩,⟨(R (R (R Z2479 u16 16) u40 40) u64 64),Z6148,(R (R (R Z2479 u16 16) u40 40) u64 64),(R (R (R Z2479 u16 16) u40 40) u64 64)⟩,⟨Z3528,(R Z7370 u99 99),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z389 1),(R Z4857 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u80 Z1640 80),(R Z5481 u109 109),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2713 u120 120),Z6436,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3801,(R Z7765 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R u80 Z690 80),(R (R Z5072 u20 20) u84 84),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1885,(R Z5711 u106 106),Z1885,Z1885⟩,⟨(R u121 Z2961 121),(R Z6652 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4091 u109 109)⟩,⟨⟨Z1074,(R (R (R Z5153 u20 20) u84 84) u106 106),Z1074,Z1074⟩,⟨Z2207,Z5862,Z2207,Z2207⟩,⟨Z3260,(R Z6999 u28 28),Z3260,Z3260⟩,(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4742 u76 76) u107 107),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5355 u90 90) u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u121 Z2548 121),(R Z6206 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,(R Z7581 u99 99),Z3591,Z3591⟩⟩,⟨⟨Z452,(R (R Z4881 u76 76) u109 109),Z452,Z452⟩,⟨(R u65 Z1703 65),(R (R Z5551 u107 107) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2770,Z6484,Z2770,Z2770⟩,⟨Z3858,(R Z7821 u99 99),Z3858,Z3858⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5089 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1953 104),(R (R Z5760 u106 106) u107 107),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u57 Z3034 57),(R Z6741 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4138 u20 20) u84 84)⟩,⟨⟨Z1114,(R (R Z5173 u20 20) u84 84),Z1114,Z1114⟩,⟨Z2256,Z5988,Z2256,Z2256⟩,⟨Z3324,(R Z7097 u28 28),Z3324,Z3324⟩,(R Z4384 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4524 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1203 u20 20),Z5215,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2321 u61 61),Z6040,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3390,(R Z7220 u99 99),Z3390,Z3390⟩⟩,⟨⟨Z268,(R Z4782 u76 76),Z268,Z268⟩,⟨(R u126 Z1546 126),(R (R Z5396 u90 90) u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2620,Z6354,Z2620,Z2620⟩,⟨Z3645,(R Z7669 u99 99),Z3645,Z3645⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4935,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1773,(R Z5628 u109 109),Z1773,Z1773⟩,⟨(R Z2872 u120 120),(R Z6546 u28 28),(R Z2872 u120 120),(R Z2872 u120 120)⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5117 u20 20) u84 84) u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z2057 104),(R (R Z5791 u107 107) u109 109),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z3121,(R (R Z6841 u28 28) u99 99),Z3121,Z3121⟩,(R (R Z4182 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4603 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5272 u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2413,Z6114,Z2413,Z2413⟩,⟨Z3491,Z7268,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4828 u76 76) u106 106),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1600 u79 79) u87 87),Z5463,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R u56 Z2667 56),Z6400,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3735,(R Z7737 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R (R Z5058 u20 20) u84 84),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R u104 Z1855 104),(R Z5676 u107 107),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6602 u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4035 u76 76)⟩,⟨⟨Z1023,(R (R (R Z5139 u20 20) u84 84) u107 107),Z1023,Z1023⟩,⟨Z2140,(R Z5824 u109 109),Z2140,Z2140⟩,⟨Z3230,Z6955,Z3230,Z3230⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4659,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1384,(R (R Z5317 u90 90) u106 106),Z1384,Z1384⟩,⟨(R u80 Z2499 80),Z6162,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3545,(R Z7505 u99 99),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4861 u76 76) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u80 Z1649 80),(R Z5486 u109 109),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6444,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3823,(R Z7778 u99 99),Z3823,Z3823⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1897,(R Z5716 u106 106),Z1897,Z1897⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6690,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4116⟩,⟨⟨Z1079,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1079,Z1079⟩,⟨Z2243,Z5954,Z2243,Z2243⟩,⟨(R u126 Z3293 126),(R Z7018 u99 99),(R u126 Z3293 126),(R u126 Z3293 126)⟩,(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z4751 u20 20) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5372 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2576,Z6224,Z2576,Z2576⟩,⟨Z3606,(R Z7591 u28 28),Z3606,Z3606⟩⟩,⟨⟨Z460,(R Z4893 u76 76),Z460,Z460⟩,⟨Z1723,(R Z5562 u109 109),Z1723,Z1723⟩,⟨(R u126 Z2815 126),(R Z6496 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3862,Z7851,Z3862,Z3862⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5094 u20 20) u84 84) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1963 104),(R (R Z5764 u106 106) u109 109),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z3055 121),Z6755,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4144 u20 20) u84 84)⟩,⟨⟨Z1125,(R (R Z5178 u20 20) u84 84),Z1125,Z1125⟩,⟨Z2261,Z5996,Z2261,Z2261⟩,⟨Z3333,(R Z7121 u99 99),Z3333,Z3333⟩,Z4399⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4447,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1135 7),(R (R Z5185 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6006,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3353,Z7141,Z3353,Z3353⟩⟩,⟨⟨Z194,(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),Z194,Z194⟩,⟨Z1487,(R (R Z5377 u90 90) u106 106),Z1487,Z1487⟩,⟨(R (R Z2586 u54 54) u58 58),Z6248,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3614,(R Z7605 u99 99),Z3614,Z3614⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4908 u20 20) u84 84),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1736,(R Z5598 u106 106),Z1736,Z1736⟩,⟨(R u56 Z2826 56),(R Z6508 u99 99),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3880⟩,⟨⟨(R u65 Z854 65),(R (R Z5101 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1992 7),(R Z5772 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6795,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R (R (R Z4155 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4556 u106 106) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1235,(R Z5237 u106 106),Z1235,Z1235⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6060,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3424,(R Z7241 u99 99),Z3424,Z3424⟩⟩,⟨⟨Z291,(R (R Z4793 u76 76) u90 90),Z291,Z291⟩,⟨Z1560,Z5419,Z1560,Z1560⟩,⟨Z2646,(R Z6364 u28 28),Z2646,Z2646⟩,⟨Z3663,(R Z7696 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z550,(R Z4971 u109 109),Z550,Z550⟩,⟨Z1791,(R Z5653 u106 106),Z1791,Z1791⟩,⟨(R Z2877 u87 87),(R Z6564 u28 28),(R Z2877 u87 87),(R Z2877 u87 87)⟩,(R Z3999 u76 76)⟩,⟨⟨Z917,(R (R Z5122 u20 20) u84 84),Z917,Z917⟩,⟨(R (R u104 (R Z2079 u72 72) 104) u120 120),(R Z5800 u107 107),(R (R u104 (R Z2079 u72 72) 104) u120 120),(R (R u104 (R Z2079 u72 72) 104) u120 120)⟩,⟨(R u126 Z3195 126),(R Z6865 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4188 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4618 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1358,(R Z5278 u107 107),Z1358,Z1358⟩,⟨Z2435,Z6128,Z2435,Z2435⟩,⟨Z3506,Z7289,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4839 u76 76) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1606,(R Z5469 u106 106),Z1606,Z1606⟩,⟨(R u56 Z2678 56),(R Z6412 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3775,(R (R Z7750 u28 28) u99 99),Z3775,Z3775⟩⟩,⟨⟨(R u46 Z661 46),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u104 Z1861 104),(R Z5686 u109 109),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u121 Z2954 121),Z6628,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4060 u90 90)⟩,⟨⟨Z1049,(R (R Z5144 u20 20) u84 84),Z1049,Z1049⟩,⟨Z2151,(R Z5834 u109 109),Z2151,Z2151⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6972 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,Z4252⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4706,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1392,(R Z5338 u90 90),Z1392,Z1392⟩,⟨(R u57 Z2518 57),Z6180,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3566,Z7518,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4868 u76 76) u107 107) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1663 1),Z5504,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6456 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3830,(R Z7799 u99 99),Z3830,Z3830⟩⟩,⟨⟨(R u80 Z800 80),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1921 u109 109),(R Z5730 u109 109),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u57 Z3021 57),Z6710,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R (R Z4128 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5165 u20 20) u84 84) u109 109),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2249,Z5964,Z2249,Z2249⟩,⟨(R Z3315 u120 120),Z7026,(R Z3315 u120 120),(R Z3315 u120 120)⟩,(R Z4334 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4478 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1143 7),(R (R Z5192 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6018,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3373,Z7167,Z3373,Z3373⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1498,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1498,Z1498⟩,⟨Z2607,Z6264,Z2607,Z2607⟩,⟨Z3619,Z7628,Z3619,Z3619⟩⟩,⟨⟨Z493,(R (R Z4915 u20 20) u84 84),Z493,Z493⟩,⟨Z1754,(R Z5613 u106 106),Z1754,Z1754⟩,⟨(R u56 Z2834 56),Z6524,(R u56 Z2834 56),(R u56 Z2834 56)⟩,Z3886⟩,⟨⟨Z873,(R (R (R Z5107 u20 20) u84 84) u109 109),Z873,Z873⟩,⟨(R u7 Z1997 7),(R Z5779 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3106,(R Z6829 u28 28),Z3106,Z3106⟩,(R (R Z4166 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4567 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1245 57),(R Z5250 u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z6076 u99 99),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3430,(R Z7253 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4805 u76 76) u109 109),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1577,(R Z5433 u106 106),Z1577,Z1577⟩,⟨(R Z2660 u99 99),(R Z6374 u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3703,Z7708,Z3703,Z3703⟩⟩,⟨⟨Z609,(R (R Z5012 u106 106) u107 107),Z609,Z609⟩,⟨Z1822,(R (R Z5664 u106 106) u109 109),Z1822,Z1822⟩,⟨(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),Z6572,(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64)⟩,(R (R Z4010 u76 76) u106 106)⟩,⟨⟨Z943,(R (R Z5127 u20 20) u84 84),Z943,Z943⟩,⟨(R u57 Z2086 57),(R Z5810 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3201 126),Z6879,(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4204⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4627 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1368,(R Z5287 u109 109),Z1368,Z1368⟩,⟨(R (R Z2452 u79 79) u107 107),Z6138,(R (R Z2452 u79 79) u107 107),(R (R Z2452 u79 79) u107 107)⟩,⟨Z3522,Z7337,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4849 u76 76) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u80 Z1635 80),(R Z5474 u107 107),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2695,(R Z6424 u99 99),Z2695,Z2695⟩,⟨Z3783,(R Z7757 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z5068 u20 20) u84 84),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R Z1868 u99 99),Z5700,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u121 Z2958 121),(R Z6644 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4082 u106 106)⟩,⟨⟨(R Z1070 u87 87),(R (R (R Z5150 u20 20) u84 84) u106 106),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2196,Z5846,Z2196,Z2196⟩,⟨Z3257,(R Z6985 u99 99),Z3257,Z3257⟩,(R (R Z4274 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4737 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5346 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2541 121),(R Z6196 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3574,Z7564,Z3574,Z3574⟩⟩,⟨⟨Z440,(R (R Z4874 u76 76) u107 107),Z440,Z440⟩,⟨(R u65 Z1692 65),(R Z5532 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2766,(R Z6468 u99 99),Z2766,Z2766⟩,⟨Z3837,Z7812,Z3837,Z3837⟩⟩,⟨⟨(R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80)⟩,⟨(R u46 Z1929 46),(R (R Z5755 u106 106) u107 107),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u57 Z3031 57),(R Z6738 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4133 u20 20) u84 84)⟩,⟨⟨Z1107,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1107,Z1107⟩,⟨Z2253,Z5980,Z2253,Z2253⟩,⟨Z3321,Z7044,Z3321,Z3321⟩,Z4379⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4515 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1149 7),(R Z5206 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u46 Z2302 46),Z6026,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3385,(R Z7208 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4772 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u126 Z1536 126),(R (R Z5392 u90 90) u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2612,Z6292,Z2612,Z2612⟩,⟨Z3641,Z7641,Z3641,Z3641⟩⟩,⟨⟨Z517,(R (R Z4920 u20 20) u84 84),Z517,Z517⟩,⟨(R Z1762 u106 106),(R Z5623 u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2863,(R Z6538 u28 28),Z2863,Z2863⟩,(R (R (R Z3978 u20 20) u76 76) u84 84)⟩,⟨⟨Z897,(R (R Z5114 u20 20) u84 84),Z897,Z897⟩,⟨(R u71 Z2018 71),(R Z5788 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3118,Z6837,Z3118,Z3118⟩,(R (R Z4174 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4587 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1277 121),(R (R Z5269 u106 106) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2404,Z6100,Z2404,Z2404⟩,⟨Z3446,Z7261,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4816 u76 76) u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1583,(R Z5446 u109 109),Z1583,Z1583⟩,⟨(R Z2664 u99 99),Z6390,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3718,Z7729,Z3718,Z3718⟩⟩,⟨⟨Z625,(R (R Z5021 u107 107) u109 109),Z625,Z625⟩,⟨Z1833,(R Z5671 u106 106),Z1833,Z1833⟩,⟨(R u57 Z2945 57),Z6592,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4026 u76 76)⟩,⟨⟨(R Z967 u84 84),(R (R Z5133 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2099 57),(R Z5819 u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3208 126),(R Z6910 u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4646 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1375,Z5297,Z1375,Z1375⟩,⟨(R u104 Z2485 104),Z6154,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3530,(R Z7379 u99 99),Z3530,Z3530⟩⟩,⟨⟨(R u1 Z392 1),(R Z4858 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u80 Z1642 80),(R Z5482 u109 109),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6438,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3803,(R Z7767 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u80 Z692 80),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1888,(R Z5712 u106 106),Z1888,Z1888⟩,⟨(R u121 Z2962 121),Z6664,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4092 u109 109)⟩,⟨⟨(R Z1075 u87 87),(R (R (R Z5155 u20 20) u84 84) u106 106),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2210,Z5864,Z2210,Z2210⟩,⟨Z3261,Z7003,Z3261,Z3261⟩,(R (R Z4283 u90 90) u109 109)⟩⟩,⟨⟨⟨Z163,(R Z4745 u76 76),Z163,Z163⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5363 u90 90) u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2550 121),(R Z6208 u99 99),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3593,(R Z7588 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z453,(R (R Z4882 u76 76) u109 109),Z453,Z453⟩,⟨(R u65 Z1704 65),(R Z5558 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2803 126),Z6486,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3859,(R Z7827 u99 99),Z3859,Z3859⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5091 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1954 104),(R (R Z5761 u106 106) u109 109),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z3045 121),Z6744,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4139 u20 20) u84 84)⟩,⟨⟨Z1118,(R (R Z5174 u20 20) u84 84),Z1118,Z1118⟩,⟨Z2257,(R Z5990 u28 28),Z2257,Z2257⟩,⟨Z3325,(R Z7100 u99 99),Z3325,Z3325⟩,(R Z4390 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4531,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R Z5225 u106 106),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6048,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3412,Z7225,Z3412,Z3412⟩⟩,⟨⟨Z269,(R (R Z4785 u76 76) u90 90),Z269,Z269⟩,⟨Z1553,(R Z5402 u90 90),Z1553,Z1553⟩,⟨Z2623,Z6356,Z2623,Z2623⟩,⟨Z3647,(R Z7689 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R Z4946 u90 90),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1787,(R Z5630 u109 109),Z1787,Z1787⟩,⟨(R (R Z2873 u87 87) u120 120),(R Z6548 u28 28),(R (R Z2873 u87 87) u120 120),(R (R Z2873 u87 87) u120 120)⟩,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5118 u20 20) u84 84) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z2058 104),(R (R Z5794 u107 107) u109 109),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3123,(R Z6844 u28 28),Z3123,Z3123⟩,(R (R Z4183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4606 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5273 u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2415,Z6118,Z2415,Z2415⟩,⟨Z3498,(R Z7274 u99 99),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4829 u76 76) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1601 u87 87),(R (R Z5464 u106 106) u107 107),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨Z2668,Z6404,Z2668,Z2668⟩,⟨Z3754,(R Z7738 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z5059 u20 20) u84 84),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u104 Z1856 104),(R Z5678 u107 107),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u121 Z2949 121),Z6614,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4046 u76 76)⟩,⟨⟨Z1030,(R (R (R Z5140 u20 20) u84 84) u109 109),Z1030,Z1030⟩,⟨(R u46 Z2141 46),(R Z5827 u109 109),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3231,Z6957,Z3231,Z3231⟩,Z4239⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4660,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1388,(R (R Z5318 u90 90) u107 107),Z1388,Z1388⟩,⟨(R u104 (R u80 Z2500 80) 104),Z6164,(R u104 (R u80 Z2500 80) 104),(R u104 (R u80 Z2500 80) 104)⟩,⟨Z3546,Z7508,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4862 u76 76) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u80 Z1651 80),(R Z5487 u109 109),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2719,Z6446,Z2719,Z2719⟩,⟨Z3826,(R Z7779 u99 99),Z3826,Z3826⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1900,(R (R Z5717 u107 107) u109 109),Z1900,Z1900⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6694,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4119⟩,⟨⟨Z1082,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1082,Z1082⟩,⟨Z2244,Z5956,Z2244,Z2244⟩,⟨(R u126 Z3294 126),(R Z7019 u99 99),(R u126 Z3294 126),(R u126 Z3294 126)⟩,Z4315⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5373 u90 90) u106 106) u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6226,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3609,(R Z7593 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z461,(R (R Z4904 u20 20) u84 84),Z461,Z461⟩,⟨Z1724,(R Z5565 u109 109),Z1724,Z1724⟩,⟨(R u126 Z2816 126),Z6500,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3864,Z7852,Z3864,Z3864⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5095 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1966 104),(R (R Z5766 u106 106) u109 109),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z3057 121),(R Z6757 u99 99),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R Z4146 u20 20) u84 84)⟩,⟨⟨Z1126,(R (R Z5179 u20 20) u84 84),Z1126,Z1126⟩,⟨Z2262,Z5998,Z2262,Z2262⟩,⟨Z3335,Z7124,Z3335,Z3335⟩,Z4407⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4471,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1137 7),(R (R Z5186 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6008,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3357,Z7148,Z3357,Z3357⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1495,(R (R Z5378 u90 90) u106 106),Z1495,Z1495⟩,⟨Z2589,Z6252,Z2589,Z2589⟩,⟨Z3615,Z7608,Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z4911 u20 20) u84 84) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1741,(R Z5600 u109 109),Z1741,Z1741⟩,⟨(R u56 Z2827 56),Z6512,(R u56 Z2827 56),(R u56 Z2827 56)⟩,Z3881⟩,⟨⟨(R u65 Z856 65),(R (R Z5102 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1993 7),(R Z5774 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6808 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R (R (R Z4156 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4559 u106 106) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u57 Z1239 57),(R Z5239 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6064 u28 28),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3425,Z7244,Z3425,Z3425⟩⟩,⟨⟨Z292,(R (R Z4797 u76 76) u90 90),Z292,Z292⟩,⟨Z1566,(R Z5421 u106 106),Z1566,Z1566⟩,⟨Z2648,Z6366,Z2648,Z2648⟩,⟨Z3665,(R Z7698 u99 99),Z3665,Z3665⟩⟩,⟨⟨Z555,(R Z4981 u106 106),Z555,Z555⟩,⟨Z1818,(R Z5655 u109 109),Z1818,Z1818⟩,⟨(R u56 Z2885 56),(R Z6566 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R Z4002 u76 76)⟩,⟨⟨(R Z938 u20 20),(R (R Z5123 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R u104 (R Z2080 u72 72) 104) u120 120),(R Z5801 u107 107),(R (R u104 (R Z2080 u72 72) 104) u120 120),(R (R u104 (R Z2080 u72 72) 104) u120 120)⟩,⟨(R u126 Z3197 126),(R Z6866 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4197⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4619 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1363 u28 28),(R Z5283 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2449 u79 79) u107 107) u109 109),(R Z6130 u28 28),(R (R (R Z2449 u79 79) u107 107) u109 109),(R (R (R Z2449 u79 79) u107 107) u109 109)⟩,⟨Z3517,Z7292,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4840 u76 76) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5471 u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2680,Z6416,Z2680,Z2680⟩,⟨Z3776,(R (R Z7751 u28 28) u99 99),Z3776,Z3776⟩⟩,⟨⟨(R u46 Z670 46),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u104 Z1862 104),Z5691,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 Z2955 121),(R Z6632 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4064⟩,⟨⟨Z1056,(R (R Z5146 u20 20) u84 84),Z1056,Z1056⟩,⟨(R u46 Z2154 46),(R Z5837 u109 109),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3246,Z6976,Z3246,Z3246⟩,(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4707,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1393,(R (R Z5342 u90 90) u106 106),Z1393,Z1393⟩,⟨(R u57 Z2524 57),Z6184,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3568,Z7520,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4869 u76 76) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1666 1),Z5510,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6460,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3832,(R Z7800 u99 99),Z3832,Z3832⟩⟩,⟨⟨(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80)⟩,⟨(R Z1922 u109 109),(R Z5731 u109 109),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u57 Z3022 57),Z6717,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4130 u20 20) u84 84)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5166 u20 20) u84 84) u109 109),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2250,Z5968,Z2250,Z2250⟩,⟨Z3318,Z7037,Z3318,Z3318⟩,(R Z4335 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4482 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1145 7),(R (R Z5198 u90 90) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 Z2297 46),Z6020,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3375,Z7168,Z3375,Z3375⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1499,(R (R Z5383 u90 90) u107 107),Z1499,Z1499⟩,⟨Z2608,(R Z6268 u99 99),Z2608,Z2608⟩,⟨Z3620,Z7630,Z3620,Z3620⟩⟩,⟨⟨Z503,(R (R Z4916 u20 20) u84 84),Z503,Z503⟩,⟨Z1757,(R Z5615 u106 106),Z1757,Z1757⟩,⟨Z2836,Z6526,Z2836,Z2836⟩,(R Z3974 u76 76)⟩,⟨⟨Z882,(R (R Z5109 u20 20) u84 84),Z882,Z882⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5781 u106 106),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3114,Z6831,Z3114,Z3114⟩,(R (R Z4168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4575 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1248 57),(R Z5258 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6080,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3441,(R Z7255 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z296 u72 72),(R Z4806 u76 76),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1578,(R Z5435 u109 109),Z1578,Z1578⟩,⟨Z2661,Z6378,Z2661,Z2661⟩,⟨Z3712,(R Z7714 u99 99),Z3712,Z3712⟩⟩,⟨⟨Z620,(R Z5015 u106 106),Z620,Z620⟩,⟨Z1826,(R Z5665 u106 106),Z1826,Z1826⟩,⟨(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64),(R Z6574 u99 99),(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64)⟩,(R (R Z4011 u76 76) u106 106)⟩,⟨⟨Z958,(R (R (R Z5128 u20 20) u84 84) u106 106),Z958,Z958⟩,⟨(R u57 Z2089 57),(R Z5816 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3203 126),Z6903,(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4635 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1369,(R Z5288 u109 109),Z1369,Z1369⟩,⟨(R (R (R Z2453 u79 79) u107 107) u109 109),(R Z6142 u99 99),(R (R (R Z2453 u79 79) u107 107) u109 109),(R (R (R Z2453 u79 79) u107 107) u109 109)⟩,⟨Z3524,(R Z7346 u99 99),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4851 u76 76) u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1637,(R Z5479 u107 107),Z1637,Z1637⟩,⟨Z2700,Z6428,Z2700,Z2700⟩,⟨Z3784,(R Z7763 u28 28),Z3784,Z3784⟩⟩,⟨⟨Z683,(R (R Z5069 u20 20) u84 84),Z683,Z683⟩,⟨Z1871,(R (R Z5709 u106 106) u109 109),Z1871,Z1871⟩,⟨(R u121 Z2959 121),(R Z6646 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4083 u106 106)⟩,⟨⟨(R Z1072 u87 87),(R (R (R Z5151 u20 20) u84 84) u106 106),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2197,Z5852,Z2197,Z2197⟩,⟨Z3258,Z6988,Z3258,Z3258⟩,(R (R Z4275 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4739 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5353 u90 90) u106 106),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u121 Z2542 121),Z6200,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3575,(R Z7568 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z443,(R (R Z4875 u76 76) u107 107),Z443,Z443⟩,⟨(R u65 Z1694 65),(R (R Z5542 u106 106) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2767,Z6472,Z2767,Z2767⟩,⟨Z3839,Z7814,Z3839,Z3839⟩⟩,⟨⟨Z811,(R (R (R Z5087 u20 20) u84 84) u90 90),Z811,Z811⟩,⟨Z1931,(R (R Z5757 u106 106) u107 107),Z1931,Z1931⟩,⟨(R u57 Z3032 57),Z6739,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4135 u20 20) u84 84)⟩,⟨⟨Z1108,(R (R (R Z5171 u20 20) u84 84) u109 109),Z1108,Z1108⟩,⟨Z2254,Z5984,Z2254,Z2254⟩,⟨Z3322,(R Z7046 u99 99),Z3322,Z3322⟩,Z4380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4516 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1182,(R Z5212 u106 106),Z1182,Z1182⟩,⟨(R u46 Z2304 46),Z6028,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3386,Z7211,Z3386,Z3386⟩⟩,⟨⟨Z247,(R (R Z4774 u76 76) u106 106),Z247,Z247⟩,⟨(R u126 Z1541 126),(R (R Z5393 u90 90) u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2613,Z6350,Z2613,Z2613⟩,⟨Z3642,(R Z7650 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z518,Z4923,Z518,Z518⟩,⟨(R Z1763 u106 106),(R Z5625 u109 109),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2865,(R (R Z6542 u28 28) u99 99),Z2865,Z2865⟩,(R Z3982 u76 76)⟩,⟨⟨Z909,(R (R Z5115 u20 20) u84 84),Z909,Z909⟩,⟨(R u71 Z2019 71),(R (R Z5789 u107 107) u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3119,(R Z6839 u28 28),Z3119,Z3119⟩,(R (R Z4175 u20 20) u84 84)⟩⟩,⟨⟨⟨Z35,(R (R Z4590 u107 107) u109 109),Z35,Z35⟩,⟨(R u121 Z1279 121),(R Z5270 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2407,Z6102,Z2407,Z2407⟩,⟨Z3447,Z7262,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4817 u76 76) u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1586,(R Z5454 u106 106),Z1586,Z1586⟩,⟨(R Z2665 u99 99),Z6394,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3729,Z7732,Z3729,Z3729⟩⟩,⟨⟨Z631,Z5047,Z631,Z631⟩,⟨Z1834,(R (R Z5672 u107 107) u109 109),Z1834,Z1834⟩,⟨(R u57 Z2946 57),Z6594,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4027 u76 76)⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R Z5136 u20 20) u84 84),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z2105,(R Z5821 u109 109),Z2105,Z2105⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6913,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,(R Z4223 u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4647 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1376,Z5305,Z1376,Z1376⟩,⟨(R u104 (R u80 Z2489 80) 104),Z6158,(R u104 (R u80 Z2489 80) 104),(R u104 (R u80 Z2489 80) 104)⟩,⟨Z3531,(R Z7491 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4859 u76 76) u106 106) u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u80 Z1644 80),(R Z5483 u109 109),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6440,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3805,(R Z7769 u99 99),Z3805,Z3805⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z5074 u20 20) u84 84) u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1893,(R Z5713 u106 106),Z1893,Z1893⟩,⟨(R u121 Z2963 121),Z6666,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4099⟩,⟨⟨Z1076,(R (R (R Z5156 u20 20) u84 84) u106 106),Z1076,Z1076⟩,⟨Z2213,Z5868,Z2213,Z2213⟩,⟨Z3263,Z7012,Z3263,Z3263⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4746 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1447,(R (R Z5365 u90 90) u109 109),Z1447,Z1447⟩,⟨(R u121 Z2551 121),Z6212,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3594,(R Z7589 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z456,(R Z4887 u76 76),Z456,Z456⟩,⟨(R Z1706 u99 99),(R Z5560 u109 109),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u126 Z2806 126),Z6492,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3860,(R Z7828 u99 99),Z3860,Z3860⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5092 u20 20) u84 84) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1957,(R (R Z5762 u106 106) u109 109),Z1957,Z1957⟩,⟨(R u121 Z3046 121),Z6745,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4140 u20 20) u84 84)⟩,⟨⟨Z1123,(R (R Z5176 u20 20) u84 84),Z1123,Z1123⟩,⟨Z2258,(R Z5992 u28 28),Z2258,Z2258⟩,⟨Z3326,Z7114,Z3326,Z3326⟩,(R Z4391 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4539,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5227 u109 109),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6052,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3413,Z7227,Z3413,Z3413⟩⟩,⟨⟨Z270,(R (R (R Z4789 u76 76) u90 90) u106 106),Z270,Z270⟩,⟨Z1554,(R Z5407 u90 90),Z1554,Z1554⟩,⟨Z2632,Z6358,Z2632,Z2632⟩,⟨Z3649,(R (R Z7690 u28 28) u99 99),Z3649,Z3649⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4950 u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1788,(R Z5631 u109 109),Z1788,Z1788⟩,⟨(R (R Z2874 u87 87) u120 120),(R Z6554 u28 28),(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩,(R Z3990 u76 76)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5119 u20 20) u84 84) u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z2061 104),(R (R Z5795 u107 107) u109 109),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6846 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R (R Z4184 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4607 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5275 u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2423,Z6120,Z2423,Z2423⟩,⟨Z3500,(R Z7276 u99 99),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z315 7),(R Z4831 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1603 u79 79) u87 87),(R (R Z5465 u106 106) u109 109),(R (R Z1603 u79 79) u87 87),(R (R Z1603 u79 79) u87 87)⟩,⟨(R u56 Z2671 56),Z6406,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3756,(R Z7740 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z5060 u20 20) u84 84),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u104 Z1857 104),(R Z5679 u107 107),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2950 121),Z6618,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4050 u20 20) u84 84)⟩,⟨⟨Z1032,(R (R Z5141 u20 20) u84 84),Z1032,Z1032⟩,⟨(R u46 Z2143 46),(R Z5828 u109 109),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6961 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4240⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4671,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1389,(R (R Z5319 u90 90) u109 109),Z1389,Z1389⟩,⟨Z2507,Z6168,Z2507,Z2507⟩,⟨Z3550,Z7510,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4864 u76 76) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u80 Z1652 80),Z5493,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2735,Z6448,Z2735,Z2735⟩,⟨Z3827,(R Z7780 u99 99),Z3827,Z3827⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1903,(R Z5725 u109 109),Z1903,Z1903⟩,⟨Z3018,Z6698,Z3018,Z3018⟩,(R (R Z4122 u20 20) u84 84)⟩,⟨⟨Z1088,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1088,Z1088⟩,⟨Z2245,Z5958,Z2245,Z2245⟩,⟨(R u126 Z3302 126),(R Z7020 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4322⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R (R Z4754 u20 20) u76 76) u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5374 u90 90) u106 106) u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6232,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3610,(R Z7594 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z462,(R (R (R Z4905 u20 20) u84 84) u90 90),Z462,Z462⟩,⟨Z1726,Z5577,Z1726,Z1726⟩,⟨(R u126 Z2818 126),Z6502,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3866⟩,⟨⟨(R u65 Z849 65),(R (R Z5096 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1975 u110 110),(R (R Z5767 u106 106) u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z3059 121),Z6760,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R (R Z4150 u20 20) u84 84) u106 106)⟩,⟨⟨Z1127,(R (R Z5181 u20 20) u84 84),Z1127,Z1127⟩,⟨Z2264,Z6000,Z2264,Z2264⟩,⟨Z3341,Z7126,Z3341,Z3341⟩,Z4427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4474 u106 106),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u7 Z1139 7),(R (R Z5188 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6014,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3359,(R Z7154 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1496,(R (R Z5380 u90 90) u106 106),Z1496,Z1496⟩,⟨Z2598,(R Z6256 u28 28),Z2598,Z2598⟩,⟨Z3616,(R Z7614 u99 99),Z3616,Z3616⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z4912 u20 20) u84 84) u107 107),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1744,(R (R Z5608 u106 106) u107 107),Z1744,Z1744⟩,⟨(R u56 Z2828 56),Z6518,(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z3883⟩,⟨⟨Z864,(R (R Z5104 u20 20) u84 84),Z864,Z864⟩,⟨(R u7 Z1995 7),(R Z5777 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6818,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R (R (R Z4160 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4560 u106 106) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1242 57),(R Z5248 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6068,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3427,(R Z7248 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z293,(R (R Z4803 u76 76) u106 106),Z293,Z293⟩,⟨Z1574,(R Z5423 u109 109),Z1574,Z1574⟩,⟨Z2652,Z6368,Z2652,Z2652⟩,⟨Z3666,Z7702,Z3666,Z3666⟩⟩,⟨⟨Z561,(R Z4983 u109 109),Z561,Z561⟩,⟨Z1820,Z5656,Z1820,Z1820⟩,⟨(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),(R Z6568 u28 28),(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64)⟩,(R Z4006 u76 76)⟩,⟨⟨(R Z940 u20 20),(R (R Z5125 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R Z5805 u107 107),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u126 Z3199 126),(R Z6867 u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4199⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4622 u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1364 u28 28),(R Z5285 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u109 109),(R Z6132 u28 28),(R (R (R Z2450 u79 79) u107 107) u109 109),(R (R (R Z2450 u79 79) u107 107) u109 109)⟩,⟨Z3519,(R Z7313 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R (R (R (R u71 Z333 71) u72 72) u79 79) u87 87),(R Z4845 u76 76),(R (R (R (R u71 Z333 71) u72 72) u79 79) u87 87),(R (R (R (R u71 Z333 71) u72 72) u79 79) u87 87)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5472 u106 106),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2683 56),Z6418,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3778,(R (R Z7752 u28 28) u99 99),Z3778,Z3778⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z5066 u20 20) u84 84),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u104 Z1863 104),Z5693,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u121 Z2956 121),(R Z6638 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4067⟩,⟨⟨Z1058,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1058,Z1058⟩,⟨(R Z2160 u58 58),Z5841,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3255,Z6978,Z3255,Z3255⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4719,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1427,(R (R Z5344 u90 90) u109 109),Z1427,Z1427⟩,⟨(R u121 Z2535 121),Z6188,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3570,(R Z7529 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4870 u76 76) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1668 1),(R Z5511 u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2749,Z6464,Z2749,Z2749⟩,⟨Z3833,(R Z7801 u99 99),Z3833,Z3833⟩⟩,⟨⟨(R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80)⟩,⟨(R Z1923 u109 109),(R (R (R Z5753 u106 106) u107 107) u109 109),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u57 Z3029 57),Z6719,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4131 u20 20) u84 84)⟩,⟨⟨Z1103,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1103,Z1103⟩,⟨Z2251,Z5974,Z2251,Z2251⟩,⟨Z3319,Z7041,Z3319,Z3319⟩,(R Z4339 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4490,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1146 7),(R (R Z5200 u90 90) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u46 Z2299 46),Z6022,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3382,Z7203,Z3382,Z3382⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4764 u20 20) u76 76) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u126 Z1530 126),(R (R Z5390 u90 90) u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2610,Z6272,Z2610,Z2610⟩,⟨Z3632,(R Z7636 u99 99),Z3632,Z3632⟩⟩,⟨⟨Z514,(R (R Z4917 u20 20) u84 84),Z514,Z514⟩,⟨(R Z1759 u106 106),(R Z5616 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2838,Z6530,Z2838,Z2838⟩,(R Z3975 u76 76)⟩,⟨⟨Z884,(R (R Z5110 u20 20) u84 84),Z884,Z884⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5784 u106 106),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3115,(R Z6832 u99 99),Z3115,Z3115⟩,(R (R Z4170 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4583 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1274 121),(R Z5260 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2401,Z6092,Z2401,Z2401⟩,⟨Z3443,(R Z7256 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z298,(R Z4807 u76 76),Z298,Z298⟩,⟨Z1579,Z5436,Z1579,Z1579⟩,⟨(R Z2662 u99 99),Z6380,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3715,(R Z7715 u99 99),Z3715,Z3715⟩⟩,⟨⟨Z621,(R Z5017 u106 106),Z621,Z621⟩,⟨Z1827,(R Z5667 u106 106),Z1827,Z1827⟩,⟨(R u57 Z2939 57),(R Z6576 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4012 u76 76) u106 106)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R (R Z5130 u20 20) u84 84) u109 109),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u57 Z2095 57),(R Z5817 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3204 126),Z6905,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4214 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4636 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1372,(R Z5290 u109 109),Z1372,Z1372⟩,⟨Z2454,(R Z6144 u99 99),Z2454,Z2454⟩,⟨Z3527,(R Z7360 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z387,(R Z4852 u76 76),Z387,Z387⟩,⟨(R u80 Z1638 80),(R Z5480 u107 107),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2706,Z6434,Z2706,Z2706⟩,⟨Z3789,(R Z7764 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z5071 u20 20) u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1879,(R Z5710 u106 106),Z1879,Z1879⟩,⟨(R u121 Z2960 121),(R Z6650 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4084 u106 106)⟩,⟨⟨(R Z1073 u87 87),(R (R (R Z5152 u20 20) u84 84) u106 106),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z2198,Z5855,Z2198,Z2198⟩,⟨Z3259,Z6990,Z3259,Z3259⟩,(R (R Z4276 u90 90) u106 106)⟩⟩,⟨⟨⟨Z141,(R (R Z4741 u76 76) u106 106),Z141,Z141⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5354 u90 90) u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2544 121),Z6202,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3589,(R Z7578 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z446,(R (R Z4876 u76 76) u109 109),Z446,Z446⟩,⟨(R u65 Z1695 65),(R (R Z5543 u106 106) u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2769,Z6480,Z2769,Z2769⟩,⟨Z3854,(R Z7819 u99 99),Z3854,Z3854⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5088 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1951 104),(R (R Z5759 u106 106) u107 107),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z3033 57),Z6740,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4136 u20 20) u84 84)⟩,⟨⟨Z1112,(R (R Z5172 u20 20) u84 84),Z1112,Z1112⟩,⟨Z2255,Z5986,Z2255,Z2255⟩,⟨Z3323,Z7049,Z3323,Z3323⟩,(R Z4383 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4523 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u56 Z1197 56),(R Z5214 u109 109),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2310,Z6036,Z2310,Z2310⟩,⟨Z3388,(R Z7217 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z267,(R (R Z4775 u76 76) u107 107),Z267,Z267⟩,⟨(R u126 Z1542 126),(R (R Z5395 u90 90) u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2619,Z6352,Z2619,Z2619⟩,⟨Z3644,Z7659,Z3644,Z3644⟩⟩,⟨⟨Z519,Z4926,Z519,Z519⟩,⟨(R Z1764 u106 106),(R Z5626 u109 109),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2868,(R (R Z6544 u28 28) u99 99),Z2868,Z2868⟩,(R Z3983 u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5116 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),(R (R Z5790 u107 107) u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3120,(R Z6840 u28 28),Z3120,Z3120⟩,(R (R Z4176 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4598 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1280 121),(R Z5271 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2412,Z6104,Z2412,Z2412⟩,⟨Z3449,(R Z7265 u99 99),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4818 u76 76) u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1592,(R Z5456 u109 109),Z1592,Z1592⟩,⟨Z2666,Z6398,Z2666,Z2666⟩,⟨Z3732,(R (R Z7734 u28 28) u99 99),Z3732,Z3732⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R (R (R Z5057 u20 20) u84 84) u90 90),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1838,(R Z5673 u107 107),Z1838,Z1838⟩,⟨(R u57 Z2947 57),Z6600,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4034 u76 76)⟩,⟨⟨(R Z969 u87 87),(R (R (R Z5138 u20 20) u84 84) u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),(R Z5822 u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,⟨Z3211,Z6926,Z3211,Z3211⟩,Z4230⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4648 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1377,Z5308,Z1377,Z1377⟩,⟨(R u104 (R u80 Z2498 80) 104),Z6160,(R u104 (R u80 Z2498 80) 104),(R u104 (R u80 Z2498 80) 104)⟩,⟨Z3534,(R Z7494 u99 99),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4860 u76 76) u106 106) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u80 Z1646 80),(R Z5484 u109 109),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6442,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3809,Z7772,Z3809,Z3809⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1894,(R Z5715 u106 106),Z1894,Z1894⟩,⟨(R u121 Z2964 121),Z6672,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4107⟩,⟨⟨Z1077,(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),Z1077,Z1077⟩,⟨Z2242,Z5871,Z2242,Z2242⟩,⟨(R u126 Z3291 126),(R Z7016 u99 99),(R u126 Z3291 126),(R u126 Z3291 126)⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4749 u76 76),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1461,(R Z5371 u90 90),Z1461,Z1461⟩,⟨Z2560,Z6218,Z2560,Z2560⟩,⟨Z3596,(R (R Z7590 u28 28) u99 99),Z3596,Z3596⟩⟩,⟨⟨Z459,(R Z4888 u76 76),Z459,Z459⟩,⟨Z1712,(R Z5561 u109 109),Z1712,Z1712⟩,⟨(R u126 Z2807 126),(R Z6494 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3861,(R Z7830 u99 99),Z3861,Z3861⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1962 104),(R (R Z5763 u106 106) u109 109),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z3048 121),(R Z6754 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4142 u20 20) u84 84)⟩,⟨⟨Z1124,(R (R Z5177 u20 20) u84 84),Z1124,Z1124⟩,⟨Z2259,Z5994,Z2259,Z2259⟩,⟨Z3327,(R Z7118 u28 28),Z3327,Z3327⟩,(R Z4392 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4551,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),Z5231,(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6056,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3417,Z7234,Z3417,Z3417⟩⟩,⟨⟨Z272,(R (R (R Z4790 u76 76) u90 90) u107 107),Z272,Z272⟩,⟨Z1556,(R Z5410 u90 90),Z1556,Z1556⟩,⟨Z2634,Z6360,Z2634,Z2634⟩,⟨Z3651,(R Z7693 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R Z4951 u90 90),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1789,Z5637,Z1789,Z1789⟩,⟨(R (R Z2875 u87 87) u120 120),(R Z6560 u28 28),(R (R Z2875 u87 87) u120 120),(R (R Z2875 u87 87) u120 120)⟩,(R Z3995 u76 76)⟩,⟨⟨(R Z915 u90 90),(R (R Z5120 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 Z2067 104),(R Z5796 u107 107),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6852,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R (R Z4186 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4614 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5276 u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2425,Z6124,Z2425,Z2425⟩,⟨Z3501,(R Z7277 u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z316 7),(R Z4832 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1604 u79 79) u87 87),(R Z5466 u106 106),(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,⟨(R u56 Z2672 56),Z6408,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3757,(R (R Z7741 u28 28) u99 99),Z3757,Z3757⟩⟩,⟨⟨Z652,(R (R Z5062 u20 20) u84 84),Z652,Z652⟩,⟨Z1859,(R Z5680 u109 109),Z1859,Z1859⟩,⟨(R u121 Z2951 121),Z6622,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4055⟩,⟨⟨Z1044,(R (R Z5142 u20 20) u84 84),Z1044,Z1044⟩,⟨(R u46 Z2147 46),(R Z5831 u109 109),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6964 u99 99),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4248⟩⟩,⟨⟨⟨Z88,Z4679,Z88,Z88⟩,⟨Z1390,(R Z5321 u90 90),Z1390,Z1390⟩,⟨(R u57 Z2509 57),Z6172,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,(R Z7512 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4866 u76 76) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1654,Z5498,Z1654,Z1654⟩,⟨(R (R Z2740 u54 54) u61 61),Z6452,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3828,Z7791,Z3828,Z3828⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1919 u109 109),(R Z5726 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z3019 57),Z6702,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5163 u20 20) u84 84) u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2246,Z5960,Z2246,Z2246⟩,⟨(R u126 Z3303 126),Z7023,(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R Z4331 u106 106)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z4755 u20 20) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R Z1473 u61 61),(R (R Z5375 u90 90) u106 106),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2584 u58 58),Z6240,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3611,(R Z7595 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z464,(R (R Z4906 u20 20) u84 84),Z464,Z464⟩,⟨Z1729,Z5580,Z1729,Z1729⟩,⟨(R Z2821 u120 120),Z6504,(R Z2821 u120 120),(R Z2821 u120 120)⟩,Z3868⟩,⟨⟨(R u65 Z851 65),(R (R Z5097 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1977,(R Z5768 u106 106),Z1977,Z1977⟩,⟨(R Z3069 u107 107),Z6761,(R Z3069 u107 107),(R Z3069 u107 107)⟩,(R (R (R Z4151 u20 20) u84 84) u106 106)⟩,⟨⟨Z1128,(R (R Z5182 u20 20) u84 84),Z1128,Z1128⟩,⟨Z2266,(R Z6002 u99 99),Z2266,Z2266⟩,⟨Z3351,(R Z7133 u28 28),Z3351,Z3351⟩,(R Z4430 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24118 ok24118)
