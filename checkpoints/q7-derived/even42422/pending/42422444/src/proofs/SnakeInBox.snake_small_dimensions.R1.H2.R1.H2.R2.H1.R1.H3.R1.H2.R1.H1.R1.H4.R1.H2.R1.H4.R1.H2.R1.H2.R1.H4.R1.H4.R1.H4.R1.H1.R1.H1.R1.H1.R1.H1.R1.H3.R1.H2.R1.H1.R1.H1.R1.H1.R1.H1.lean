import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s36460 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8265042150715703230492) (lf 155653) (lf 155653)) (node (lf 97318390292645) (lf 134699302060040) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 738665108095631368) (lf 14295916691) (lf 14295916691)) (lf 991351)) (node (node (lf 647215) (lf 2080894) (lf 647215) (lf 647215)) (node (lf 101717107957927) (lf 1103475377260806166) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 738667311682322444) (lf 1794139) (lf 1794139)) (lf 3350935)) (node (node (lf 10134659209) (lf 9371927874227233570870) (lf 10134659209) (lf 10134659209)) (node (lf 106115557171377) (lf 16442523680) (lf 106115557171377) (lf 106115557171377)) (node (lf 12986944728738600517664) (lf 882790193923620890) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3424565)) (node (node (lf 53330676293663) (lf 139652607492186) (lf 53330676293663) (lf 53330676293663)) (node (lf 57729259986953) (lf 1130525564072607792) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621353597059760200) (lf 999900283755282474) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3309929))) (node (node (node (lf 1409359877) (lf 8412724189696705167388) (lf 1409359877) (lf 1409359877)) (node (lf 8707709974640019669132) (lf 1130496974353940492) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311307530437) (lf 882780299124572168) (lf 119311307530437) (lf 119311307530437)) (lf 66528440295513)) (node (node (lf 5435957257) (lf 139653278580836) (lf 5435957257) (lf 5435957257)) (node (lf 9076626847213796245654) (lf 1103503964563554326) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956933029609626) (lf 6051225691885624573972) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326221)) (node (node (lf 1269787) (lf 9371846814931498893376) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 1130514568150859812) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 891797393983979546) (lf 15369789603) (lf 15369789603)) (lf 3440961)) (node (node (lf 12013854883) (lf 9371954912317672259668) (lf 12013854883) (lf 12013854883)) (node (lf 119310502109321) (lf 1130512370872401982) (lf 119310502109321) (lf 119310502109321)) (node (lf 1941733) (lf 104465953521726) (lf 1941733) (lf 1941733)) (lf 3375481))) (node (node (node (lf 11074183301) (lf 136350985551916) (lf 11074183301) (lf 11074183301)) (node (lf 16040468655) (lf 1103464382010146836) (lf 16040468655) (lf 16040468655)) (node (lf 6376022039) (lf 6051198665889813790732) (lf 6376022039) (lf 6376022039)) (lf 2007277)) (node (node (lf 12013707411) (lf 125355869110316) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 1103486372645683226) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 828753600833699860) (lf 14832803997) (lf 14832803997)) (lf 3162395)) (node (node (lf 18143888236557) (lf 8412724209487914467392) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111478853765) (lf 1130512369261789222) (lf 117111478853765) (lf 117111478853765)) (node (lf 1099008066820260036) (lf 6979977248) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3195211)) (node (node (lf 125355869642884) (lf 1103458883646619656) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436465223) (lf 1103500669249847366) (lf 5436465223) (lf 5436465223)) (node (lf 1144045712428351662) (lf 1071978769453793374) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3359103))) (node (node (node (lf 1206980094371930116) (lf 136352327729216) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 12953460909) (lf 1103489670777962516) (lf 12953460909) (lf 12953460909)) (node (lf 8120901705) (lf 6051225687487578062860) (lf 8120901705) (lf 8120901705)) (lf 1148555360443678942)) (node (node (lf 117108525670547) (lf 8412580088802280210486) (lf 117108525670547) (lf 117108525670547)) (node (lf 140200551833775) (lf 134701583253536) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202699612319) (lf 765694405394120726) (lf 140202699612319) (lf 140202699612319)) (lf 3211559)) (node (node (lf 2214846487) (lf 9150566955237920948296) (lf 2214846487) (lf 2214846487)) (node (lf 127007486173379) (lf 1103490771766001706) (lf 127007486173379) (lf 127007486173379)) (node (lf 127008828350631) (lf 972867686445547556) (lf 127008828350631) (lf 127008828350631)) (lf 3490135)) (node (node (lf 368683) (lf 1130500272620437512) (lf 368683) (lf 368683)) (node (lf 53331750412361) (lf 16442523728) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023651) (lf 999906875724660804) (lf 2023651) (lf 2023651)) (lf 139648446742556)))) (node (node (node (node (lf 548883) (lf 123155772080156) (lf 548883) (lf 548883)) (node (lf 95119232770189) (lf 1103463281961631756) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 828753600028393480) (lf 1744981) (lf 1744981)) (lf 8523800631)) (node (node (lf 1695889) (lf 126458065109076) (lf 1695889) (lf 1695889)) (node (lf 101717107859607) (lf 138001058545686) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 792710507210866700) (lf 52232909840411) (lf 52232909840411)) (lf 3383707)) (node (node (lf 14563860617) (lf 8486529194683838267446) (lf 14563860617) (lf 14563860617)) (node (lf 106115624272048) (lf 1130494776941264932) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101313244) (lf 828752501724708890) (lf 15101313244) (lf 15101313244)) (lf 3408183)) (node (node (lf 87046201075363972919820304) (lf 139653010145376) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57730333745221) (lf 134703329247300) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315480619) (lf 972870983906623530) (lf 7315480619) (lf 7315480619)) (lf 3162479))) (node (node (node (lf 2483134469) (lf 9371972895929856196636) (lf 2483134469) (lf 2483134469)) (node (lf 3288719399) (lf 1130507969470382092) (lf 3288719399) (lf 3288719399)) (node (lf 121510599237781) (lf 891787498379329544) (lf 121510599237781) (lf 121510599237781)) (lf 206716307046488)) (node (node (lf 9731940489) (lf 100067101294636) (lf 9731940489) (lf 9731940489)) (node (lf 136902151184567) (lf 1130534358420930582) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321755) (lf 7231817312605183361044) (lf 6510321755) (lf 6510321755)) (lf 3260687)) (node (node (lf 10404368998033204142098) (lf 125357211287616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 15235342531) (lf 1103503965503078436) (lf 15235342531) (lf 15235342531)) (node (lf 59930430972003) (lf 882795691481792544) (lf 59930430972003) (lf 59930430972003)) (lf 3195205)) (node (node (lf 8338730055520019054755) (lf 9372062998708729348180) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118760746303624) (lf 1130522266477199422) (lf 118760746303624) (lf 118760746303624)) (node (lf 8523735143) (lf 972885284000301124) (lf 8523735143) (lf 8523735143)) (lf 3473785))) (node (node (node (lf 1122313) (lf 116560447045686) (lf 1122313) (lf 1122313)) (node (lf 12819226791) (lf 134700106776596) (lf 12819226791) (lf 12819226791)) (node (lf 7986536471) (lf 828743704692031500) (lf 7986536471) (lf 7986536471)) (lf 1941693)) (node (node (lf 14161207443) (lf 8265096202707324796972) (lf 14161207443) (lf 14161207443)) (node (lf 35738356211759) (lf 1130514567479771162) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825498701915) (lf 8191237155624174780436) (lf 69825498701915) (lf 69825498701915)) (lf 3326235)) (node (node (lf 10478164982626875768844) (lf 9371981922920320254016) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 954873085387358340) (lf 1130522264866586662) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1099008066820014244) (lf 828755800930730020) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3244369)) (node (node (lf 1324114368627269666) (lf 1103464381204840456) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 6375989323) (lf 138001997692998) (lf 6375989323) (lf 6375989323)) (node (lf 15973843120) (lf 7969885257028256448574) (lf 15973843120) (lf 15973843120)) (lf 3506559))) (node (node (node (lf 95118293082253) (lf 119860189937736) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282388643) (lf 1103500665894404116) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769417) (lf 7231817308207136849932) (lf 66526963769417) (lf 66526963769417)) (lf 9408965512754617893054)) (node (node (lf 117108525670533) (lf 9371846809433940754486) (lf 117108525670533) (lf 117108525670533)) (node (lf 1144019871287656606) (lf 16845832224) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 9371954918371161129118) (lf 7305766419586253045782) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3326247)) (node (node (lf 4228112411) (lf 9371972920119112007752) (lf 4228112411) (lf 4228112411)) (node (lf 126457663258823) (lf 1103500667370799146) (lf 126457663258823) (lf 126457663258823)) (node (lf 135805189808295) (lf 882806693175001126) (lf 135805189808295) (lf 135805189808295)) (lf 3178845)) (node (node (lf 11678351531) (lf 1130507969201946632) (lf 11678351531) (lf 11678351531)) (node (lf 1513254010252492816) (lf 1130525566756962392) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2056403) (lf 8781623064364780814404) (lf 2056403) (lf 2056403)) (lf 100066027552796)))) (node (node (node (node (lf 1335429) (lf 139648446742556) (lf 1335429) (lf 1335429)) (node (lf 130304007577765) (lf 1103466580496564236) (lf 130304007577765) (lf 130304007577765)) (node (lf 51133264076869) (lf 101164197216264) (lf 51133264076869) (lf 51133264076869)) (lf 17114800375)) (node (node (lf 113261375897744) (lf 136354072559706) (lf 113261375897744) (lf 113261375897744)) (node (lf 105015642841239) (lf 1103490770423824406) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610379350227) (lf 882782499758440460) (lf 122610379350227) (lf 122610379350227)) (lf 3260681)) (node (node (lf 14564139157) (lf 9372062982216054931510) (lf 14564139157) (lf 14564139157)) (node (lf 5033730115) (lf 134702523777060) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 855785094605422618) (lf 6913040483) (lf 6913040483)) (lf 3391803)) (node (node (lf 2617548835) (lf 136354877866086) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852041) (lf 138002266783818) (lf 48933703852041) (lf 48933703852041)) (node (lf 6644391979) (lf 891809488611885104) (lf 6644391979) (lf 6644391979)) (lf 3342703))) (node (node (node (lf 4630814725) (lf 105564659515436) (lf 4630814725) (lf 4630814725)) (node (lf 4228243499) (lf 1130514566540247052) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406036) (lf 999873890375827464) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 136905573990584)) (node (node (lf 1204243) (lf 8043645201829859950636) (lf 1204243) (lf 1204243)) (node (lf 4228210715) (lf 1130493676758532122) (lf 4228210715) (lf 4228210715)) (node (lf 6510321693) (lf 738671705165398036) (lf 6510321693) (lf 6510321693)) (lf 3227925)) (node (node (lf 120407194820755) (lf 8265096213702441074752) (lf 120407194820755) (lf 120407194820755)) (node (lf 55531042054213) (lf 1130534359360454692) (lf 55531042054213) (lf 55531042054213)) (node (lf 55531981545509) (lf 12348882976) (lf 55531981545509) (lf 55531981545509)) (lf 3211591)) (node (node (lf 6778363941) (lf 9371954915616207143002) (lf 6778363941) (lf 6778363941)) (node (lf 6107521091) (lf 1130514570298343492) (lf 6107521091) (lf 6107521091)) (node (lf 8523735087) (lf 1071965575314260038) (lf 8523735087) (lf 8523735087)) (lf 3219847))) (node (node (node (lf 145140366778372) (lf 126456051843126) (lf 145140366778372) (lf 145140366778372)) (node (lf 35737416605713) (lf 1103473178103300116) (lf 35737416605713) (lf 35737416605713)) (node (lf 12618104422856315682838) (lf 7453151215494289850380) (lf 12618104422856315682838) (lf 12618104422856315682838)) (lf 69826975096895)) (node (node (lf 1220629) (lf 9371927868729675431980) (lf 1220629) (lf 1220629)) (node (lf 8523341879) (lf 1130525562596212762) (lf 8523341879) (lf 8523341879)) (node (lf 8523604047) (lf 972858890352525332) (lf 8523604047) (lf 8523604047)) (lf 3244321)) (node (node (lf 121506572181645) (lf 123158724870216) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026937276696404100) (lf 1103512761730449446) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 61029942616103) (lf 855785095276511268) (lf 61029942616103) (lf 61029942616103)) (lf 3375445)) (node (node (lf 127005875298467) (lf 134699301470216) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449862223) (lf 1130522267282505802) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 999903577189777470) (lf 974931) (lf 974931)) (lf 105563585773596))) (node (node (node (lf 94567664820356) (lf 136352864600136) (lf 94567664820356) (lf 94567664820356)) (node (lf 2523156) (lf 137998642249748) (lf 2523156) (lf 2523156)) (node (lf 136903762026697) (lf 738667307118886924) (lf 136903762026697) (lf 136903762026697)) (lf 3219847)) (node (node (lf 3691175955) (lf 125356540198966) (lf 3691175955) (lf 3691175955)) (node (lf 1581121) (lf 138001997414432) (lf 1581121) (lf 1581121)) (node (lf 53332690051105) (lf 891795194960723990) (lf 53332690051105) (lf 53332690051105)) (lf 3178801)) (node (node (lf 6375858207) (lf 125358553464916) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964805) (lf 138000118644778) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108012517094375590) (lf 972878685722574886) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3490145)) (node (node (lf 26941055131685) (lf 1130512367248523272) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 1130534363252768862) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 108858631127110) (lf 1728691) (lf 1728691)) (lf 7379562406379015110684)))) (node (node (node (node (lf 1597603) (lf 9371900838335818137628) (lf 1597603) (lf 1597603)) (node (lf 6936768500368374268044) (lf 1103472078054785036) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12544200349672429731908) (lf 7305766411889671651336) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 17114783927)) (node (node (lf 3288473613) (lf 136354475212896) (lf 3288473613) (lf 3288473613)) (node (lf 135801968320663) (lf 134700241387542) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245066907) (lf 972854492306014220) (lf 122610245066907) (lf 122610245066907)) (lf 3195149)) (node (node (lf 118759605059732) (lf 8265042170506912530496) (lf 118759605059732) (lf 118759605059732)) (node (lf 5570617411) (lf 1103489671851704356) (lf 5570617411) (lf 5570617411)) (node (lf 843875) (lf 101165405372442) (lf 843875) (lf 843875)) (lf 3309887)) (node (node (lf 11476967587) (lf 9150566961834990714964) (lf 11476967587) (lf 11476967587)) (node (lf 99135754527523827993837576) (lf 134705074077790) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1941613) (lf 909831590682116158) (lf 1941613) (lf 1941613)) (lf 3424627))) (node (node (node (lf 13221568645) (lf 119858310889516) (lf 13221568645) (lf 13221568645)) (node (lf 7449600047) (lf 1103503963892465676) (lf 7449600047) (lf 7449600047)) (node (lf 6376071239) (lf 8781650052977196253192) (lf 6376071239) (lf 6376071239)) (lf 25502253148)) (node (node (lf 1812127763) (lf 8486403088396713525292) (lf 1812127763) (lf 1812127763)) (node (lf 12953559213) (lf 1130496975293464602) (lf 12953559213) (lf 12953559213)) (node (lf 14832853205) (lf 882786895388737556) (lf 14832853205) (lf 14832853205)) (lf 3227927)) (node (node (lf 119857237680274) (lf 9371900858127027437632) (lf 119857237680274) (lf 119857237680274)) (node (lf 117111478853827) (lf 138001058676774) (lf 117111478853827) (lf 117111478853827)) (node (lf 13134568226422340206628) (lf 107759119400992) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3342663)) (node (node (lf 94569074278532) (lf 9372063002007264231514) (lf 94569074278532) (lf 94569074278532)) (node (lf 14631395522) (lf 134703328591940) (lf 14631395522) (lf 14631395522)) (node (lf 16040911023) (lf 118759604551760) (lf 16040911023) (lf 16040911023)) (lf 3441021))) (node (node (node (lf 13490069641) (lf 1572928) (lf 13490069641) (lf 13490069641)) (node (lf 1369129474381430800) (lf 1130500273425743892) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 5973385289) (lf 666609717644263436) (lf 5973385289) (lf 5973385289)) (lf 1720444884563509310)) (node (node (lf 5704425477) (lf 7379562420672666271798) (lf 5704425477) (lf 5704425477)) (node (lf 106115691372703) (lf 134701180551200) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025195679) (lf 855766396733489174) (lf 123710025195679) (lf 123710025195679)) (lf 3195173)) (node (node (lf 990895282651873420) (lf 8265096218100487585864) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 6912860231) (lf 138001058709546) (lf 6912860231) (lf 6912860231)) (node (lf 108203214782563847118798886) (lf 101166076461092) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539285)) (node (node (lf 126456052375714) (lf 1103473177297993736) (lf 126456052375714) (lf 126456052375714)) (node (lf 14966972615) (lf 1130534361910591562) (lf 14966972615) (lf 14966972615)) (node (lf 2007267) (lf 891820483728162884) (lf 2007267) (lf 2007267)) (lf 123155772080156))) (node (node (node (lf 385041) (lf 1835104) (lf 385041) (lf 385041)) (node (lf 1396180759832092710) (lf 137998775877654) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 15101272265) (lf 882782497342226444) (lf 15101272265) (lf 15101272265)) (lf 3285391)) (node (node (lf 12282159251) (lf 8412670160794827784246) (lf 12282159251) (lf 12282159251)) (node (lf 175926222913568) (lf 134704670638112) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332555800609) (lf 738675003700281370) (lf 53332555800609) (lf 53332555800609)) (lf 3309873)) (node (node (lf 12819095703) (lf 123159932829786) (lf 12819095703) (lf 12819095703)) (node (lf 57729796874311) (lf 1130512369932877872) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273498697) (lf 972868785957175334) (lf 57731273498697) (lf 57731273498697)) (lf 3424613)) (node (node (lf 59926403915789) (lf 1103500665089097736) (lf 59926403915789) (lf 59926403915789)) (node (lf 680003) (lf 5682263782215928414216) (lf 680003) (lf 680003)) (node (lf 2007253) (lf 118754235842640) (lf 2007253) (lf 2007253)) (lf 8412580074508629049372))))) (node (node (node (node (node (lf 286725) (lf 9150485866255372320796) (lf 286725) (lf 286725)) (node (lf 103915728511147) (lf 137997836943368) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698569923) (lf 891787497707929608) (lf 14698569923) (lf 14698569923)) (lf 8121147447)) (node (node (lf 1216014783430770704) (lf 119860995244116) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 101717107957911) (lf 1130496975025029142) (lf 101717107957911) (lf 101717107957911)) (node (lf 52233044189259) (lf 828753600296828940) (lf 52233044189259) (lf 52233044189259)) (lf 3449251)) (node (node (lf 12416376981) (lf 8412724203990356328502) (lf 12416376981) (lf 12416376981)) (node (lf 869299194305118384) (lf 16845176864) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 12986944727638820388896) (lf 891797393312579610) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3473717)) (node (node (lf 53330676293661) (lf 125359358771296) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852101) (lf 1130534360165761072) (lf 48933703852101) (lf 48933703852101)) (node (lf 1621361843598311496) (lf 101166479114282) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3359083))) (node (node (node (lf 2483101701) (lf 9150593952646429409308) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488437388) (lf 1130500272888872972) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510330785989) (lf 7969876220142187741192) (lf 121510330785989) (lf 121510330785989)) (lf 1693419988264484952)) (node (node (lf 3288604689) (lf 136354877866086) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651826838) (lf 1130525562327777302) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224362949183415074970) (lf 6125012668180596998164) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162383)) (node (node (lf 6107144219) (lf 116561118134336) (lf 6107144219) (lf 6107144219)) (node (lf 15235326147) (lf 134701180911652) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 8191264180520473935898) (lf 15504007363) (lf 15504007363)) (lf 3506497)) (node (node (lf 15235080355) (lf 8486529211176512684116) (lf 15235080355) (lf 15235080355)) (node (lf 118760746303684) (lf 1130514569895690302) (lf 118760746303684) (lf 118760746303684)) (node (lf 1941677) (lf 1071961177267748926) (lf 1941677) (lf 1941677)) (lf 3408249))) (node (node (node (lf 13221666949) (lf 139649520484396) (lf 13221666949) (lf 13221666949)) (node (lf 11745452199) (lf 1130485979774369812) (lf 11745452199) (lf 11745452199)) (node (lf 5570617367) (lf 6124985642184786214924) (lf 5570617367) (lf 5570617367)) (lf 2007261)) (node (node (lf 14161191059) (lf 126455380754476) (lf 14161191059) (lf 14161191059)) (node (lf 4362592311) (lf 1130507970409906202) (lf 4362592311) (lf 4362592311)) (node (lf 1008927827197329564) (lf 8191120062033862934548) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3195163)) (node (node (lf 51129505521691) (lf 9150593972437638709312) (lf 51129505521691) (lf 51129505521691)) (node (lf 125907571875973) (lf 1130514568285077542) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099008066820260004) (lf 118754235842592) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3244363)) (node (node (lf 1368103) (lf 1130480481410842632) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 1103503967784779846) (lf 6376005711) (lf 6376005711)) (node (lf 16040960177) (lf 130854232637544) (lf 16040960177) (lf 16040960177)) (lf 3383707))) (node (node (node (lf 1206988890464952324) (lf 139650862661696) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 11879686289) (lf 1130512368053829652) (lf 11879686289) (lf 11879686289)) (node (lf 53332287332425) (lf 6125012663782550487052) (lf 53332287332425) (lf 53332287332425)) (lf 1148555360443678910)) (node (node (lf 10537312389) (lf 8486367065097252634678) (lf 10537312389) (lf 10537312389)) (node (lf 140200551833759) (lf 138000118136864) (lf 140200551833759) (lf 140200551833759)) (node (lf 1144037465621479630) (lf 792716003158392854) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3227943)) (node (node (lf 4228128799) (lf 9371927884122838220872) (lf 4228128799) (lf 4228128799)) (node (lf 113263121064130) (lf 1130512369530224682) (lf 113263121064130) (lf 113263121064130)) (node (lf 135805726941383) (lf 828755801064947750) (lf 135805726941383) (lf 135805726941383)) (lf 3359067)) (node (node (lf 385067) (lf 134702523547656) (lf 385067) (lf 385067)) (node (lf 53331750363153) (lf 16845176912) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023635) (lf 107759119499332) (lf 2023635) (lf 2023635)) (lf 94568469331996)))) (node (node (node (node (lf 548899) (lf 125354795368476) (lf 548899) (lf 548899)) (node (lf 103915460059277) (lf 1130484879725854732) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132995625029) (lf 6494019600652427411464) (lf 51132995625029) (lf 51132995625029)) (lf 974951)) (node (node (lf 1433759) (lf 136353669906516) (lf 1433759) (lf 1433759)) (node (lf 135802102669479) (lf 1103486372377247766) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765570287955625001034) (lf 855785093665898508) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3178761)) (node (node (lf 14564139159) (lf 9371972910223507357750) (lf 14564139159) (lf 14564139159)) (node (lf 106115490054320) (lf 1103475378200330276) (lf 106115490054320) (lf 106115490054320)) (node (lf 15101313240) (lf 7969732114849716273178) (lf 15101313240) (lf 15101313240)) (lf 3424567)) (node (node (lf 10625756967207516225552) (lf 126459138850916) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933166948361) (lf 134703463465030) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449894987) (lf 972870984980430890) (lf 7449894987) (lf 7449894987)) (lf 3244399))) (node (node (node (lf 4630618117) (lf 9371981903129110954012) (lf 4630618117) (lf 4630618117)) (node (lf 4228259887) (lf 1103489670241091596) (lf 4228259887) (lf 4228259887)) (node (lf 119311307415701) (lf 7969885227341442498568) (lf 119311307415701) (lf 119311307415701)) (lf 136905708437720)) (node (node (lf 11879456909) (lf 8043600165833586163756) (lf 11879456909) (lf 11879456909)) (node (lf 16711622839) (lf 134700509429786) (lf 16711622839) (lf 16711622839)) (node (lf 6241869909) (lf 7305604288900155785236) (lf 6241869909) (lf 6241869909)) (lf 3293455)) (node (node (lf 87421711769747) (lf 126456722931776) (lf 87421711769747) (lf 87421711769747)) (node (lf 14161633475) (lf 1130525563267301412) (lf 14161633475) (lf 14161633475)) (node (lf 57731139264581) (lf 101166210138144) (lf 57731139264581) (lf 57731139264581)) (lf 3227973)) (node (node (lf 1351717) (lf 8412724223781565628506) (lf 1351717) (lf 1351717)) (node (lf 118760746287240) (lf 1130525565012131902) (lf 118760746287240) (lf 118760746287240)) (node (lf 7449927759) (lf 108863999836230) (lf 7449927759) (lf 7449927759)) (lf 3506553))) (node (node (node (lf 145136608681988) (lf 119858981978166) (lf 145136608681988) (lf 145136608681988)) (node (lf 16040452263) (lf 137998641659924) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856315781190) (lf 7010429357724455305228) (lf 12618104422856315781190) (lf 12618104422856315781190)) (lf 1810621)) (node (node (lf 12013756563) (lf 9371900847131911159852) (lf 12013756563) (lf 12013756563)) (node (lf 35738356211743) (lf 137999044706330) (lf 35738356211743) (lf 35738356211743)) (node (lf 8523620447) (lf 891794095449096212) (lf 8523620447) (lf 8523620447)) (lf 3522845)) (node (node (lf 86322065875085) (lf 9372062987713613070400) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026930679425286276) (lf 1103503965637296166) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 7969759141945038684196) (lf 1892455) (lf 1892455)) (lf 3260753)) (node (node (lf 1324114369164140578) (lf 1130485978969063432) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 7449731147) (lf 1103512763877933126) (lf 7449731147) (lf 7449731147)) (node (lf 1949872) (lf 8191246185913173721150) (lf 1949872) (lf 1949872)) (lf 3539327))) (node (node (node (lf 95118293049477) (lf 123158724870216) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388627) (lf 1103503964429336596) (lf 12282388627) (lf 12282388627)) (node (lf 123709622493385) (lf 7305604284502109274124) (lf 123709622493385) (lf 123709622493385)) (lf 3162371)) (node (node (lf 954848892909928580) (lf 116560447045686) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1144019871287591070) (lf 134702925594656) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1144037465621381278) (lf 855766397941694486) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3440941)) (node (node (lf 6375596059) (lf 9372062992111659581512) (lf 6375596059) (lf 6375596059)) (node (lf 126457663250626) (lf 1130522265135022122) (lf 126457663250626) (lf 126457663250626)) (node (lf 1108016365720846534) (lf 891813892429758502) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3277151)) (node (node (lf 11544125602) (lf 1103489669972656136) (lf 11544125602) (lf 11544125602)) (node (lf 1513262256791076880) (lf 134704670769240) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2056371) (lf 999906876395864132) (lf 2056371) (lf 2056371)) (lf 7822239228152575868956)))) (node (node (node (node (lf 1597573) (lf 8265096193911231774748) (lf 1597573) (lf 1597573)) (node (lf 103915728511117) (lf 1130488178260787212) (lf 103915728511117) (lf 103915728511117)) (node (lf 51133264076821) (lf 972878683709308936) (lf 51133264076821) (lf 51133264076821)) (lf 16712130791)) (node (node (lf 1187857) (lf 139652607492186) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 1130512368188047382) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610379350219) (lf 891789697402585100) (lf 122610379350219) (lf 122610379350219)) (lf 3293449)) (node (node (lf 14564139145) (lf 109964048269376) (lf 14564139145) (lf 14564139145)) (node (lf 5570601027) (lf 138001058660388) (lf 5570601027) (lf 5570601027)) (node (lf 827491) (lf 882806692369694746) (lf 827491) (lf 827491)) (lf 3440955)) (node (node (lf 2885984291) (lf 139653412798566) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874249) (lf 16443179088) (lf 57729796874249) (lf 57729796874249)) (node (lf 1630363545496207434) (lf 972874282441506864) (lf 1630363545496207434) (lf 1630363545496207434)) (lf 3482023))) (node (node (node (lf 9463472261) (lf 109962706092076) (lf 9463472261) (lf 9463472261)) (node (lf 7449468971) (lf 134699570298892) (lf 7449468971) (lf 7449468971)) (node (lf 9002984002601856041108) (lf 74773770665992) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2089211)) (node (node (lf 1543675923) (lf 8486367059599694495788) (lf 1543675923) (lf 1543675923)) (node (lf 21072691242) (lf 1103473178505953306) (lf 21072691242) (lf 21072691242)) (node (lf 6241820701) (lf 747678904554356756) (lf 6241820701) (lf 6241820701)) (lf 3277077)) (node (node (lf 86871888846994) (lf 8412670166292385923136) (lf 86871888846994) (lf 86871888846994)) (node (lf 11953868501719538221060) (lf 1130496976098770982) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 59930430971973) (lf 104458973855776) (lf 59930430971973) (lf 59930430971973)) (lf 3227975)) (node (node (lf 10773348923200854310916) (lf 9371972930014716657754) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1486237360290619458) (lf 134703328395332) (lf 1486237360290619458) (lf 1486237360290619458)) (node (lf 13503584176538181550126) (lf 972888582535184458) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3375485))) (node (node (node (lf 145140366835721) (lf 136351656640566) (lf 145140366835721) (lf 145140366835721)) (node (lf 11215908654132681342992) (lf 1130494775867523092) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104422855913029654) (lf 666609716033650700) (lf 12618104422855913029654) (lf 12618104422855913029654)) (lf 69826438225983)) (node (node (lf 1946329107) (lf 9150593961442522431532) (lf 1946329107) (lf 1946329107)) (node (lf 8523341871) (lf 134700510019610) (lf 8523341871) (lf 8523341871)) (node (lf 105785658228184424664121374) (lf 693636808134836246) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3277089)) (node (node (lf 846763051944411276) (lf 125357748158536) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1630279) (lf 1130534359494672422) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 882806693040783396) (lf 57731273252903) (lf 57731273252903)) (lf 3391829)) (node (node (lf 127005875364007) (lf 137997836353544) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198023) (lf 1130525565817438282) (lf 13893198023) (lf 13893198023)) (node (lf 203417570787410) (lf 104460584615998) (lf 203417570787410) (lf 203417570787410)) (lf 109961632350236))) (node (node (node (lf 94568470151309) (lf 139651399532616) (lf 94568470151309) (lf 94568470151309)) (node (lf 20669825044) (lf 1103466581167652886) (lf 20669825044) (lf 20669825044)) (node (lf 14564368585) (lf 747674506507845644) (lf 14564368585) (lf 14564368585)) (lf 3227907)) (node (node (lf 3691241495) (lf 126456051843126) (lf 3691241495) (lf 3691241495)) (node (lf 35738356162593) (lf 138002265882656) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690018385) (lf 909809593470238742) (lf 53332690018385) (lf 53332690018385)) (lf 3211569)) (node (node (lf 10671579287) (lf 126458065109076) (lf 10671579287) (lf 10671579287)) (node (lf 57729259987013) (lf 1103512761998884906) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108016365720617126) (lf 999900283486847014) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3514795)) (node (node (lf 26941055131661) (lf 1130514566271811592) (lf 26941055131661) (lf 26941055131661)) (node (lf 696403) (lf 5460866824533992112136) (lf 696403) (lf 696403)) (node (lf 9224480056518695862450) (lf 972886378143219782) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 105563585773596)))) (node (node (node (node (lf 106663500726404) (lf 8265123215508996046876) (lf 106663500726404) (lf 106663500726404)) (node (lf 8707709976289488486564) (lf 1130493675819008012) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12544200349672429731860) (lf 855758701360300040) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 16577781943)) (node (node (lf 5435957261) (lf 139653010145376) (lf 5435957261) (lf 5435957261)) (node (lf 7010591510958326464662) (lf 137998776270870) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 5682272796012252938260) (lf 122610245001371) (lf 122610245001371)) (lf 3244301)) (node (node (lf 972878684649324680) (lf 8412616123096857378880) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 5570650179) (lf 1103490771363348516) (lf 5570650179) (lf 5570650179)) (node (lf 6913024035) (lf 7969849208440028119066) (lf 6913024035) (lf 6913024035)) (lf 3350935)) (node (node (lf 12013838499) (lf 9371927890719907987540) (lf 12013838499) (lf 12013838499)) (node (lf 119310502125765) (lf 138003608961118) (lf 119310502125765) (lf 119310502125765)) (node (lf 893029) (lf 104465953325118) (lf 893029) (lf 893029)) (lf 3506547))) (node (node (node (lf 10000375941) (lf 123156845821996) (lf 10000375941) (lf 10000375941)) (node (lf 11879702699) (lf 1130525561656688652) (lf 11879702699) (lf 11879702699)) (node (lf 7986733145) (lf 5534689831825006821388) (lf 7986733145) (lf 7986733145)) (lf 2056429)) (node (node (lf 5570224147) (lf 116559775957036) (lf 5570224147) (lf 5570224147)) (node (lf 12953559197) (lf 1130500273828397082) (lf 12953559197) (lf 12953559197)) (node (lf 14832853149) (lf 891794094777696276) (lf 14832853149) (lf 14832853149)) (lf 3277079)) (node (node (lf 119857371898002) (lf 8412697187890150195264) (lf 119857371898002) (lf 119857371898002)) (node (lf 125907571876035) (lf 1130507971215212582) (lf 125907571876035) (lf 125907571876035)) (node (lf 13134568224772871192612) (lf 108857020432416) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3457353)) (node (node (lf 125355869642914) (lf 9371972933313251541088) (lf 125355869642914) (lf 125355869642914)) (node (lf 119860593516738) (lf 1130514570432561222) (lf 119860593516738) (lf 119860593516738)) (node (lf 17114718415) (lf 12348883024) (lf 17114718415) (lf 17114718415)) (lf 3473789))) (node (node (node (lf 109960827576452) (lf 116561118134336) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879702701) (lf 134702523645972) (lf 11879702701) (lf 11879702701)) (node (lf 8120901717) (lf 8781316788803793485836) (lf 8120901717) (lf 8120901717)) (lf 14093884494345342271550)) (node (node (lf 10182981046450943836164) (lf 7822284278442500816950) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 140200686117047) (lf 137999715434528) (lf 140200686117047) (lf 140200686117047)) (node (lf 140202833862863) (lf 82468741054486) (lf 140202833862863) (lf 140202833862863)) (lf 3260709)) (node (node (lf 990895282651824268) (lf 9150539933640156676168) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12027736546106405347394) (lf 1130507971483648042) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 108203214755541699262988326) (lf 7969849213937586257956) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3359063)) (node (node (lf 126456052433063) (lf 1130494775062216712) (lf 126456052433063) (lf 126456052433063)) (node (lf 16040714439) (lf 134704670638160) (lf 16040714439) (lf 16040714439)) (node (lf 2007251) (lf 7969885260326791331908) (lf 2007251) (lf 2007251)) (lf 125354795368476))) (node (node (node (lf 647185) (lf 1867876) (lf 647185) (lf 647185)) (node (lf 1396180759832092694) (lf 1103472078725873686) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 16711950553) (lf 891789696731185164) (lf 16711950553) (lf 16711950553)) (lf 3293443)) (node (node (lf 12282224791) (lf 8486457137089800208438) (lf 12282224791) (lf 12282224791)) (node (lf 106115691421881) (lf 138003205521440) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332555735073) (lf 747682203089240090) (lf 53332555735073) (lf 53332555735073)) (lf 3326257)) (node (node (lf 14966579351) (lf 125358956118106) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453641) (lf 1130514568956166192) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755017) (lf 792726999885283370) (lf 66527500755017) (lf 66527500755017)) (lf 3457381)) (node (node (lf 11068532859376786292772) (lf 1130522262853320712) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 679955) (lf 666607513789169672) (lf 679955) (lf 679955)) (node (lf 2023543) (lf 122052770775120) (lf 2023543) (lf 2023543)) (lf 9150449837458353291292))))) (node (node (node (node (node (lf 548869) (lf 116558702215196) (lf 548869) (lf 548869)) (node (lf 97318390292621) (lf 1103512759717183496) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 74772159660040) (lf 14698569875) (lf 14698569875)) (lf 8523800679)) (node (node (lf 1302673) (lf 123159530176596) (lf 1302673) (lf 1302673)) (node (lf 105015777091751) (lf 1130500273559961622) (lf 105015777091751) (lf 105015777091751)) (node (lf 51133398278219) (lf 8191120057635816423436) (lf 51133398278219) (lf 51133398278219)) (lf 3514795)) (node (node (lf 14563860629) (lf 8486511180285328752694) (lf 14563860629) (lf 14563860629)) (node (lf 106115624304824) (lf 138004682096672) (lf 106115624304824) (lf 106115624304824)) (node (lf 123710025212121) (lf 84667764310042) (lf 123710025212121) (lf 123710025212121)) (lf 3522869)) (node (node (lf 10625612834976808796176) (lf 126458870415456) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57729796874309) (lf 134702926594110) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976907) (lf 891806190077001770) (lf 7449976907) (lf 7449976907)) (lf 3391851))) (node (node (node (lf 4630585349) (lf 9371954881531346681884) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 134702523580428) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 8191237149027105013768) (lf 117112149942421) (lf 117112149942421)) (lf 206716307161192)) (node (node (lf 5436088337) (lf 139653412798566) (lf 5436088337) (lf 5436088337)) (node (lf 9076653868811560468630) (lf 134700241584150) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 828747003763834900) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211535)) (node (node (lf 6107160603) (lf 119859653066816) (lf 6107160603) (lf 6107160603)) (node (lf 13624729795) (lf 137999715794980) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 972862187813601306) (lf 15504007331) (lf 15504007331)) (lf 3522881)) (node (node (lf 12013887651) (lf 9371972926716181774420) (lf 12013887651) (lf 12013887651)) (node (lf 110514207752328) (lf 138001460625470) (lf 110514207752328) (lf 110514207752328)) (node (lf 15906676909) (lf 891820490707484740) (lf 15906676909) (lf 15906676909)) (lf 3424633))) (node (node (node (lf 13221798021) (lf 105565330604086) (lf 13221798021) (lf 13221798021)) (node (lf 12819226795) (lf 1103466581033435156) (lf 12819226795) (lf 12819226795)) (node (lf 6375923735) (lf 6272559594774731063308) (lf 6375923735) (lf 6375923735)) (lf 2007229)) (node (node (lf 10403111059) (lf 136350985551916) (lf 10403111059) (lf 10403111059)) (node (lf 4362592303) (lf 1130511268944838682) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 972878684514615316) (lf 1826911) (lf 1826911)) (lf 3244315)) (node (node (lf 15944730714125) (lf 9371954901322555981888) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182341) (lf 137999850012710) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099004218327990436) (lf 122052770775072) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3178833)) (node (node (lf 56628540203047) (lf 1103463281693196296) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449747535) (lf 1130525565549002822) (lf 7449747535) (lf 7449747535)) (node (lf 1949932) (lf 7969876249829001691198) (lf 1949932) (lf 1949932)) (lf 3408255))) (node (node (node (lf 1206988891270283277) (lf 1638472) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 12953460881) (lf 1130514567077117972) (lf 12953460881) (lf 12953460881)) (node (lf 66526963769429) (lf 828747003226963980) (lf 66526963769429) (lf 66526963769429)) (lf 1148555360443547838)) (node (node (lf 14295474325) (lf 9150449851752004452406) (lf 14295474325) (lf 14295474325)) (node (lf 864796144030826654) (lf 138000520839200) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708908190) (lf 855785094336987158) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3260711)) (node (node (lf 6375612447) (lf 9150593976835685220424) (lf 6375612447) (lf 6375612447)) (node (lf 1035941177416278210) (lf 1130514568553513002) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 135805726941351) (lf 828759099599880230) (lf 135805726941351) (lf 135805726941351)) (lf 3391835)) (node (node (lf 95669055742114) (lf 138001058430984) (lf 95669055742114) (lf 95669055742114)) (node (lf 1513262256791076936) (lf 138004682096720) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2023603) (lf 8191327254005001420868) (lf 2023603) (lf 2023603)) (lf 8043555121041219354652)))) (node (node (node (node (lf 1161964990027153412) (lf 126454307012636) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 103915728511141) (lf 1103464381473275916) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132995624981) (lf 855785093397463048) (lf 51132995624981) (lf 51132995624981)) (lf 7986798647)) (node (node (lf 1695903) (lf 139652204838996) (lf 1695903) (lf 1695903)) (node (lf 135802102669463) (lf 1130507970141470742) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765570287955625000986) (lf 972878683977744396) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3211529)) (node (node (lf 12416360585) (lf 9150620988537844842550) (lf 12416360585) (lf 12416360585)) (node (lf 1597507) (lf 1130496975964553252) (lf 1597507) (lf 1597507)) (node (lf 15101296856) (lf 828753601236353050) (lf 15101296856) (lf 15101296856)) (lf 3522871)) (node (node (lf 10625756967207516209168) (lf 136354743648356) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 57729259970569) (lf 138001998348358) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449894955) (lf 8781650071668893925418) (lf 7449894955) (lf 7449894955)) (lf 3285391))) (node (node (node (lf 2483200005) (lf 9372062967922403770396) (lf 2483200005) (lf 2483200005)) (node (lf 7449485359) (lf 1130512367516958732) (lf 7449485359) (lf 7449485359)) (node (lf 121510330671253) (lf 891787499989942280) (lf 121510330671253) (lf 121510330671253)) (lf 136905708437688)) (node (node (lf 11879456905) (lf 9150404810258172526636) (lf 11879456905) (lf 11879456905)) (node (lf 16711688377) (lf 137999044313114) (lf 16711688377) (lf 16711688377)) (node (lf 6241869853) (lf 693635711844433940) (lf 6241869853) (lf 6241869853)) (lf 3326223)) (node (node (lf 120407194837147) (lf 136352327729216) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235375299) (lf 134701181108260) (lf 15235375299) (lf 15235375299)) (node (lf 57731139264549) (lf 91264834125856) (lf 57731139264549) (lf 57731139264549)) (lf 3342661)) (node (node (lf 6778298403) (lf 8486511200076538052698) (lf 6778298403) (lf 6778298403)) (node (lf 1663051) (lf 138001460822078) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 999907981276201030) (lf 7449927727) (lf 7449927727)) (lf 3539321))) (node (node (node (lf 1188989885118226436) (lf 123157516910646) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 16040583343) (lf 1103472078591655956) (lf 16040583343) (lf 16040583343)) (node (lf 12618104422856315781142) (lf 7231790286609372577804) (lf 12618104422856315781142) (lf 12618104422856315781142)) (lf 1126034063100707004)) (node (node (lf 14161240211) (lf 8265123224305089069100) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956087) (lf 1103500666297057306) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701855) (lf 8191264177221939052564) (lf 69825498701855) (lf 69825498701855)) (lf 3178785)) (node (node (lf 103914386186381) (lf 116561655005256) (lf 103914386186381) (lf 103914386186381)) (node (lf 8412670170696942895236) (lf 1130525563401519142) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273482311) (lf 765702103586127908) (lf 57731273482311) (lf 57731273482311)) (lf 3293521)) (node (node (lf 1324114369164197927) (lf 1103466580228128776) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 6375989319) (lf 1130534361642156102) (lf 6375989319) (lf 6375989319)) (node (lf 1933488) (lf 891817186803892286) (lf 1933488) (lf 1933488)) (lf 94568469331996))) (node (node (node (lf 774704907479523460) (lf 125357748158536) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 100067571941522) (lf 1130525562193559572) (lf 100067571941522) (lf 100067571941522)) (node (lf 136904298930389) (lf 693631313797922828) (lf 136904298930389) (lf 136904298930389)) (lf 3187075)) (node (node (lf 1237015) (lf 119858981978166) (lf 1237015) (lf 1237015)) (node (lf 9371810785588483047582) (lf 138001460477984) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1144036915530023070) (lf 7969849206241004863510) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3457325)) (node (node (lf 4228112407) (lf 119860995244116) (lf 4228112407) (lf 4228112407)) (node (lf 1646665) (lf 1130525563669954602) (lf 1646665) (lf 1646665)) (node (lf 1108016365720846502) (lf 909828290939273254) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3318163)) (node (node (lf 11678343330) (lf 1130511267736879112) (lf 11678343330) (lf 11678343330)) (node (lf 12396644407632502259728) (lf 134705073422430) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859795) (lf 8781650085962545086532) (lf 1859795) (lf 1859795)) (lf 8264961085922410414108)))) (node (node (node (node (lf 1335443) (lf 8412670146501176623132) (lf 1335443) (lf 1335443)) (node (lf 130304007577741) (lf 134699569905676) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972254741) (lf 999900281473581064) (lf 48933972254741) (lf 48933972254741)) (lf 16712130743)) (node (node (lf 1140957193) (lf 125359358771296) (lf 1140957193) (lf 1140957193)) (node (lf 105015642742935) (lf 1103492969447112726) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610379350171) (lf 8191264172823892541452) (lf 122610379350171) (lf 122610379350171)) (lf 3326217)) (node (node (lf 101165137297544) (lf 7822320312737077985344) (lf 101165137297544) (lf 101165137297544)) (node (lf 6644342851) (lf 1103486373316771876) (lf 6644342851) (lf 6644342851)) (node (lf 6778806339) (lf 101165405175834) (lf 6778806339) (lf 6778806339)) (lf 3473723)) (node (node (lf 2886000675) (lf 139654620758136) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745161) (lf 16845832272) (lf 57730333745161) (lf 57730333745161)) (node (lf 1630363545496207402) (lf 882809992917844030) (lf 1630363545496207402) (lf 1630363545496207402)) (lf 3359091))) (node (node (node (lf 10000343173) (lf 1409068) (lf 10000343173) (lf 10000343173)) (node (lf 4228243495) (lf 137998105182220) (lf 4228243495) (lf 4228243495)) (node (lf 9003002017000365523092) (lf 972852293282758664) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2056411)) (node (node (lf 1812111379) (lf 9371810775139363586092) (lf 1812111379) (lf 1812111379)) (node (lf 21072691226) (lf 1130494776270176282) (lf 21072691226) (lf 21072691226)) (node (lf 12839366271999406669852) (lf 101165002129428) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3162391)) (node (node (lf 981871590655615122) (lf 8486457142587358347328) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11953940559313576148996) (lf 1130500274633703462) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731139018789) (lf 972881979022753824) (lf 57731139018789) (lf 57731139018789)) (lf 3260743)) (node (node (lf 125905692565667) (lf 9150621008329054142554) (lf 125905692565667) (lf 125905692565667)) (node (lf 13826089154) (lf 1103500669115629636) (lf 13826089154) (lf 13826089154)) (node (lf 17114718439) (lf 999910180299456586) (lf 17114718439) (lf 17114718439)) (lf 3391869))) (node (node (node (lf 9731907717) (lf 139650191573046) (lf 9731907717) (lf 9731907717)) (node (lf 1369121227842879504) (lf 1103475377126588436) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1777753) (lf 7969660049559096819724) (lf 1777753) (lf 1777753)) (lf 1720444884563640414)) (node (node (lf 5704425491) (lf 9150611975841031946284) (lf 5704425491) (lf 5704425491)) (node (lf 96114251527134608588390430) (lf 137999044902938) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025195727) (lf 7010456384819777716246) (lf 123710025195727) (lf 123710025195727)) (lf 3326241)) (node (node (lf 990878240020267148) (lf 136352864600136) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5302198343) (lf 1130500274902138922) (lf 5302198343) (lf 5302198343)) (node (lf 61029808136231) (lf 101166076264484) (lf 61029808136231) (lf 61029808136231)) (lf 3424597)) (node (node (lf 100067236438178) (lf 1103472077786349576) (lf 100067236438178) (lf 100067236438178)) (node (lf 14966972619) (lf 134703731245130) (lf 14966972619) (lf 14966972619)) (node (lf 2023669) (lf 8191327250706466537534) (lf 2023669) (lf 2023669)) (lf 1277980))) (node (node (node (lf 94568470126724) (lf 1736788) (lf 94568470126724) (lf 94568470126724)) (node (lf 1499191) (lf 1130488178931875862) (lf 1499191) (lf 1499191)) (node (lf 16711885013) (lf 101164465258508) (lf 16711885013) (lf 16711885013)) (lf 3252619)) (node (node (lf 1252030385236402194) (lf 136351656640566) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 175926223028272) (lf 16442327072) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690018337) (lf 972859988790345750) (lf 53332690018337) (lf 53332690018337)) (lf 3244337)) (node (node (lf 12819095707) (lf 136353669906516) (lf 12819095707) (lf 12819095707)) (node (lf 40136939708425) (lf 1130534359763107882) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870067985174806694) (lf 101166210678822) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375461)) (node (node (lf 24741897609229) (lf 134699301863432) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 5682227753418909384712) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 8191327257303536304202) (lf 2040053) (lf 2040053)) (lf 7822284264148849655836)))) (node (node (node (node (lf 1089541) (lf 9150566931048665137180) (lf 1089541) (lf 1089541)) (node (lf 8707655931444491223180) (lf 1103473177566429196) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12544200348022960848916) (lf 855758702970912776) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1144050661371723958)) (node (node (lf 2214731785) (lf 126459138850916) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651925158) (lf 1103500666028621846) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675210) (lf 675621310113693716) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260685)) (node (node (lf 118759605059720) (lf 8486403099391829803072) (lf 118759605059720) (lf 118759605059720)) (node (lf 13356277955) (lf 1130512369127571492) (lf 13356277955) (lf 13356277955)) (node (lf 15504023779) (lf 8191210137324945391642) (lf 15504023779) (lf 15504023779)) (lf 3375425)) (node (node (lf 15235063971) (lf 8412724220483030745172) (lf 15235063971) (lf 15235063971)) (node (lf 110514274869385) (lf 16443179112) (lf 110514274869385) (lf 110514274869385)) (node (lf 892973) (lf 972881985465417790) (lf 892973) (lf 892973)) (lf 3539315))) (node (node (node (lf 11074117765) (lf 125355869110316) (lf 11074117765) (lf 11074117765)) (node (lf 11879702695) (lf 134699570495500) (lf 11879702695) (lf 11879702695)) (node (lf 6376071191) (lf 5682263784414951669772) (lf 6376071191) (lf 6376071191)) (lf 2056413)) (node (node (lf 10134659219) (lf 119858310889516) (lf 10134659219) (lf 10134659219)) (node (lf 12684992669) (lf 134702523695130) (lf 12684992669) (lf 12684992669)) (node (lf 15101305045) (lf 81369229426708) (lf 15101305045) (lf 15101305045)) (lf 3293463)) (node (node (lf 1286173) (lf 8486484164185122619456) (lf 1286173) (lf 1286173)) (node (lf 125908377182403) (lf 1130511269750145062) (lf 125908377182403) (lf 125908377182403)) (node (lf 125909316706469) (lf 108858631045152) (lf 125909316706469) (lf 125909316706469)) (lf 3490121)) (node (node (lf 1026915284114751620) (lf 9371981940512506298464) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 134703462613062) (lf 1695823) (lf 1695823)) (node (lf 17114718383) (lf 118759604682840) (lf 17114718383) (lf 17114718383)) (lf 3506557))) (node (node (node (lf 1155085) (lf 125357211287616) (lf 1155085) (lf 1155085)) (node (lf 12953460911) (lf 1103486372243030036) (lf 12953460911) (lf 12953460911)) (node (lf 6510288969) (lf 5682272791614206427148) (lf 6510288969) (lf 6510288969)) (lf 140204310388959)) (node (node (lf 10537312403) (lf 8043645207327418089526) (lf 10537312403) (lf 10537312403)) (node (lf 140200686117039) (lf 134701314785312) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202833862815) (lf 738672807629848598) (lf 140202833862815) (lf 140202833862815)) (lf 3309861)) (node (node (lf 1302559) (lf 9371900862525073948744) (lf 1302559) (lf 1302559)) (node (lf 127007083520195) (lf 1103489672254357546) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143526599) (lf 8191237164420267802660) (lf 131407143526599) (lf 131407143526599)) (lf 3408215)) (node (node (lf 1035927981531652258) (lf 1103475376321282056) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16040845519) (lf 134705073340496) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 891820485338775620) (lf 2007219) (lf 2007219)) (lf 126454307012636))) (node (node (node (lf 385055) (lf 1884262) (lf 385055) (lf 385055)) (node (lf 1396180759362191382) (lf 1103473178237517846) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 16711885001) (lf 76971182915596) (lf 16711885001) (lf 16711885001)) (lf 3318163)) (node (node (lf 100615985488019) (lf 9371900852629469298742) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115691421873) (lf 134705073340448) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332287299617) (lf 101165404782618) (lf 53332287299617) (lf 53332287299617)) (lf 3375413)) (node (node (lf 14966841503) (lf 126458467762266) (lf 14966841503) (lf 14966841503)) (node (lf 57730333745223) (lf 138000521101360) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500738633) (lf 855785095679164458) (lf 66527500738633) (lf 66527500738633)) (lf 3457383)) (node (node (lf 11068532857727317475340) (lf 1103503963624030216) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698586323) (lf 666607517010395144) (lf 14698586323) (lf 14698586323)) (node (lf 8523817079) (lf 1071978764487606352) (lf 8523817079) (lf 8523817079)) (lf 9371810766343270563868))))) (node (node (node (node (node (lf 286739) (lf 119857237147676) (lf 286739) (lf 286739)) (node (lf 130304007577771) (lf 1130534357481406472) (lf 130304007577771) (lf 130304007577771)) (node (lf 981901281160872082) (lf 74773770272776) (lf 981901281160872082) (lf 981901281160872082)) (lf 1040503)) (node (node (lf 1433745) (lf 125358553464916) (lf 1433745) (lf 1433745)) (node (lf 105015777091735) (lf 134702523662358) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909905995) (lf 765688909446594572) (lf 52232909905995) (lf 52232909905995)) (lf 3547567)) (node (node (lf 12416376969) (lf 9371954895824997842998) (lf 12416376969) (lf 12416376969)) (node (lf 106115624304816) (lf 1103473179177041956) (lf 106115624304816) (lf 106115624304816)) (node (lf 123709958095064) (lf 972862187813208090) (lf 123709958095064) (lf 123709958095064)) (lf 3359031)) (node (node (lf 10625756950164884652048) (lf 136354475212896) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 44535120437257) (lf 138001461477438) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315677227) (lf 8191264189316566958122) (lf 7315677227) (lf 7315677227)) (lf 3457387))) (node (node (node (lf 1409392645) (lf 8486529180390187106332) (lf 1409392645) (lf 1409392645)) (node (lf 3288719403) (lf 138001058463756) (lf 3288719403) (lf 3288719403)) (node (lf 121510599237829) (lf 882780300735184904) (lf 121510599237829) (lf 121510599237829)) (lf 206716307161176)) (node (node (lf 5436219409) (lf 139654620758136) (lf 5436219409) (lf 5436219409)) (node (lf 12953526455) (lf 137998776467478) (lf 12953526455) (lf 12953526455)) (node (lf 1810525) (lf 7010456383720266088468) (lf 1810525) (lf 1810525)) (lf 3244303)) (node (node (lf 6107127827) (lf 123158187999296) (lf 6107127827) (lf 6107127827)) (node (lf 14161600707) (lf 1103500666968145956) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 101166075904032) (lf 1876069) (lf 1876069)) (lf 3547567)) (node (node (lf 15235113123) (lf 9371981933915436531796) (lf 15235113123) (lf 15235113123)) (node (lf 972888033719779464) (lf 1103500668712976446) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1957999) (lf 107764488208452) (lf 1957999) (lf 1957999)) (lf 3449251))) (node (node (node (lf 7231862348606289805445) (lf 1490998) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040452267) (lf 1130488178797658132) (lf 16040452267) (lf 16040452267)) (node (lf 7986733079) (lf 6493920523659648335884) (lf 7986733079) (lf 7986733079)) (lf 1941725)) (node (node (lf 12013723795) (lf 139649520484396) (lf 12013723795) (lf 12013723795)) (node (lf 8523358271) (lf 1130512368456482842) (lf 8523358271) (lf 8523358271)) (node (lf 6510338139) (lf 101165002719252) (lf 6510338139) (lf 6510338139)) (lf 3277083)) (node (node (lf 18143888187405) (lf 9371972915721065496640) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026937276696404162) (lf 1103500667102363686) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9003074083391570215076) (lf 828753601907441700) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211601)) (node (node (lf 1324087980348203042) (lf 1130484879457419272) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 5302214727) (lf 134703462809670) (lf 5302214727) (lf 5302214727)) (node (lf 15973843120) (lf 891817185193279550) (lf 15973843120) (lf 15973843120)) (lf 3441023))) (node (node (node (lf 86321394720901) (lf 116561655005256) (lf 86321394720901) (lf 86321394720901)) (node (lf 864788446912544912) (lf 134700107169812) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426865737) (lf 7010456379322219577356) (lf 66526426865737) (lf 66526426865737)) (lf 1148555359906676926)) (node (node (lf 14295408773) (lf 9150485880549023481910) (lf 14295408773) (lf 14295408773)) (node (lf 1144019871287656622) (lf 16443179040) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1144037465621479582) (lf 101165136740374) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3309863)) (node (node (lf 2080595991) (lf 9371954905720602493000) (lf 2080595991) (lf 2080595991)) (node (lf 126457260597442) (lf 138000118448170) (lf 126457260597442) (lf 126457260597442)) (node (lf 131407143297191) (lf 855785095410728998) (lf 131407143297191) (lf 131407143297191)) (lf 3440987)) (node (node (lf 95669055742114) (lf 1103486371437723656) (lf 95669055742114) (lf 95669055742114)) (node (lf 12396644407632502259728) (lf 1103503968992739416) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056419) (lf 972885278631592004) (lf 2056419) (lf 2056419)) (lf 7084369465202851627036)))) (node (node (node (node (lf 1204357) (lf 136349911810076) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 1130485979237498892) (lf 97318390243469) (lf 97318390243469)) (node (lf 46734814781461) (lf 891813890416492552) (lf 46734814781461) (lf 46734814781461)) (lf 974903)) (node (node (lf 1695919) (lf 123159932829786) (lf 1695919) (lf 1695919)) (node (lf 105015642841255) (lf 1103489670912180246) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765570287405265141786) (lf 101164465848332) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3227913)) (node (node (lf 14563844233) (lf 9371981917422762115126) (lf 14563844233) (lf 14563844233)) (node (lf 4765294659) (lf 1130500274499485732) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 8191120065332397817882) (lf 1859683) (lf 1859683)) (lf 3359035)) (node (node (lf 1335331) (lf 139653278580836) (lf 1335331) (lf 1335331)) (node (lf 57730333810761) (lf 134703731900490) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449698347) (lf 855785096081817648) (lf 7449698347) (lf 7449698347)) (lf 3309935))) (node (node (node (lf 4630683653) (lf 100067101294636) (lf 4630683653) (lf 4630683653)) (node (lf 3154468903) (lf 1103492968776024076) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406084) (lf 972852292208951304) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1121531563521802424)) (node (node (lf 96766755176584) (lf 105564659515436) (lf 96766755176584) (lf 96766755176584)) (node (lf 136352328261814) (lf 1103472078994309146) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321749) (lf 7969687075554907602964) (lf 6510321749) (lf 6510321749)) (lf 3195157)) (node (node (lf 120407060603027) (lf 139650862661696) (lf 120407060603027) (lf 120407060603027)) (node (lf 1613893) (lf 1103512761596231716) (lf 1613893) (lf 1613893)) (node (lf 59930162520101) (lf 104465953177632) (lf 59930162520101) (lf 59930162520101)) (lf 3162439)) (node (node (lf 3020201989) (lf 9150593986731289870426) (lf 3020201989) (lf 3020201989)) (node (lf 6107553867) (lf 1130534361105285182) (lf 6107553867) (lf 6107553867)) (node (lf 8523735119) (lf 108864000032838) (lf 8523735119) (lf 8523735119)) (lf 3187075))) (node (node (node (lf 1188989885118226436) (lf 125356540198966) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1450033) (lf 1130493676355878932) (lf 1450033) (lf 1450033)) (node (lf 12618104419557378146326) (lf 7305577262904345001996) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 2089087)) (node (node (lf 7748434236364146507923) (lf 8486484153190006341676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228309039) (lf 1130522264061280282) (lf 4228309039) (lf 4228309039)) (node (lf 8523604059) (lf 972858889278717972) (lf 8523604059) (lf 8523604059)) (lf 3211553)) (node (node (lf 121506572230797) (lf 119860189937736) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276495052932) (lf 137999850209318) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029942616135) (lf 792723701350400036) (lf 61029942616135) (lf 61029942616135)) (lf 3342673)) (node (node (lf 10847144912193109418018) (lf 1130488177992351752) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7449731143) (lf 138002265931850) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 972881979022901310) (lf 974947) (lf 974947)) (lf 100066027552796))) (node (node (node (lf 85771571798148) (lf 126457259802696) (lf 85771571798148) (lf 85771571798148)) (node (lf 2523172) (lf 134700107366420) (lf 2523172) (lf 2523172)) (node (lf 15101272277) (lf 7969687071156861091852) (lf 15101272277) (lf 15101272277)) (lf 3195139)) (node (node (lf 2080563219) (lf 123157516910646) (lf 2080563219) (lf 2080563219)) (node (lf 1144019320927797406) (lf 134703328296992) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1843297) (lf 8191210135125922136086) (lf 1843297) (lf 1843297)) (lf 3522861)) (node (node (lf 6375596055) (lf 123159530176596) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453701) (lf 134701583761450) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071983720075411622) (lf 101166210482214) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3440993)) (node (node (lf 1417261) (lf 1103490769484300296) (lf 1417261) (lf 1417261)) (node (lf 1513262256791027728) (lf 138003608305758) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1859763) (lf 972886377069412422) (lf 1859763) (lf 1859763)) (lf 9371765730346996776988)))) (node (node (node (node (lf 1597587) (lf 9150539909450900865052) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 137998104789004) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132995510293) (lf 101164197412872) (lf 51132995510293) (lf 51132995510293)) (lf 17114783975)) (node (node (lf 2214731789) (lf 126458870415456) (lf 2214731789) (lf 2214731789)) (node (lf 135802505322647) (lf 1130514567211335702) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066955) (lf 972854491232206860) (lf 122610245066955) (lf 122610245066955)) (lf 3178765)) (node (node (lf 118757323341960) (lf 8043681241621995257920) (lf 118757323341960) (lf 118757323341960)) (node (lf 5033746499) (lf 1130507971080994852) (lf 5033746499) (lf 5033746499)) (node (lf 6778806307) (lf 972878684917268506) (lf 6778806307) (lf 6778806307)) (lf 3522875)) (node (node (lf 11208532131) (lf 8265123246295321624660) (lf 11208532131) (lf 11208532131)) (node (lf 99135754527527676485877828) (lf 134704671424600) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1630362445313294378) (lf 891817192172601406) (lf 1630362445313294378) (lf 1630362445313294378)) (lf 3391859))) (node (node (node (lf 11074084997) (lf 116559775957036) (lf 11074084997) (lf 11074084997)) (node (lf 7449468967) (lf 1103500665357533196) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834291348) (lf 999873891047030792) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 893021)) (node (node (lf 5570207763) (lf 109962706092076) (lf 5570207763) (lf 5570207763)) (node (lf 21072527386) (lf 1103475377529241626) (lf 21072527386) (lf 21072527386)) (node (lf 15101305051) (lf 855765297221861396) (lf 15101305051) (lf 15101305051)) (lf 3211543)) (node (node (lf 119857371906203) (lf 9150539929242110165056) (lf 119857371906203) (lf 119857371906203)) (node (lf 11953940565910847266820) (lf 134702523793446) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 13134568226422340206660) (lf 999903577189629984) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3293511)) (node (node (lf 125905692565637) (lf 9371981937213971415130) (lf 125905692565637) (lf 125905692565637)) (node (lf 14631420107) (lf 1130525565414785092) (lf 14631420107) (lf 14631420107)) (node (lf 16040911055) (lf 111063023288394) (lf 16040911055) (lf 16040911055)) (lf 3416479))) (node (node (node (lf 13490004101) (lf 109964048269376) (lf 13490004101) (lf 13490004101)) (node (lf 11215908654132681342992) (lf 1130496974890811412) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510288981) (lf 8191020978444014092300) (lf 6510288981) (lf 6510288981)) (lf 1720444884563640382)) (node (node (lf 5704491029) (lf 9372062976718496792620) (lf 5704491029) (lf 5704491029)) (node (lf 106115691372719) (lf 1130534358689366042) (lf 106115691372719) (lf 106115691372719)) (node (lf 140202833862875) (lf 693636811356061718) (lf 140202833862875) (lf 140202833862875)) (lf 3178789)) (node (node (lf 990895282651873428) (lf 139651399532616) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 6912811079) (lf 134702523826218) (lf 6912811079) (lf 6912811079)) (node (lf 108203214782563847118798918) (lf 972878685588357156) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490133)) (node (node (lf 126455515504802) (lf 1130493675550572552) (lf 126455515504802) (lf 126455515504802)) (node (lf 16040714443) (lf 138002266128458) (lf 16040714443) (lf 16040714443)) (node (lf 2056437) (lf 972881980096708670) (lf 2056437) (lf 2056437)) (lf 116558702215196))) (node (node (node (lf 253969) (lf 1785946) (lf 253969) (lf 253969)) (node (lf 34638307581975) (lf 134700240994326) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930377) (lf 855760899175350284) (lf 136904298930377) (lf 136904298930377)) (lf 3260675)) (node (node (lf 10671546515) (lf 8265096208204882935862) (lf 10671546515) (lf 10671546515)) (node (lf 175926223028256) (lf 16844980256) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332689952801) (lf 972859989864153110) (lf 53332689952801) (lf 53332689952801)) (lf 3260721)) (node (node (lf 14966579355) (lf 139652204838996) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852103) (lf 1130507971886301232) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500755045) (lf 1071957877524906022) (lf 66527500755045) (lf 66527500755045)) (lf 3391845)) (node (node (lf 26941055082509) (lf 137997836746760) (lf 26941055082509) (lf 26941055082509)) (node (lf 745555) (lf 630578716770140168) (lf 745555) (lf 745555)) (node (lf 2007269) (lf 972888577166475338) (lf 2007269) (lf 2007269)) (lf 8265006121918684200988)))) (node (node (node (node (lf 872488965) (lf 9371927859933582409756) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488486540) (lf 1130494775330652172) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12544200349672429617172) (lf 7305793433487435923464) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 2039929)) (node (node (lf 3288473609) (lf 136354743648356) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925142) (lf 1130522263792844822) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675162) (lf 675621313334919188) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293453)) (node (node (lf 118759605043336) (lf 9150485886046581620800) (lf 118759605043336) (lf 118759605043336)) (node (lf 13624713411) (lf 1103492970386636836) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 882790196339834906) (lf 15369789635) (lf 15369789635)) (lf 3408193)) (node (node (lf 11476983971) (lf 9150593983432754987092) (lf 11476983971) (lf 11476983971)) (node (lf 119310502125705) (lf 1130511271360757822) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315693613) (lf 999903583229689918) (lf 7315693613) (lf 7315693613)) (lf 3252619))) (node (node (node (lf 13221601413) (lf 126455380754476) (lf 13221601413) (lf 13221601413)) (node (lf 12819243183) (lf 1103512759985618956) (lf 12819243183) (lf 12819243183)) (node (lf 5973270551) (lf 666609712812425228) (lf 5973270551) (lf 5973270551)) (lf 2056381)) (node (node (lf 10403094675) (lf 123156845821996) (lf 10403094675) (lf 10403094675)) (node (lf 105565801250972) (lf 138001058578458) (lf 105565801250972) (lf 105565801250972)) (node (lf 15101304989) (lf 972858889278324756) (lf 15101304989) (lf 15101304989)) (lf 3326231)) (node (node (lf 18143888236565) (lf 9371927879724791709760) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377215173) (lf 1103490771497566246) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307497435301) (lf 118753162035232) (lf 130307497435301) (lf 130307497435301)) (lf 3162443)) (node (node (lf 125355399856260) (lf 9372063005305799114848) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465227) (lf 138001997496390) (lf 5436465227) (lf 5436465227)) (node (lf 140203773452495) (lf 122058139566174) (lf 140203773452495) (lf 140203773452495)) (lf 3539325))) (node (node (node (lf 9887652997286160605188) (lf 126456722931776) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 106114751766673) (lf 1130507970007253012) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120967257) (lf 675616915288408076) (lf 8120967257) (lf 8120967257)) (lf 140203773386943)) (node (node (lf 14295408787) (lf 8265006136212335362102) (lf 14295408787) (lf 14295408787)) (node (lf 140200686117023) (lf 137999849668640) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202699612367) (lf 828753600967917590) (lf 140202699612367) (lf 140202699612367)) (lf 3162407)) (node (node (lf 2214846491) (lf 8265123239698251857992) (lf 2214846491) (lf 2214846491)) (node (lf 127007486189767) (lf 1130511270018580522) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526567) (lf 891802891542118436) (lf 131407143526567) (lf 131407143526567)) (lf 3424599)) (node (node (lf 1400875) (lf 1130496974085505032) (lf 1400875) (lf 1400875)) (node (lf 1071978770998051014) (lf 138003608223824) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056439) (lf 972885277557784644) (lf 2056439) (lf 2056439)) (lf 136349911810076))) (node (node (node (lf 647199) (lf 2031736) (lf 647199) (lf 647199)) (node (lf 105015777091763) (lf 1130494776001740822) (lf 105015777091763) (lf 105015777091763)) (node (lf 1117015867454554312) (lf 972854491231813644) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3326211)) (node (node (lf 100066162565266) (lf 8265123229802647207990) (lf 100066162565266) (lf 100066162565266)) (node (lf 106115691389105) (lf 138003608223776) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738600517712) (lf 855768595756744730) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391797)) (node (node (lf 999903581552459926) (lf 136354072559706) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 48933166964745) (lf 1130522265537675312) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282196222757368004680) (lf 972878685991010346) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3228009)) (node (node (lf 11068532859376786243596) (lf 1130525561388253192) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14295916739) (lf 693629111553441800) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 999917871512141912) (lf 8121147495) (lf 8121147495)) (lf 109961632350236))))))
set_option maxRecDepth 524288 in
private def p36460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14227c2c2ad06093e0e11e8ea28edf1dbc2804f818c660bfc1734f7f8bfa18927bec635027604dc31f863d002a003c05f81b9041e056a3b2c7b70ec93dee2d385c68f4b1e9c3d24f798d56020a7bbcac31d7e2a327bac2a706093dce75f8abe9ee31d843b987c88ea71edc3a94f6f87762e8a73bc1ed16b51c3e17a8e770e1d3db630384cb0cb13dae5d183cb175d3da60ba82ee9ecf07ac0f4801501163a2a75fc1731d7d3aa631a8ea89ecb18d400f80211452297c754c0bf029604e23e0c7c30f823a0a74ecab90b1e2b225f4ce9517d2093c31f8633049a3aa474e44e789ce273a754cbe90c6a18cc0be8ea917353d8e113822916653d7e18b800c9e8f0f341e48f469ebb18cc0bc828705dd3aae05f8ed097d33a54126863f0c7a3d747ad817502fa3d7c0ab80e50222141c41b88411d5620ec2328be89ebf1f340428f5f1ec23d8c7b281411d562bfa7b2ceab15a13d8e7558a3a9ec302147594f5f80e6291e7af8a47141604fc5094a47828e05045234f5f94962ab40a28a169eb718cc7ad4f5d8c660ab415582e69eb70bbc15382ea9eb32bcc0b08a969e773cec53a815f14f13d5e0ae8ae302be058455c8ebf15053d5607a80b90166291a7a9c63516ca392c5b14f518f3e1b8a7a7c6d11e9b1e7c3474f4b8c6a27cc72589f09e9318d41e583cf1e8f2d0c7258b409e8b029c0414f4384de39a415a4f418f861c3a79fc08d05dd3cf6051809f13a53cee0b0816715593ce65a1855517753cde3d886989d6f3adc12a4f358c6a2ad456485551c962b1a70fc5d30c72387c3ca46898d121962763c6891d051dd62e98ec70ee93cce01e806c9e1f3c3c3714f3187b23c72797c15f02823cb604180611e571a8c3d786968e6f02640fb82548d0304040ab467d8e72020c34086ac8cdb1b7c373866d0cfa1a2c39b8f0a9e531a9c041467581061a8c353866d0cea1a2c3998f0b9e16013a793c08306b61a9c792c79f0e653c8e0c781ec9e4306540e44f1f8c6a0eda78ec6350c6613b278dc01503d93c667258bc49e2f1ae407a4f158096000407a46f38d321ec43794f119e22020a33cc67901053c4e3cf86b89e231ae4787c79f0d4d19e633c86a88df319f437c4f0d9e1a2b440b78a749e1b059c0b58aa29e1700141ad4f09807a06e2783c7af0d693c16011809d1e07012c780c0831d6b3ad43454eff84920a140ea46c78f1a1b1a77ec63b0b913bee31982ff050a0b9a77cc6e50cf319e435d80f49d933b2436f4ef782ce03d277ac7af0dbd3bce153830a9de31ec43614eef817212240944eed8c7e18ec10f8223048a3bae0cc81ec9dd31ebc3974ee78f621a92338c1290d8619c4772c6a501053b8e3368ee18d9a061a769c0b91da53b7e31982eb01220bc41de8edd830a3b6e0418eb50d993b6631a81369daf0bbc11f830a9dab02141334ed38d461a9433686710d9a1b0c0c384c702513b460ba8e8a9d9f1aec3c686e49d9b03d40258ecb8d6a3b263d7868a8d5f1b3c3d886ae9d8f1f0c3ca4ec58cfa1b9a3c2c7b70f093b0e05281849d831b9c041867d0d553afe31a8eba838309140f441bb837600440e04ebd832a071a75dc0c502753ae61298eb781061bc475ac7af0d453ace01d806c9d6318d41e683c91d5f2f347258bd89d5b3a8c5984eab8c6a18cc754c843099e20e2753c6331d4b021404382ee9d47065c0ea4ea1898a142274fc63f0c66016c0898085010e02b474ec30b05d53a6e01c805a9d3317f432b8e979c2a188a74ac63b0b893a4e18e83669d23004c747c01903713a3632b86898f821a243d9c7b30c713a2e31a813a9c330f6427642e98bfa3862173c2e901160b9a386c5b50cc51a1e343870c9cd339a43874e898342068c2f94e878bea11c43154e8581a2045a741c5fd0cb1398e731870e9d031e8c37fc7b70dfd1a0e3d286830e420bd273fc66d1cfb1d141f44e7b8c160d5c225472382fa0bac04784ea8d0b1dc4342872305ed39e60ce801a9cef1a2438e4e758c121962739c2f704f61c74383c7c30e0d39c623e8e609cdf060c17b4e6d81ca055a380c70105ee1a0c3904e6b8f8239a63e186fc9ccf09c471bc6391c6e1c023ccc7990ba51d563d387549ccb0bfc2e547638f861d8a731c7c30f4139862fa862a9cbf1a0c385827a9cbb174c3b387a70f31396e22587510eb71f0c3ad4e598f4e1c0272bc26504ba024272ac2bb0c99079612281e49ca7090c0f34e518c4613fc3b7c7a50f4e1dba727c5f70a82191c21742798c120b3413c4e4d801e005c1a44e4b87a60c941dd4e499c9230bc1bc8c2a9c9338fc619837d1851391e12a8e458dbe1ebc3784e43810a02242724e4187b205ec2724e3f871e0ddc6164e3d8e6a38ee3c686ba9c7318e43bc8e378f4e1ee20cec19b033a17ca71ac3d306c538ce2e285cd048238c61ee80909c5f030c2034e2d877e0faa715c01701d518c62fa86309c5317d4308862e9c4f02b402d4e258f5e1d12711c63d0a19139e4f9848913fd138e273808d09c5388631c82f50f6a1edc38f4e1f8f861eca70ec19f03c9386e3d187778f6e1dda703c5671c0d38663128e178cae38563d08e138f861f02708c5ed0bc615c42b58e0f84960752706c6030c4d382e1ff84010035382616182b29c0f067c12181dc9c0b12a4263848b87ee122a701c45f08c22462700c94308ba247a1cbc357072d) (ReplayFast.packedGroup 6 0x212e0ae8489169a05f459d82c5075e020a34cc15d011618d42f585df1d7e05d40bb884b1e161a6475682a51fa62cec5a68adf200e40245998f6703da07bc00a8139027a3c5c1798ff3166a3fbc7ec878d143e1a7402f4f17a00e3f4c0c28fa70da63f443c68a530d3a3aa402f8a1e9d5b023404586350c663ab48008ead1f2e1a64785817502ba3d945ad8ae3013a404404186a7201a1e7c0008f16a0233e5c046808b0c6608e45ba85c10ace11145b1500d9f2e2b8c04e900c9ecb3ff434c8f0b02ea057480880011eca405e07a82311e2140562228ba0a02708c41138b76a02305747fe900d201f078c041500d8d461ebc7f3c68b00953ab67cb86991e1605dc0ba815d010a022c31a8bab15fe2db404e82311d5a020c35186a70f5e1e7c34b86cd0d723f9c07a82f105e602c400080b3170204e45368267027a3aa40f7805f14753ab60bb863520162f4c7258bc507822f7a34ccf0b109605dc0ba815d011a18d413a8699169a2eac57f8f97013a2db41188ead1656008c0c98f0500961a2c3d7866b20162f4c1dd830d01e20032805c08d011618cc1e383cb178a2fc4582c5670b811a66425817502ba022c31a8b051fa62cec56f8f47200e40245998f6703da07bc00a8139027a402c3d8869900be287c7ec8b3505e608ac75c500b8d4a1b3c04182c90309402642590071e8e05d459d8fd302ba08c404186a30f5e1a2c5a7804d07262d12803c01f0042287c7548a52a00b0094801c38d00993d1e31a8f46960b023404586350c662c14800c3c907a20f3475885c10ace0edc5dd4fff84722dd27fec09d1ff7028457b4b1d85e60962582c2751e16022c5828ffb1d4618d45908e4b088a2c727fdcb051f2e09d40ba815d011a022c31a81d500320eec5798ba31ff62d92582cf9704ea05d40ae8b050b1e2d6c57182391d5a2c367828b0c9d5b022c7514b0584ea3c2c0458b051ffa111475685671d462c72756c27501163ab27fec08d011618cc0ee85c1032e2cc2582cf971e1605d40ae808d011618cc58285c11f2e11142b38ba115e23fec5b14b05975e2c145ba8ffb84623c127fcc37506b53c2e75f817715463fa40ba8a8d109629fc7cb8a83046229e404e815d01061aac3b6878f0d4e1e7c39986a30f5e1a2c046808b0c6a3c2c554858f152e0eec00c8f230a96075a785c08d011618cc2e085670a962a4c55383811e153f9627b83ec9e47194c2d9484b82ee05d475f815d1fca212c53c8a8d1546027411a8fe901061a9c3cf86e31203022c75e81c71e462a0a425c0491096240404e8f3d15c924067f2815d12023fde11a8a4a9d9b022c75e81c71e462b8a525cf150eda1b9c0e3800700063b32425cfe502ee05740458901046a292c4258f150eda1b9c75e81c71feb3c8c5b64f158d261af478a4a4b920208d47f2815d0116027404a8a171d523f645258ae301663be475e4feb87a23ac2425cfe51d7e05d42f585df03860a94319884b099e2152787cf0f0399212e7f28ebf02ea17ac2ef81c3054a18d442549019fca3afc0ba85eb0bbe070c152817702ba18d43198f6515da2eac04e804b0d161a3c34887af0f3e1e3435a86d11fde03d448080b109963faa7f9c6350c660b1c4804ff195e6392c5784fef8da61aec0ae863501ea02c42638feb827204f40c34adb95c63f2c56d4fe782ba18d407a818501623f9a7f2cfe502ea3afc53c8a8d013a08d47f58fe31d7e29e40ba8a8d05e605dc5518fe902ba3fb604186a30f5e1bc412c4feb9d7e3fac507801f02ee2a8c7f48175151a08d453c809d02ba022c04186a30f5e1b3434b80850c6a3fb409c813d030a017c17881ef04cd3fb675f8a79017e290c0a380609fd73afc0bb8aa31fd205d4546823514f202740ae80830d461ebc3458ea9148600840254fe98c6a0f241e68a971c962a4a7f2c175011618d413b8f6515da0274025868b0d1a1ebc3d886a30d323f94114822f16ee2d6c7b38fd903da07bc514801500be3f9e09e81389fcb05d4576809d02ee2eac0ae8635088a2e847258ba30792020a7f1cb7704ee2a127f0c22f032a18cc35486e50106073c2a585ab0b823ac45f84f698c6608fc7b44ee7801a020c773866e961f2c3c7758b549fbf0a1c7c04fdd848217027e5c1991f951cae3cf872a9fb7066410f47398e361ce27ecc20503d13cae79580829faf06640dc4e2581060fb471286a29fab09042e24fd3813a2b7a7e8c0b501662ad475f8a7e9eab18d47aa80f5016204e27e7c15d1db23cea7e6cf9905f1289e09e81411e66289a7e5c20103d53f2612585c69f8f04f40c24fc59e9e061277fc1971dfd3f0e3198829058e1fe252cc0951f85293e00f8021149e282c7998a589f87017c7e0c04d1f7f3d3434d4fbd817203d27ddc4a907ee131c2464fb98c663ede0ba823f05d53ed62db8e949f6718fc31e8635047a099c04280ab026e3ec674580bf02b53ebe16382f49f5b08ec0f64fab8bce175c31d85429f533afc2f585df022a3aac14f47118f6e1c427d3c09d02c2061407a8fa59e261b427d1c63d0c6a18cc7d0c50d09c53e7e3a7871b0d413e7618e83629f3702ac10782669e6702ac1078f329f331e943904f97833e090c0f64f9589de138a7c9c20f00e13e4611e81d49f1f18947c6c6390f461edc3da4eb59d6a01327c5c00f0066056c09c4f898c7e04341824f878c7a)) (q (ReplayFast.packedGroup 6 0x7bc78b8a2894373ff40ae84d309ee2d9c34c808b0c7e18f431a86331fb23f2c0ac881f02823d8c50d4b5f811a022c31a83ad07760064186831f03da2d7c5998ed31ea53d863738179011a18d41db8ecc9da715547fc4ecd8562163c5d146e784a61a6453a86df1546023431a808b0dce2a0c0f6801907762a5c244863d14f22a6c2848ead89ee223a58bcec103911b9e12986df15463fa453f890102ba02340458633045e2c5c55485c10a960724373876d0d56020c0508a9a962f094c756858f152d1b7e129817b14fe05f45468a790bd6177c15286df06aa240411a809d02ba023458b86e70eda1aac04183af1e3e2a5a58bc2350586071a36fc25302f629fc480869914ea05f4546823514f202740ae808d011618d431986df0392152c58b85c1150a2aa42aa8a931c962a5c1e580830d461ebc34b8ecc962f240453c809d02ba2c5c55485ab16792406045818f032a07b454146df84a605ec0be8a8d0d3229d453f8a79013a240411a86df0f5e1bc476982591fc53b4e0bd82530d3229d40be8a8d0dce1db434f8ecd9d9a0ac45414ecd8d3205ec53a8a79013a022c0f48fd903de3c5c5074901846a0574046808b0c6a2404373876d0d56020c1588a8303da00641dd8a97077e2a6a722c2b115c52d2613b8ff6967b08dc04f8fec962f08a4046808b0c6617042a581c91c8a0962513c26103811bde0f68ae284a7094c34c86f71626289c5564b1382fa2bb2513c253144e2bfa536c36506da013a3cbc7b70f2e174a513c2530c6a289c579848910ed289e31a8e4b088a2bc237bc6f704a61a645138aac94a718cc1638854944f09dc11a815d1f7a1aec3c686e51d99288e04186a311bb1ebc2718745109713bc1f646f784a62b7a1aac2c31fe50b3e31a863311ba0b4449f4253859e05f44258253169a02740ae808d0116179c2ef86331d2a17045a7857106aa014c025900506da0e5400e8021167a2d24529868f863a10ac1a443558d1e1e7c3688a230315094e0be835504a6289c36886d30f3e1e3434786e30dee0274046808b00a60db45368b0f170208bc79084450a960da45bc4a6d813a08a412c4a2782ba02740c2813d0316094c0be8699010a289c0a08a2314762cac01e806e944f288c568425386aa027434c815d01163d8c347879f0da21bd40c58185144e2aec114825303de07c40f48ab8944f04f40be813f0282288c5c08a3b14da08a412981ef1ec1288e31a8633098e132c4494355944609d40be809d02ba3e045cd835516263d8c347879f0da2062c27b8b9486ab1a6455f809d02ba02347e58a2716b23b4c117808307923c7c5c842cf9096027434c815d059e0d548008f9515862ddc05c8fbd1f4e1ad409e81410f5e4024514868b009a3ccc0118b169f2b05741678355013a3fda584c261060d0d561678699109602740458ab5167602e47ca8fa71612287a167c699109602740458355156a2cec7ca8a1f059e2c2609e813f14a63d84584900d85622cca584c1ef1fb2082459a8b0904563f46011825300963d3437a42cf9f2a287c34c8ab5109602740ae808b030a1b4c16782b10f1a2ccc37b81e91fb207bc1298b349f2b1a6455a884b013a05740458141030a1b4c158878d16661a740f481ef003e017a1aac699013a0574046808b0c7e18f413b8ac31cee02e47e8813d02ae05647ca818500760c1c36886d31fb21e7c3c68b5b0ce61a3c354822f01064034026800d06da0d5418683631741403604280231f262c5a7e8c2772019212e31982f1109609d41738fd104ee3e5480650198d322b0c05c80ed02fe0274046863d0c6a18cc026868b0f5e19ac006830d0776138c5d1850d06220c5c5cf8ba120230e6c1b1500da0121a64076817f0c6a18cc80884e309de4032808c085003a007c0378a28a01b1a64561809d02ba0134347879f0da240340c34e778116063c0ca8e76a01b021409f814114be3d245144f958c6609d41738277013a057409e8f95030e1b443cf868f200e40265d2836d011a0dec1c38ba11f3a2e7a7cac6990c6609d417380ed02fe18d47ca5007813a014a7f7cf95030d3f461788633109609d417382c316753d2601d806e90970274076869902ba212c5118ab51f7a1ad435d87af0f1a1a2c3548f0b01063d245848f638046012a7a4c09d010a012c00e801f143e3ccc0368b3504123d8a78bc01f1fa13c2e046808b0c6a17ac2f385df0c663d247a38b53169a17040be82a516763fcc1d78b431c9615c2511c09d0d3205748008a2315763c2c5588fcb157208bc5254f0b813a1a640ae808d011618cc0c88a4b1e2a08dc3b68ad70dce3fba511c15d20023c2c04e8fbd0d6a1ebc3458f171446007c0255001813a08a45254f1782ba3ef435d878d0dca1ad43d7868b013a023404586331e2e292c02582370006008c7b28fef83963f4e2a585c09fa3050402f4f6596ea3f2c5984f1782ba3ef435d878d0dca1aa404e808d011618cc0ca822f0106073c2a585c11fc216ac158817d175d212e425863f0c7a1a640ac8f0b82ba3c2c7de86b50f5e1a2c35d878d0dca02740ae808d011618cc525804b045208bc11b800300462c3c0e58fd90a9617045ba4f0b813a1a640ae808b149608a41178abb1fb22ae2756c08d1e3d212e34c813d013a05740468635156a02e47de86bb0d721e343cf86a90d8a04a442583b71685) (q (ReplayFast.packedGroup 6 0x2ebe045808d04a623740be8f6f1f2e05747998fe301052c3609e8b0d2032237449f817d0c6a2ebc80e8e4b1d994086002804c961b4064045808d04a6237449f817d1ede3e5c7998b0ca033022c0468253127e2c14811493f927e3a52800c6a90f1a1dac5ad8ae316da2dd432984d309ee2d9a5d7c2b1175d24fe12988dd20020574046808b127e40643a781790e363dbc356c6ad010540265518489152d3fbe46e8253011a022c31a900902fa3dbc7f790212046392c5828f6b85623daa812caa907962a5a811c17d11ba094c7cb901ea0433e5c5b18b051e653dbe7b7823104662e845828bae9edf3e5c5ad8b63160a3dba7f7c15d010640240918fe30d461ebc366817d02ba18d431982b11fde2bb27f1c6a70f3e1ae435187af0d9a05f41298f9716b63f8c571501f96c640761588ba0a0370db41b14fe98f3e19ca799cf5307962dd2586c2531f2e057404186a70f3e1ae435187af0d9a23745988b5b1ea62b8c5ba8fe91e662c32804d0091d2a406659882530d3205fc77d88dd011a022c5828b8ca013094c46e8f971ff605e41588ffea0030234045863520023fac5e2900b1ced40065828bc507862efa757c6351d5d24fe46e8253011a022c5828bc515e22f2449f8bbe9fff18d45d08bab1c9612245d14ffb9ea612245b648dd91ba3a527fcc2b11fef2a0c7fac44516d9295e571813f14ad3fce04680850c6a0edc0378a31091228ea7f8c2531f2e1a6474ece9d15ad3fb6042806e9fc71a641298f97157205747f14fe984a63e5c57186991572057431f863d144205640a0881f16da3f8e0bd8a831f2b3ef41618184903f18d431986530912207a7b7c2311ffd2aee13a81d491bb023431a88dd078e0f041db8bce91bb0234319808b0b82152c1298f9702ba18d446e8abb16e22f8c118837b01061a9c3cf8733076e0d6c18b8bd6957723740468633011617042a582531f2e18d41c08abb1ede0d6c186831707762bca7b7c15d0e661e7c353808304622b8a55dc08d02ba094c7cb808b0c6617042a588dd07023d8431a8f6f1f2a0fb42778abb0e661e7c35380830462138c5b64abb8c6a18cc1ad831709c62aea7cac8dd0d32094c7cb8b6705622b2a7b7c08d02ba094c7cb808b0c6617042a588dd07023d847f28b67046219d27b0c6350e921d3c3cf871b0e661ab41ad8083061a0c5c11883bb16c93d1e55c8acb04623cd627b8e2491bb23745d6817902fa3c66553844517dd237646e8aed1662094c77d8ae896272c4c57f48dd87020234319808b0b82152c31a8f19098a05f45af8ba51e6a0d6c46e872e9e6b001400590189e332cc41298f1917563bec5cd4f1987020234319808b0b82152c79a8179088a3c6279ac08d0c6a2e9427b83ed0e921e7c399835b061a0c5c7b74f199662094c34c817f1df62a2278bcf4d0e912c163198b049d633c7c5dd4abb811a18d45e98e4b07762f14186831f157539de7258bd296bf2eac0bd8a8c966318ec2e646f78d46020a36fd01304562d6a129c6f715be0274129815d0dbe2d347a380830d461ebc3a28b4f168a24fe27b839307d91bde129808d011618cc49f85c10a961b7c37b8aff013a2cc459ec08d0c66022c2e086350bce177c2b88bdf1c960efc5e94b3182ba020c353879f0dc6022c58b8f211fe92c3e55c8a1f832a2c5a37bc253011a022c319893f0b82152c0ae8635143e1bdc7fd8b1707920f347f846f78116063c0ca86f6943f094c046808b0c6624fc2e0854b02ba18d42f385df013a15c41a98e4b143e063c001819503da3d4c1e48f02943f2c5c1e186e787922f3a129c08b0dce05e436f82530d3218fc31e8a1f046a08a41178f7715da2eac5ad8b771fb205645148509161e2e9250fc08b0dce05e436f86990c7e18f455a8adf16762d34118822b16662cd47ec8159143e14245a28b0f828213dc3ec493f8dce05e449f8a1b943608dc11c8b3a94372d4c11a8bae927f3ff437381790dbe0574045893f175e2fc475880830d461ebc3458a1b16ea07b40cc8f631661286e34c82b115ad24fe7fe86e702f21b7c34c893f169a2eac5688a1b15b70ac45b64ac59e322f4a55dcff9176d286e0ae808d011618d40f68019031e06641dd8b2b17a6008c1e58b170106152c2aa86a3178a1ebc536493f9ffa1b9c0bc815d0c7e18d431983d114360c1c5628abb01061a9c3cf873316be2b6c56f8b3b16862cd4329893e95b72b6c31f8179060e022c31a8633031e064473b81ed161e194c5718b65127f0bcc244893e95b70f440ae80830d4e1e7c371863f02f20c1c58b81c70aaa09d478b865315b62cf4579848906a93c5e2a5808d01162e845ad81ed1da700641b54adb8ca62cf41798adb06a92cf61e886350c6624fc59e8adb89122dea55dc6e702f20f4434c815d15752b16373817914360f4434c815d1ec22aee55a8ac3155a2aec1798b3c94370f447fe869902ba023431a8a1b156a2b6c55c8e9d0106163c72583bb0d4e3cd4563830d063e1e7c56287331ff12b6e34c815d011a022c0f68fd90032063c509801f01062c5c351854b0aaa1ebc5638a6d8d1629b250dc3d11ffa057404186a30f5e1a2c7b08a1b1ec62b6a50dc3d11ffa057404186a70f3e1ccc7b08b5f0d521e343b586a30f5e1a2c34b86e702f2022c7698653143612245b281e91fb207bc78b8a309da7022c5ad81e91fb2) (ReplayFast.packedGroup 6 0x94c31982eb05fe2ce41ee8575047e094c31982eb05fe1aac5cd481f845e3af2355c57507ae08fc129863305d60bfc355822f127a2e4418b881f203924f62a9826103d22dc240fcf09149d1aae1bd82530c6608fc177827501061a8c35387af0f3e1d1439986e30d56406400581ce8d57154c7f28b028aeb1aac5d286ab04a618d43198575077a13b41de86350dce3fac5f883cf079639dc80646e7877a18d47998e4b0dce2f7a2bac81f0d5640cc78486350bce177c319808f07b20f741ea9035207e2d145e785750aaa26dc2c782c71c3224f413081e8903f1aac5a281690d562c945df8a1b17c63f8c15886351c960d4c0b48bdf103e3d4c11d8a6c903f094c40f809104762d9a40fc1210c7e18f4055903b15ee05640a0881e9fc705a4828808297c71aac78482530c6a179c2ef86330aea40345f28555136e0ac43298eb516d92efe129824120862d145b38235032a3f8a592c1690d562efc50d80830d461ebc34582b116ce3f2c7b18b24977f05a435583d707b62f3c5a28bbf062e08d404186a70f3e1ccc7fc835b07022f8a7fcc55317c51aae35582530c6a18cc82084ec9ecb1d141f64a2d8f621d0246ec23b01211aae784863511ba1aac5628a2d17562cec5d0816b1c962e8c7b28a1b01061a8c35287af0f621a2c3a083b3061a406c8104f6584a609048218bad16b60e4c1178f5e958b18d41e183bf158928b635588dd04a628b450d900d0c6a392c0b480832062413c15886a50f621d047848ff91ec9413e1b6830d06c540c681882b10d4a1ec43a08f0904a63ad41d98f52a01b0ac45b18eb58476410a516c2530c6a18cc79982410b82392c2a59043145a40340b48f09046a020c35287b10e823d7c1c983b317ad2d3e04186a30f5e1a2c0278003162d28b60b48005145a2d3c1c98b331d6a08c4041504383d22f361318090945b002c0b48235162d1aae46e86ab17420f6c74a46ab877a2374784863502d228b450d80830d4a1ec43a08bcd1c9641443558ff98c6a18cc7fc83b317a51aae46e8f09145a0ef40b48a1b010641445e686a90f1a1dac827904306da1aac3b6878f0d4e1e7c371830d00160d9c2a581cf05a216ca828c2b11ec9413e0b483bd169a2d4c32984d309ee2b7a821c6a30f5e1d141de83e8a0631a8c3d7868b20412f3678486350c662f145e68ff98ca6224a516c169077a023c1eb83db17762d0411a80830d461a943d787b10d2e1d041d9800505622d8c7ec81e9145a07bc03148dd86a623745d7cf331d29237646e8b3b1d2a0f0478483d717460c5c527901d0aa62eb2527c73114531ec43a083b2922f28a47ec8b5a91bb0dec1e0824f02d2245c50d80830d461a943d787b10d161b0c46e8f090242094c31f863d0bd6177c82180ff053a040c02681570046293a46ec169011e3fe446e8baf03da11140c7903114fd245e0b483c11e1218f431a8509122e020c11a8b4d1d5a2b7a48bc3d706f60f041a98f0904a6012431a85eb0bbe18cc35286a70f621e7c36187331d9a406478c9043209a03fc1d4829d054e258c16389169e333c642a98b4d088a29fa826c5eb0bbe410c07f810b0539410e0b4808f002a02c405e81ed02520ac452b4ecd82d20c5c1588ecc9eb73a54319824d04a60bac31f8f5b06153c2678486350c66094c82184eca0970484319815f1e762bb4824c29505dd411e055903ca08b18d41dd50439e1241061ee8e94a07f0f645df503d847a024281dca351fb22d9a799c5e70bbe18cc7995039870e0f9a582c24b160940de2f385df0c6609042e08f310ae12f2611e893f160a0fb41c98bc89fc718cc7f14f3384823cca81ac3dd17c91fc617987f0a067094c78e50318aaa2c5a70cc23902d2020c353879f0e66094c31a863316ca2ccc8188e1916c540c62aa901d16cd3d9635187af0d163d8c7b2502f84ee292a815d02b177640b61df8bbea0570f1c1e08bce966b08ac11a8b34a0530f742764fd984763f62813cefb17293ce627b8af09643007c0314a6d9f2e07b45a18019031e066411b8b210106008c3518b170f5e152c5368f389e133c2474a502382be2bfa80ec3bf062e40661bd835a9ed70efc7afc0831cfe1a8a5d7cf9703da2d340cc8235175e2caa7aeceb501053c260928123024e3d747848f6b049a3d7c5d54f6b9546094c3198f5f17560bbc175827505e23e9c57f4f098c6a3c247b54fef83e22fa27b5cf6b09123d74093812304a618cc8048ba3049a0bbc175827505e23e9c5794f5d824e04947f78f5f175609347ae8b9a9ebf0ac45b68f97048e40640f68b4d17a6063c0cc82351656008c5ef863301420efc58b80830a961a942e087b107b619bc7af8bc49fdf12247b586351e122e8c1268f5d17213dae244812505623dac7fd8f97048e07b40c78fef2033091c0f680191fe318d41eb83ba9fdf18cc5dd8bcf16860f6c05083c3046a3f8e2e0854b162d3dae1588125079a122431a8f091d9b2d945e78f97048e02847664f338ae21702784c3d7076d3b360f6837b1686066411a8b21175f020c0118eb4961b3d34027493f960a2efa46ecbf1088a2aa2129cffd04a51a660cb820f1e11094e1298699011a022c31a88dd127e2b1c7258b051fe124fe7f788dd04a60574046808b0c6a24fc0be817b1ede406458690231c962ebc76686c30f621a947b580829d9b04a405c82b11519)))) (q (q (ReplayFast.packedGroup 6 0x3f921d8c6a50f621b0c5ad8b6515722d8c5b6848908720d568268b6a84a70ec473b82530c660924177828505d618fc1858f09076239dc129863304920bbc13a82eb05e2391482083548d671e3435943558c6a094c09d80b11db204f475f83551e323e9c0b78afe9e3329e40b28aa296830f7479943559ffa0ec473b82530c66092417782851f2e2d041aa8253076218cc17780491f510d561aa81e315712d061d88e7704a618cc12482ef050a0bac31f8f09061618d4129813b0162005476c813d076218cc12482ef052a391404483bd1dbe020c5a08a789e130ec473b82530c660924177828506aa2afa766cfb91ed20bfc1504e779cee3d6c1d84e7787620d5412985eb0bbe18cc11f82eb05de0bfc7b982a097072d040414b55877a0f1c5828ba096831a9c3cf86b9157603d2554cb411551121e5bd8b550b1e2e0a241c4870906387a1d8c3b116611b7e80986df16a9391631f863d0c6a3c221d8c3b11d292d062c78a8294db2dd42aa8b3287630d54129863f0c7a18d41208f5304820d54129863f0c7a18d45368f3914da094c5a08e451e660ec47988ac49c8b0d541298b05207a395c56382631f650ec6319824114da17042a583b11ffa0d5412985eb0bbe3ccc79890431cae3ac416782a51d7e2ad4587c235161d2d061a983c106f63ccc81983551d623e5c7fe8253207a395c1318fb315a23d1c5564a6d86aa2d045368e4496830d541ee8eb107b60ef47fe824104a618d47668ac704623afc09d8083152602c4353879f0d7203d478f8277168129b61aa83dd07ae39dc78c8f9706aa0f7475883bd1ffa0904129863514da3afc09d801503ae152c2ba82311fed29b678c8f9706aa0f7475883bd1ffa2ae41188a6c9e330d541ee83d71cee0d541ee8eb1077a090412986351ec23afc09d801503da3c641188f6f846a2cca78ccffd1e3215d27b0c35507ba3ac41de8ffd156a08d42ba855315a90ec6120835504a618fc31e863507623d4e5618ed9027602fc77d83551eee0f741ed8b03a02a2eaa1d8cffd04820d54129863f0c7a18d41d88b031e732b2c784ced9027602fc77dcf3901212c0e7fe83b106aa094c31f863d0c6a3c245818b05158e3b6409d903d017e3ce2581c6351ffa0ec47998e4b1e123bec118835504a640dc7588ac501061a8c3d7874516062f5c1c98f5e96073ff471683e907262fbc27b8b029e133ff41d88efb04620d541e090331d6229b21d8c35507ba3ac41ed83bd1df608c404186a70f3e1ae41d88f091e3f0d541298635158e3afc09d8a93002a02c407a8f0f84ea3e421d8cefb04620d541ee8eb1077a020c35287b10cde0f6c1eb8f0f06aa094c31a8ac716822eec09d8195076202c405f800d0042298a73bcac917a63afc73b4efb84820d54129863f0c7a18d477d8f9715723b6409d80bf1e3e40f479cc0ab02b53c7e1aa8ab91d7e2a0c1ee83db16da11147664f1d9dd21a2a77dcf1d04820d541298efb1e660d4c8218f5316ce2ccc5b883bf046a0e4c7988eb11ebd3bee78e824106aa0f741ed8efb1d9a3ac411a8f0e9e3b0254050903a9e1f0ef41aa8f0994da39165658e451d7e111454d4ecd86aa094c31a8ac71d9a2d8a77dc35504a618d455a8b331d9b3c6c09d4eb182da05c45518ebf15a129b61bd8f5e8aeb19f480e43558aea027404f8ae506aa15d404e8a6c86ab15d40508095013e2df45d282b120750b3e1aa82ce8aeb15d45984a299702111454246ab81060c5c51445758aea08f435583bd1d5e3b3475783bd078e3c7c5e74eaf877a0f041e283bf1d5e2c147584ecd927e3a525e4c2b116cd1aae3558575204e2f22722c3dd17bd2f263558ba505621aac2ba8f9716cd28a651486a48d5715d411e82530d5605a482546ab979215d41298633047a0bac3558e5697931aac2ba82531c8a2f2477d8bab1e622e825e4c6ab0aea08f47228f6f01061a8c3d787451d2a1aac2ba8b051e722f22722c6ab1c8a3b3277dcf9704a618d431984ed15b53b362ba8f9720662b6c5d54e459c8a3a5275ec2b109ee2b8a722c37b0aea3e5c7848e4515da0b4e26282d31e6939162ba823d0d5618cc2e0854b1f2e0dec72286e79ec23f92355c5750d563bec3738e9507b62e323a0cfa503151b9e74a86ab0aea3bec1ee8b9b0d5615d41298633047a0bbc14a82c120963e5c373900f07ae1aac2ba82530c6608f417782950e8239de2228a968e831a943d887411e122f8a70cc26100e11aae3558e9497e32db41ec8b6297c70c5c1d946ab8aea3e5c1ee83db164a1aac80f4b2582d205ac5d542d38c7a13dc28482d28d571aac2ba8f9716b20ac45c346ab87ae0f742ba823d1f2e1aac04185b703b60a2459286e704622efe2228a8c8dcf111454146ab8dce15d411e86ab0a96076c1448aff088a29e2373c5751f2e3c2431e85090dce020c16984f7164b2eac1188b6c85a718d431989b103c60b4c5ad46e78aea0dec11e86a30d4e1ebc3cf87450d721aac2a581db04ea0a247f28fbd15451aae353879f0e66407480c8ecd174515d61298575077a1aac74a8f331e621b9a355c3bd07823c7456245758d5615d411f82530c66395c1754a6d84a618cc11f82eb05fe2ba2355ce9504a618cc2ba823f05d60bfc3558b94949f3c3c04146ab8aea0f7449e83db047e094c31982eb05fe1aac5c6493d82d6408a355c575047e) (ReplayFast.packedGroup 6 0x2b1c35180010f5e29b43a283e914692b0e39785df02262b0c564ce61055d290e1d78a170c7e18f40ad8fcf14862b1e04186a30d4e1ebc3cf87450d720fa407a82771689290e31f863d02b63f3c54d8a0f14f2290c052802714d92b0e01b8e270bae179c31d8f7d011a3ccc1ce82610a8206ea371cebf16ca2ccc5718f5715062d9c13b83bf014a020c353879f0d721b8c07a86330162001c74581cf011a3f4a397cebf04a6276c4f989d3139608d40b1827709a6281c1e5858f13be3d9c7e58fd903de275c4e18097005229b2269c253048227dc26983bf01061a9c3cf86e30e5e073c0c7819503da277a397c24104a618cc2a585c107b6280c2a989f085a71cbc56482d31f2e3a7456b8ac7062e0f1c1258ac3157208c45658ad506f22ab43198163014a020c35186a70f5e1e7c3a2873306b6152c2e083dd1fca2b425a6c39f0ad52cf600c834e964b065c0df4b0f81f2033a0dec19703792c161df83cb17c92a36042808909d9288e31a863308f2138a397cb311d2a2a34169823d0c660f7456b85c10a96288c5d18b55174a1a945d0872f1759288e1698633151a2b5c7cb863502d22c145b28bcf0d862eec5eb823107820de45114b0585a608f43198a8d07ba17042a58ad705622b6c7cb8ae316ce2dc45b180a50e5f0de418b835b1cfe1cba50bcae515ee026c50b4ae5814a025c51a4adb878e40b255ac25313be134c4fb89f1140608c41df831706f23c9a546c2d3156a3a545d5825313d22b5c5d0844508722a340848ba8956b0b4c7cb8ab505622d9255acab505a52b5e1ed8b04956b3e5c5e4863d0a123e5c31a8ab509123af44474ab59f2e2b6a558c03700b50b4e1698b3094a7041c1524a21877e3d121aac3bf0106029c0528ae485a70d54045815d05a62b0c5648ab5046a288474e8ad71f963f640f483cb1562284c0f7802914da025c5564a21956a08d4564815d011a022c31985c11596152c1df8a211fb207b4509818f076128865648acb077e022c04686330b82152c55a815d161e029455643b181362c5a169c3b10c66094c4f4863d0c6a0b4c5f78b8685a70b4c5ba491780663fb2169c3b117462e941df8355175a2ebc1a9863f0c7a03b40bd8b5f15da1a947ff82d303be3f6448b815902821f52169c25313d2057404282d306da0e1474d8b9e8ca3025c79743b19d2a2ebc1aa815d011a022c2f585df0c6617042a583b116862f5c11a8651054a2a5c05c82771442065477c81ce94432d940f4826111ff294c4224651979e0d4c0ae808d02f62bcc3618bd3158a020c35187af0e8a3f941b683851f3a2ec21d8c3550c66022c129863f0c7a18d42f585df11fe0a945108fd903d2098416783b102b2194459289db17de2ce2592c27714f2283c0a082c30fa1194616781230ca10ec6244808b011a18cc2e0854b02ba28ec1d88b3d169a2f7c11a809b149d28862f585df11fe0a941aa8b2514420ac45db4bef82263e825dbc08504a618f431a863313be00cc271805b165711e42864a218c7e18f40ac82b115c62ccc5108a83028209dc3f44b2596ea23fe1aa808b175e021431f863d0bae17ac2f385df0c7605ec47f8fcb1fb207a40f6854302b209840088b25020e016c14e8101073a0b3c52384891f862fbc5958535176d2c9612989db138627fc4e984d313ae08d41e48b2491ff0d540bd8baf06a62fc4158863d0a1218d43198b6715c63fec5b684f711fe0b444d84bf181f60d525e2c63d0a1218d45b38ae31ff63ab45b64baf975e0d525dfc10d02ad2ebe0468bae96eb05fc1aa4b2580523cba1aac3551d29194631987ef058e1f9a1aac355047607b41298eb507ba0f6c3288ad1158e273c5ba844514e919461aa8eb507b60f7411d81ed04a619444f48bab17422dd45df46518ca20d5411d81e903de07b47ec8fcb168240ac5928b75178a2a5c5dd844517a52f165a085df0bd60a947ec823b03da063c0f481ef1f962fc405c8bc5091209841674bc597be2f145958a3b062e00a404d8063001a3fa434d4bf18c6a18cc804898105a223b25bac0150bd6177c083829d01fd2c9612989db13ee275c4e182350052026c536cf2b00c50d561aa8e950ca329b456186511d6129b659286519e622d021d8c489201209dc5a643559d2a0d5412982410762273c0568b5b14ea2d04563844515a1120e328848287630d541d88b7507b629b25bacb4105622e845df8baa8763090412989df015a0ec45adc3db01210ec65418b411fea2d8a1aace95048239141298355139e2b2c55680ad1e110d561aa83b114db090412982b113d21dae056809087630d5472283b105621a92361cbcf014a2bca352cba5014a2bb2269c25313a602944fb435596ca3c645ba83cb04a6277c0568ab91c8a18fc31e8ae306aa134c0418097144200cc340c68100dd134e31a863309da2dd41e58b6d091240021aacae316ca2dd41e58e4506aa020c0528b6686ab2dd41e5825313be1a9c3cf873306aa2fc418b8a6d16ce0d6c1bb810916d50d56354878d0ed61a943d886c315c60f2c5ad86530912134c27a83549e332d9c120825313be02b47228ae31e1302941d880909c8b3914118822f167539167b78b5a87630f6c1ee83bd01061a8c3d78745076239145658aad15a213dc1f54e7789122e6a722c3bd07b6020c35187af0e8a0f741588ba515da2eac5d08bad06f2)) (q (ReplayFast.packedGroup 6 0x134c50342d3859e08fc31982ff05d605f40468fdf1e7629fc53c890115460f2416982cf1fbe08fc31982ff05d605f453a900914f218fc31e86351fb205645078141100d0b4e3198a83155208bc2e08a9b0a96029476081ce859f120c5c882d307ca120c2f585df1d7e0a7c31f8303170e1d041678f970dbd0b3e16983e5090622ac51185eb0bbe3afc14f863f060618f431a863b059e0ebc3a08f97090e3a2c09c808b010a05dc0ea8197043601c40ad810f0d460d54574448794463afc2f385df002a02fc0ea81d90232021c1258b4d00b5120e169812104a6175c2418f7713d2044c5d486e305a604847bb8aed07ca2ddc5d181611f2e1b7c3158ed889070b4c129848313e6044c5e88ebf152e10f47d18bd289070f942eb8f970dbe18fc18382d30906043408986a3090e022c0bb86a706aa2bec21e8afe86ab05b435280a305e60d52353c3c920150d5631a8355027204f476e46a596fe10f45c04355802a02c40ea827506aa03d2243c2d307ca18fc1838f970dbe120c351863d1db2056c05486a5090e1a9a1aac6bb0f1a1aa41aa46a795f610f47d18afe8d4b0ef4048824b1609121e1698ed9027a0f9431f83071f2e1b7c24186a302da121c05182f31db9121e169863f0c7a3b640ad80a907ca3e5c75f848704962b5c0488b7907ba28a2351c3e51f2e1b7c1698ebf0d860f1c8128ad71525120e75f825313c23cf44e589d302da0bcc24189c701661a940bb89ff0792020c35186a70f5e1e7c36686b9031603d413a84c7059d1a9612986350c663b6409e81850da61e343548083077a0f2427689fe8907094c4ef89e10c7e18d4319863b1d5202fc4e1821f1d1607cc4588177116a16242c8848313fd175e1f282d30242094c2eb8f7713d22e8c5bb811317521a9476c86e382ee10f45d546a597522bb459d822902c218ae09e8ba50146288427e8ee30d45175e1698ebf07ca094c2eb89f316862dec7ac8af3152e043413b80a305e629942f481130d6a2f443d786cd031613f45e745d785a60f9475f85eb0bbe0a9431f83070d4a044c2eb862a86ab0d540418b7d01462bda361cebf14f22a140b180a305e6020c35187af0d9a062c0c28a9f09ea04f455181771db11a9616783af166a3afc129863513b6278479e89cb13a609dc0b682f301061a8c35387af0f3e1b3435c85e9138e02fc7e381388bd302cc07a43e58dc60b4c1f28ba3170e04847bb825313d2288c056810d14be02cc0898ba900b60db45768161174a1a941df84fd0bd23e4400a8e951d162b5c0bb8b028bd309d407a86b50f5e3d921f2c6e3047a3e5c1698ebf0c7e17ac2ef863b07ca0c1414f8fb31f063e440ed822111fe004400a854b1d5202ac02d8e8b02320db4046815d02ee0e7c5c882cf075e2ba45ca8b8d1736029437343e585a61b8c1f28f91002a3a2c47f8011010a044c08680191f063a5431e85e90bae10c402d85e70c762b5c1d18543069d0f963718f9705a63afc13a88ff021a0f947ac8b65152e299411880b301ea1aec3c686a91d7e3d643618bcf1d5e020a1f2c63b0b8a23fc1698a230dc602b4089863d0a1a0a9c086805b06da09d409086350c662b5c1d184e31d620f9431a863305a63afc47f86e30226138c7cb823115062dac21e8b6c87cb18d4319863d0a1a3afc2f48ad709c62b6c11e85d70862179c31d8a1b1f36150c51a808d0b82152c4f2834f061a1ccc3cf86a70e92020c49f8afb15ee2bfc27983e4927f18d431984e3014a24fc2228bde8e671ccc35c835b01ea02cc5314a358c6a04ec518c017069d286e75f863f0c7a056c50b89e51e223d524f2c6350c6618f428684e3153e2a8c21c8a9291ff1b8c169825313e623fc50382531f2e163c4ef48ff84a6274c0b1823d1f2e18d43198ad7156a152c2e081d7011a005409d48ab84a62792371c2d30dc62e8c12989e90c7e18f431a88ab1fb208ec0f680150272056c0868b869157094c4f48a23015a016c1b68aed02423ddc0b08e45174a1a941df80830d461ebc3a28b87077e094c4f4811317521cbe27e83e68dc70b4c75f85eb0bbe0a94397863f0c7a18d43718fd9047622aa371c2d31d7e17ac2ef82a50dc6286c31f8a31060a23fa511c035144523fe75f88ff1721288e31f863d0c6a3e2a47fcaa9144623fa518c72f022604342ef8a31159202b45534a318c7e18f40ad8ed902ee057475f863f0c7a18d43198a1702b604e40588a3516862bcc5ec8a9714ca2f4c51882770ca6051c3f74a3595522c1404186a70f3e1ae407a8a2384ee2ccc2c78b528dc709041698ebf0bd6177c152872f0c7e18f431a86e31fb222ae0f680150272056c7c4810d0e8322ac54446e384820b4c75f85eb0bbe0a9439780ad024218fc31d8e450dc628d43a0830504ce088475480330232016c511839f1d623ccc1de8a43115723fc13b8b388e831cbc2eb85df02261d04315c62b055d1d063978113021a3afc17888ab16863d6457986c3152e2f3c5328bd104ee02cc27e874101e922ae39780ad11562a9e0198e18948729fc54d8a79154e2a4c0ca80a50aa62c5a455c63d0e5e043405682410dc63afc31f86350c7608840ad8139001e02c402d836d03c218d43198a4311a20b444554a3585a63afc2f585df054a1cbc05682411c8a18fc01b8e2706da2b0c18282671f3607bc5c88a17059e0ebc544816d0106) (q (ReplayFast.packedGroup 6 0x2cce18b838115ed2c760138097162617a478386969627051c02f4b058bee06fa581c025013e400a57fc4bf02b52bee012837515ef0d6c78e804c95e705cc062813295e311e42854aed80be290c0c34ae982da09dc07a4ae5813600ac0314ae3826604dc066849c95bf00fc0384adb8b86193256bc48109c92b5600b80c101860dac2aec55d0ac617ca565c6490b892b26260864c86530ca419385f2958f1b7433d44d384ee134c76781c6958b09dc0598ef9103d2b0e3de8348957f16ec33046c78d8e1a740304ab983223d8c76481c6956b0f0c37b4a85803e2a12556c17901212aa617f8266954f0c043264aa3803e0e1c53a4a9f87222a6e0268a898d2a1d3c1f64a8582820182541c03b00e129fe17f82e494f309041334a75941e0132532c0ab007a3e4a531c17d144d297e05e80fe94af01141a44a47830e0184521cf370d9d28ee00f81410c5528d60e4800b06b528a61ec836a944f09347184a2387b20da2510cf4f030d286e18e8a1387b20d8a507c68d1e6e0182503c74f07dd280e73482b28d1f010c34749ff84de1bfc38f82f493f713f40c349f7863a0d224f9c019069527c62fa864c93db19242e649e99c8e07224f2c6f71dc1278620a80da938f271c17249df81b6276e359867693af0c741b549d38df209624e7c3db063a0d924e5c67f0df9271e126866093870c3c1ad421d806601ba10cc21d0c92086249fc65f09d524f632f824d05d9245e22589018ec21da247fc0b902be1a6c34e8f130da603d40c2827505e20b92468c05f0d363d3402547c3863a0d323dfc72505ed1ef619183210be51eee02587b99d9622c210bc03d042e01c23dbc3c507d11b963da877109fd0a8e40f86e51c7622c214dc29b0bca0a8a3d8c3d11e451ebe0218e2a8aeb0f1c2ba47a782c23c123cfc0a120711e761e18fe48f3308ac58e47939c0638022f4c1610bd11e461e0901889cf094c273478f808206e23c6c3911c7d1e263d387988ebf1e9c3af470b8f4e1c2a3bcc7a70ef11dfe3db879c8ce71e7c33947738f3e1dfa358c79f0d611bde3d786f68cd71ebc335473f8f5e1e22393c7af0e7d1c9639387248e2f1c9c38b47058e4e1c12377c7270ddd1b2e39386ca8ee31dcc3b847618ee61d823abc7730ead1cf63b9873c8f0f1e4c3c3477d8f261df239dc7930e751dee3c9877a8cff1f0c33f47838f861e0a38dc71b0f211d3e38d874e8e5b1c6c396476d8eda1e3a3c0c76d0f011b763b686dc8da71e34369466f8f6219ba394c7b10e511b663d886d88c731efc31c47b58f7a18e23cec7b50c711e6e3dd86388f2b1ee431c45d38f3a174a3b4c79b0ba519fe3ca85d2896b1da425a400d8cfe003233dc67b001919de33b800c8ce719cc006466f8cde0032335c66b001918ae04e862a919b09140f648b181723bda40dc4c11cd91c36319870c8a8717dc2a146698c6619a2333c6330ccd198e31986628cc318cc33046658c661992218c5f90861127e31a849e894318d425044a38c6a128a24ec635093915062fb85408a9317dc2a445458bee15122a3c5f70a8d10de2fc8436886717e4219442f8bf210ba21ac5f9086918b62fa862c8c5f17d431744a58c6a1292041c3ad01051f961e08ac48e83094c7a547338c26398238cc3251c691bb601b8e268dcf094c4ff46e384a627ea36fc25313ed1b0e12989f28d83094c4f846bb84a627b235cc25313c11ad612989de8d53094c4ed46a784a6275a352c25313951a8e12989c28d03094c4f4467184a6280a315cfc50095175e0f781b882ab1e4c376415382aa192c0a944d382d209dc7de448785e6095a241c1ef00e10f963a283ea875f08ac12b42d39e2a1db438c4083859e17ac2ef80831d7e3b32041c2cf0c66020c1738a27059e020c7c088ab05a600cc167863305ce3a9c70c42d3859e020c7c08abf010618fc31e82cf02b20b4c7c0823f0c660bbc0be82e70c6a2d642848261075e07843f243af875e2bfc0a08a3a875f18d431981e111a2132c46642d3859e08fc31982ef02fa3e0473b4083859e08fc2f585df0c66020c150817905d6289c1698083075e177c2f582a1015a00cc31f863d0d010ebe16785df0bd6020c1508179075e3cc45a08e94875f18fc31e815905a6177c2f5808305420ebc5568ad11596142427b88090202291a1d7c2cf127a0b4c05685df0bd6020c1508179047e02441de83af15be2bfc571822f09123a541ed8a170d562bc21d7c93d059e177c2f58083054205e411f82d3015a2d6450b8101148e078c76f42d39156020e13a82d3059e08fc31982ff05d605f47ef8f3b058218fc31e80831f963f640e08fad02b207bc00883af021a3d5452386b50d721ebc3cf86970d8a0f945568eef16250f960f7848307ca284a241c0b902523fcc1f2c09700c90ebe12989cf13a6139c4eb89c3017200a40a0809700be04a434b83558f5e1b02041c08303c60b3c11f863305fe0bac0be808d15723a5479983531789020e167823f0c660bfc1758fdf1e760d54169817d05820ebc1f28a1701062ab4589810d01720f242448a470ce10f96167823f0c660bfc175863f0c7a2efc48b4083811a3cec31f863d02b22b940868f55148e1ad435d87af0f1a1b343548fe1030a3c2c04143af8c7e18f431a8ab915c62db42448113021a141c5b5815714ae13d440d435584a6276c4ef822f0b1e) (ReplayFast.packedGroup 6 0x422e2d1826686a312fc1a85089a11224c422d8942a113115c22f8936a10f0aec1825085847a075a841c205007e01b27fbc5551fed420625583f5083141fe25583f520dd41f632a8e150c4d291e0138a469ff706447fd507b8d0618a283cc18720a7414c36a50779d8a072283ac49b026941ce0dc8546a0e323341834b41812e2d0282fc5b305fe417a837c753083131be0a3813f18dd41b62f18e60a0d7178c2f882a4a0d31b8c3264db5915619326c0cdc11b6a163c6c05067a0ce0e1c1c68df0a0cf37641c98ddca0cb0b1c820506387e618045c6c44b0ec22e32830c147012e018282fc64f05d941765d88348a0b7009c0a280da8d8b1ac43624a47828e291a82cc5ed08691cf6311873d0731302e1148c0aa0670de48194c0b845e302a510ca210095415e0fb8062a0ab16847be50538e9e0faa828c1e11c11413e3828272a09b1804313504b898a141a81cd0391bb60e546ee5039871640e2824c37507020dfc6f3504386fe0e041bd8df89e4308bc79050418f823dfa653cca704e130560888c1487cb1bdc1f24fef9fde1ad281fc0830d8540ee5108f62a0730e1c6f75037a06e0e441c98df2a06f37bc1ca8df0a06b1e8c3a9841ea0670dcc61050318a26166c29c4d038a3a150a39ec73d0f5515ce37f82728adf15cc2f0856e98f7058461d4c6b98d6340c0a28c7a98d7051c09f8c6aa05b3c1c07a4bcf8bee2f3a741c5fd0ca92ffe1638e8297f70ff425c811108690b1616282b297f33d1c3144bf797ea2fec5f9814117f12fd65fa8bf7028a2ffa5fac147027e2fd26d2cda5181d40ae257850095ef002c0018af6a04f099c2e650258b421502811c025009a0cd4394868ca0430ae4130830a9b4b0dec1c38da485531854154862ca03f1694326501987e6106257dc30f15f540564e5826ea0273ce4137501185820a92807c729066540363088e60a0170bd4804c7250f95400e32684c10691400627286649fff12ec3264ffd8a3a15c2480c60b120239ea68bc6451a2d3fee1148b168cdb19b40e44e7382ce05a47394ff983223fde11b81c8961b2c343a44ff58026006470584329fe70f6c1b24207833e081c7294fed849241227f5c31f07753fa605a814502513f9630c86629fc7126409d4fe19d1207527efc16f1ef13f6618f804300353f4e24d8e4a9f9f08bc0e74fc780860d2c1a7842b07513f1606480fe9f8702a402d4fbf96da18a27dec3d7065a0ed23c1c7830df93ee637e87050cfe1eb429586229f6716d47d4c6170cc13e9e1ff834a9f4b0cc47d1c5130a6d17462e88f2a9f4312fc2844f938c320b6c3324f8b8bfa188a700c4af1c013e26324864702b22a0e54181569efb14742a04bc98a8615040228bc89eef0cec1a1801a9463003c5184f7388de2ec203ac03f00e93dbe6b18d6d0b1e35da7b4c4750c5d3d8623484b116a93d6e30685191c3d1c3630b870c9eb318443164a3b82be28ea7abc6130c593ac675885009eab1da43ab84189ea713943334f4b8b4e0b043314ca5996a32940a08c489e8f1e8c7a2c6ff04e13cee235842e9e731dec3814f339cb209ba798ccb10282310271bce3704dd3cbe76787a2993b144c29c4c9b993630ec0a08c9c9e57106c1388f1f8e0a1d6262eccd3028e317268bcb05044134462ce81e1056e165438ac7870e291e6e3cd877b0a6d2cce1e38b3296cb2d942ca4c779a2e3442633cc7718cd32de3018f2a98ef3c7c65b814518ed319e6338cfe994f1c146534f2b84f63c9e31386870f593c8e00f804d1f7e2c82636c147027e31b25c0cb810f292efe5df8418994f1eb43124c67994e051c6334f1f827e05046254c7f828a31fa68bcc8b028234ba662ccc51a2e05146464f1d8486067c0eb4f199d9603d2788c23d1e093c2e2ce81e10f663d0415941a5834a069c2f94f09844e3de2782c19703ad3be60c8866a9def0f2437b4eef846a05c47944ee382ea04ca770c3db06d13b7e11d81e69dbb08045ac4ed9991e009c6634ecf8dfe09ba3e0c7c10f413b3670d86249d93144c29d4ec19f1a383275fc01f00c13af611f82669d6b3c5c1f44eb18ee21ed24f0c02f13c13abe12280909d5b09240ea4ea9816602e461e4e9d819604ea745c045003539fe2918e778c3617ca736c3cf0a9e0d6a727c08f0112075c008805a9c8f05cc06280fe9c8b05d412282e4842b085471fc0ab00e138d672c87209c630b447068e150cb138ae1f98457083538061f98e009c4f132c7b685011c331dc43e44e0188ae3db420d87550f8d2fc625e864c97df12f42174be58c2a18b25efc0bf02652f662f6854097af0ff42174bd38b4217325e7c5a10c992f362fa8351857a168c3264347868e004c1a84bc9863e0d225e2c7590e0a09ba5dfc7570f692ede2548500976312e41fe8430891f133c2474baf87fa10d25d6c33f086d2eae166827a975317b42a18541008a0c841a44ba58e2639641384ba388b62e6c20d4ba1865e10ba5cfc33f1c9d2e6e3ab8b8d8f56189a5c0c75508352dfe2fe862696fb1e8c3134b7b8a42147c00d4b7987fa12725bbc5e309392dd612d8bcc96e316f40484b6d9f320bda5b5c0e508612d9e22d8b5496cb1e1c3cd4b639f1a188a5afc2610b912d660cc81e696ab3e343134b538f4a189a5a6c3cb0ded2d1600781b896870c748084b41830a290c02f4b3b807e01ba59ac041037d))))) (q (q (q (ReplayFast.packedGroup 6 0x47462dd85c4a39f14742a251cd8c022d9a8e5c4c50cc945962d08d02a2b7456c8b251c9865e471e2d085489153167445451c58b3a22ea8e1c01100320d2283fd07f238539de2fb851d1ced470e2ce88bca383167445f51bf911215ec43351bd8a4206e28dcc9a108d225728dbc93108d224524acc95908ae117c8db499f9bf2350c27b8dfe92b3256422d91b892b3267c2308958a3770d8c2b751b988b225928dbc45d12b546d62fe86030bfe243a699cd331ba213f469b4d3389ea13cc6994d359a6a373c27b8dd4a367036c3578186a3630c7c1da48c78b3a231a8d7c59d118946b626080e508e610da8cec3f1233946ae2d089f0a353178c2108e60a017402c32b51a787e210ba8d2c4cf1d05468e2b8856d23430f6c1b1519fa1f20b34805519da1f610d26afc19d0371337666e84451abd466e18f83b8a3333cbc7bf519788ea46561568630a317167c8c55193859a3db28c8c1b11075463e11e85c6a31b25fc2548986a31706c471b51898c3614942f950a78982429a8c3c989095226028c2c6470b89460e49384a9124946062be8856907306c441c4f9983063e621bec38f07120df46ec517f9c36188a8bec4b907fa10bc5d8917b863e010c1a551798bfa45de2ff8992a29714648a54f399e723b228a7c08f229d45d640784b1130d45ce0518ffaa2e3260c258880aa2df249c25887f2a127186c84950738b4241ca8b6c5a10b8945968b2896ca2d7166c4b84b5f8b462d7a8b4c5c522cf422c2e54ecd8b363b347d15165895225ba418c1b11061458e2d185c4a2c312ac4bd4e399c723e8a8afd11b0ca914ae2958e1ea2bb1e5c5be515b895612bc4bc49b1895612bc4d851598baa17642b55157888a315a8aac47d0c61454e0088f90a2a3132c32a514f8112453613385caa2970d5c2bd846122951fb625787eca297189c3d4877d0aad1836306867ea1a714642d490d2a293093c2e6514788be267279ccf3904e53f567ea85cc9fbb3f742e64e498ee21d843ab860707e6132c72451458356150a795c3f31e55450e1558be4a283144c304826f0e061bf43bd867f08163b2289fcf2f1c1944f631387a30eee1bfc764841704e544ee308866088ef11dc73051398b4e44de12785caa26b06c4137504fa09e18e2899cd030ade172c81b8f82a26344ac1da512f8b362302839c019002641ca895c08f011244aa460c59d118144b60f3823b218144ae13390daa0e70cb418f9072a253119406b90eaa24f448c4029125896225ba891c4af09662022890c24f0435447e2cd8928a1d71744875511d8b36260a88dc5a70b8944662cd880aa22f0ed41eb85c4a22b06ac1375113a1b60ed2888c6190cc9443e23289829d63132c758510d864a442e1e983b4a2130e8c01c83a88f7f1efc3e551078b361dfa882ce390a71440e2bd889c8ae715cc3135101811a0bb25a9c5fd16a52e8622a8ba096db0b0c5b650ff82460ada85cc601217143f60ba82eaa1f703441384fcd9f9a189a87cc609059a195a87bc5190bfe1e5c8734e8184e23a047bf50f5865a0c7c2a041a7834e06642a147a58f4a1f1a879c9cb04e143c67358656a1df0cbc2a050ed82e6031409a50eb9e8e189a874cf2f0c51439e3d18624a1cb1e8c31450e38a3a438a0a4c18302914316862841aa1c7184c2b545738ae61e8a724c41908960dbc27f478d9c921e327ccc2f91f3218925d1c3f3174543862cd8940a1bf004c0df50dd8baa193286dc3d70b914366241811ca1af097c1114e69856e39a413750d58f82189a869c3570aad434606b8e2a9747035c3008ba28e43180422f8b530e412db65b68e0ca19f06dc2a347a58f4a3dfa866c77f0f463dfa865c2c71e85432608c83a10229431e06b841f218b3c7c13950c380b60452860c2470b8d42fe05f80ea97db2c045f684f717c142f62fe8b549f1b3e3431450bb855e2e5a85cc45f16a9288604e8a209c6318247184aed812e2bb284bc0a1212d291e04b8a469a2f190468b505b813a061a562c16d1589134e11a84d295ab0f6c56a4575814215d2683c6011a0d415e05a905aa09300a482b5033870240ca81cd04920713e962cd8fa4a16f026c0304b13804e2c4a247c3f7091d2a8e04d8aa28f3b02943ce479981461e6252cc01f14b13cee25e8f3a87670efc1d950b582ee41d2841c0ab2105418601390609d93166c7644fed82f23fb273ac2cd1ce924f60be893c9c5712bc7154b21812a2c82859c6350272005c09b808d077605d41674fe382ee3f8a7e1c0331f8542c62aa8256a15f2c343ce50ad87ba091c04850ab87b22d0a854c3fd214f039421a41fd836207f2852c2db1fc9428e1608fe4a14308f40ed509f802a003c0df4af7832e076252fc5ef0ae119b6765804c8907297c08f425795ee19b20c0c749045a3ca41f681810906095a274c3dd02fa197c2744fcf832a3f3a84ec04101d531fe2558c7ea13736dc6e1858f1b05341e22d83f3089d31fe259880698df31bc63f8d06a13312f4218504386f6419a81bc61b0a3a15aa724d0371c911e3681b8c330f1a30d281bd043206d380606b8e0086630cc443248d1803e23427f1c0cd1fc5289e0548a26a12f0e44397421d8152087284ac3fd093d424e2f987bd2123149400d4e978bfa3a5c32a43b386220eca729c19f1ca5234604a88d0a11f00c41c28535066942363e681b10fb5) (ReplayFast.packedGroup 6 0x2dfc3d186ff228a09ba264cb7f0f5a1c943d187110dfe4a3c26488b3858e0bd413781f10565132641988b3058e385c46784c9117d4a3e8c188af0b3a42f2895cbe90b4244ac8d85225858e3c2a86dd0db114e436c5f49225125a0b1c947522592ea12bc4c34de5824248926e2cde51b89490e92189889da318fc1678ed102b1436e9538bd29fdf0b1c15a46a78d720b3c7f786a69bd3168486d92a49bcb37943298de8a54f2fa47558ed5252a38fc2d0929b254a4a249538ba9159605640ad80bf027648ac26292ab110122962bd88a4a5572dfc2fe87a11c264aa61638658a54f2fa494d9289252a38fc565892f16fe1e8c37f90fb02b5489e09792269f6319347d88158a54b41cc1da4eab811e3aaa94dc5a1254d4a5e64692a5252e4a6a953d0551d1e340a94ad29517a54a968df846508ce21aa76ac08b1da94a565f484c10b424a542e292891d1e415294ac5a11a062fa48b69289a4aa29e290fc5a10a853aae044826697d338fc2d085f705762fa425f922302b2056c9448eab16112fa615d8e3f0b4217dc90f84c10c9a4a942d084c1251107060e08be903e61ad285bc02b216d4a262fb82bb0c9a179c94f92890a8d487e15d8e3f0b4217dc94a921f0c9a4a24952c2611dda0c1a944c2bb02b2056c944878ea3db17bc0cd91eca43f487c2d0928aa54705d409d521fa52a168490f80e30372006429083490a81487e25d92951c7e054c5a2813b010a2ac40b9921e968b00545a252a1808a150294ac2bb1c7e16842fb92950c9a179c2a3929f82b2056c94480bf1d56010c167929d863e006a94dd1c121994a661dc851f063e151a94bc465238a433294ace3f22da168468184bb0a8615242e6851f1c9a09741a485c1011a010c917529385a223d2948c26104454a3e78588c4a0e30984838821a9fdf07047f7528d83724a2e13085cca513006400a863502763b440469045a08a0b3a943c5ed0a8d4a162d09284935f133c26589ae8e031c04137525981ba4962467c5a9119d49fe14e810b054949ee12481d69c7f49fc71f85a124f600f4942c1b90a421502941c24d0b81235e0f088d6975718245d5491185862442940c2c705ed49fe71f85a124ea152293ec373185549ee71f91c6a4bf12ec202812f24be49e68ea84a2a4bf12ec24f812f003526661fb83f3133120ce92f88329407078450152778bc6468a93ac20f0b9949ce4ac895724e33cbc5bf526f8c3641942f948e5858e239274cc2c71d3149b6010804ca4d721541618862a4d30b441638844a3f70ff491549b1a3f626c2933c0c90be54996043808505d5498e832829ca00749542e44e3f807e400c71f8bd2a4bf497c4204c0f86f20e4c607526188fe047a92fc57b107d38c62658e30a4bb11bc28648b3916641f2929d1b516a94196134925291674194459525b82f6047292cc2af24af03e408b5255810e02242e0524b89c60ff4925525384d6006a801d00324a3083c5e9524f8b82172a926c24b03ad385e2fe8e16a497138c25d84a3025a13ac1ee85caa0fb17f483e48e585a223924cbc4cb132d49260958156a48f0d2428f8542a48b028455c5003807e400a921c4af12ed49060628114a0070af42d085f70a86179c28f9002a47f04ac91ec0dd02a546e60a9811702e603e409d441d87e610728dbc8a7237e2f14449d081112540d63139035237d323691f923d2371304e07d81169287304c4688c8c923317c414e44639232247c49b8463128524668db846708ca246291fc96b1352118c4df523d88ce11944b34997899e265a91dc26d0f7948e616888daa46f13a40bd829aa46b1c2c3e352338182030c2f952318982056a917c13b02a548b661a8a59193148ae25d849c940709bc1638a02a45339ac87c5227880a127a912c0d102a5488e25f864c8f4b1e94741522180d2087a90fc47f022d487622a921b897e143290cc403076914ee301853a922b118448a52178362466290ac087010a0bb2909c5e316d5484611f82eca41f0b3417a46838d063832906c47b0e65482e3e390f8a4130e4c4ea448d891a1eca032cf3700c911de3098476a40f25fc2558974a34f136c33350d588f64032848c4af12e1404e72b830a8a73404c29c4e1b8a4642423bcc59b03621e5472c87791c353ee63018fb8a02b0cbc8d34f719ee211325d0c74f0da92d4e2fe90d48ef73db45a987c68a7706c42cf901507e206c4301826f0e061c143bd87ad0a762e843134ec9a0263b2264ec59b193945068a08e368f1318243c452059f3e0f9a901c0a707d148062da85c4a2bb029c1168eb69f7319fc7aa8fb90f4209bc29a8622a27b15dc44b4f398c064572208d13d0822104c79c4e1b9d9210541394c9d8c46386c64e51ff8eb61e8278fcf1f08391da63078768936326c44d051fd8362210a8fdc4af0952266a8efc61323bd1efe3df8f6ca3f339d4735ce6b04dd47de0728475086122ce2d488b2a3eb06c48098c9ca3e70f5427251f188ea40323aac7551f7547be194836aa3db15048f5c045037147a623e900c9c2f385c31351e787ba13928afc77f0ecf1f148af476387aa0eda246c76309191d563b387552101457e30384cb22bd479623e9194a3c73ddc2a051e18a861504747c0451d1e0d228efc2ab0c59477600a8019080d476e0cb8570a3b3022427551d78efe1f1432a51d587aa0ed28e9c32f2049)) (q (ReplayFast.packedGroup 6 0x34cc69a52e7833e090c0ea52e587a60c941b5467d8cfa0d6c0058b168e5f0ddc39752e3a59a128c24f854525c30c7c8ea52df896e135c24f49bb934a11bc4dd52dd8496076a29cd2db0b9e14e296dcf2f0c494b6606b84b321d52ede2638bb6a5af1e8482652d58b6a15aa969c3bf07d14b4602291a3259f07440dc477b88be1dea84cc0d121314b362f6849f09460cb48ea52bf8c6a4afa0d7c1af04dd2c2615c8b08a597011494e52c989123432963c5550aa236ba33bc311006219da962c14b02693b4601080b5027e02740948ed1009929d61c58a74a587031485a52c1882a0cca84ac4b921294afe25d89f0a3970b048e552bd813e013a336c09d0bd2008433652bba0124a0295cc0b307f6113295bc1c50ab12dae2608b6aa56b048c7dd52b3a25e2d52958c3f308954abe04e81851e9e0132956c3751bc54a9e2608e54a52f0cfc8125235a1f248d413c4f278dfe19fc3bf84a7233909f6793827ca52b1e8c947c753203149f630d8db50bde0a9282cd0590a8d49ce2d09259867e3df2927c247249706940f652478ace49328fbc4c123ed48c63198bcea24b12cc8924fa38b363e8a513c17d144d412604c90489627025c58952278976489a4a5c5a512952f5e25c8bd683031bd40c047b184721ec2739c15f1ce540ee04e903aa44b0e1c012804ca43b00dc73c4e1989fe386432c5145896e4512909c52306c547ee06b8270a37b395c80991b98c9217228dbc0430691461e237909896e316ec5b8517789b62afa8a7c2df05ba02428a2c4d70a1114060c184b10a013f767ee85c48f831f047c550d780d2435a895c03f0086054a878d039184649f461a50e581f20a8286dc2c305e941fe0548070a0d3147c19e85409ab74a7425144c9899224926a5d2470a9123460fa88d09a17342c6ad82b11a953ec62f785e1053d3b46778868c9d1f054c72381149c7f15942f94aff85762bfa6ffc7a320fe47126dac61b0ae1323638e821e97d30b0c38046e587720b3a097c6e5025e0af471f80e52461252e29081b50a85250e7cb871d0ad9069e0d381ec8e3b16e40f646e58dca14742d08bc920aa04bc68181b706920c745d48e4d036a0af45f48e3f0bee250c86d821f0dda36d4768871c92871b9428e85a120aa04bc68181b706920c745d48e4d036a06ac15e81ef17d238fc09e85f70c7a12fc74786ed0e3a250c7c19093052611fc08e49438ae2186c4a1847f0f1a49ca38ec2af0c36424c14085708dcb38fc2d0812f057a1b94111821f03323a3a372c12f057a38fc2d085f712961b946ff8fb10e39250e64689948e3b1bb409782bd0b42250a372c24f0dca2fa425d84bf132a24b44d782c705ea1c74709906892971b9409782bd0b4217dc4a58f110dda06d472681b7253a40fc9118349063a11fc6f2c78d12a9323615782e711ca32324a5c5a1025e38fc15e8de4922324444a550698cb218144c849438bee11fc4ac90688dcb04bc15e8e3f0b4217dc3728fb11285436e7e581ed048e172a7d8d22315fe05647d8863501ba4a8c04690c1876e0b3a4a1ce3f025e0af437290c1036a16842fb847f12b2250c10f86ed20d1250e7e58e8e8dcb04bc15e81ef1c7e168409e84bf0dca11fc4ac90c1036a3a3c3768942a18316846f2c221044637942a150358a42487a646cc8b11a23032372c5a10dca32340978e3f057a1b946ff81b5036e2fa425f85a108fe3a3c376925900353a3e10f90c103d937fe2d082210446151c6f2c25b0a4207b2646c51f0a81245606e8b0e8dcb12fc25d812f057a38fc2d0832f0dca32346f28019117e06ac76791b721c91b961978be9055e12fc25d84a7025e0af471f85a10bfa245400c88bf0b9a1bb423f84e312b22dfc3d187532372034481a841f0dc9245609782bd1c7e24526f2c2bd122b16841a48011036e22fe110822304b607b2372c9971bfd118e26586e4825f118c82a88bf067a168468180450a3a04bc94a81b9032e115490991a2917f4a6c23148b3858e43c4137446388c6487409741fb83c207ea40dc45b12291326255892288c704bc231899508be226a231c463099204bc22a86a381ca2ec2264c959025d118e23185a117d222ca231cbe9025e4a542318455103613242f68b6a899316842a18b450276022c0468ed5249d118e231915b252e1324420412f8b421a8c6819055025e3a3c86d8be90d4641542d085f71c7e4a5409788bf1bc93a062378506917f2b2c2db88be9bcb4a7c91148b391662b2a351c6a3110122ce94485cc8f071e0c2ca48338d5e036a351cbe91c7e21fc5bf87a30e221a8c42c8b7f0f5a1c943d187110dfe22ca351c8331bca22ba0e0c6b903821a8a6f2ce811bca3fba86dc0e51ee522fe2d085cd1daa22fa854c17702a522fe2768508825f2fa486d90a920aa4a5409788bf0b42340c0d5912b118e461c71b50a9825e436c94a85a121522654463914507fa10d42a0854901d246f2854c12f17d2436c94a8995118e45141fe88bf215145168c3917716a9280e19e83ff086904be5f485a1025e340c0d58a02a2570ff4854d1fb094605dc9258eab09d5280e938892d14062312097d0db17d24a54097912b108224b485484c8a25704bc2d08b7f0f461bfc467d1150a9104be097887e917f46c41eb914e89934634912412fa1b60d1419e8be9252a168489584c907fa128c097801b0a42) (q (ReplayFast.packedGroup 6 0x2af45888a5b027e057c3ed87d720761f7c3e783f30c1e12bc5aa852f1f712ef62fb909f07de01dc5ba938b077a005c0078bbd164629340108bdd077a17dc2fa85f9069a2c641c3938f24492ef61f7807716ea4e2c1de85f50bf2008c5de93810cee01349c7c6950e9e212c23f538187de008c1de8bdd86da3ad40264bbd96ea098c2d18a99271e2ef4222938117b94e3e1ed85c4a71b19dc986538b8142027457a4077a70a0fbc02485f7213e02c41308b27004642ec13a80f902362a7403b938981ea38ec34893878cee014203bc27500fa01dc0b68ab9174e0a145a350bb8bea42ea9c2c4552707190c9a2c50d17852a7e0508a9e978717d459f934508b6226259fc5f50bf2115c22f888a87df098c00783ef00b609842fb909f0bb217542fa85f904b6168c2e28b3f0b6e024407b9383270a15c45e1839d073e0abc5888b89172e14d4443845b113d4e162e280f7002a17542ee85671f224e149c3829f021a4e045489389153a11145f35389887e10e45505387802a3e44531828516a14e1607b85d50bba176c089810f053e05d4067538382ba152c1b680b117c24d24552827501ea1afc39c8bc30ace2f1c1e0835b087e0c3c5f583a117712f0e2ea85dd0bb64cdc1508175178304340674a9195222f0c5e04bd58bea0abc5c58553166d2cfe2d185c5002e2cfc5e5c3db06d52cfe13183ef0b462cfc0898109021e4e045a8cb99150e11145c54b3f84c6003c1f7805b0bee17e451883a293d727ac2a88553179527ae5a8854f167d0fbe4fa89eb13a20984857827501622f5405e80bf139227340b380f50d7e1d3c1f750af8bea0abc4f143ef814a0fbc27e89f90222278a5eac2630b464e044e289d1014a190c28489fd0f3a13dc3a586d302ca061c06b934495fb17dc84f8afd00462f5257ec0a1001e07bc857804d0d1a1a5479b874f27062bf4589806f14714e0e1e183e8a15f028452490af14d54e062ee85db1c6605ec0bb80cea6fb3e7c1f44bd5804229325dacf1d1e22088233bc67713d60db42fb85f9068e2eca33bc26103de2ed4024838b06ea0e345f58bc7269209d49c0810b02224df45378b01016617a458e8e3b147a08141078b6f165a44340c9867717a94e065da838d17394dfe1e887a6976b27ac5da89f4a69317d49a44d178032004c68b537d93920e345524bb593d60db4131805b00722ecc4f58be107122f6c0898b9293d727ac1c28383070e2fac500811317391f0e01f87c293d70db42fb85f9068e2ee41c9838f13d62ed40898b88a6f747b40dd5379895e12c43eb5377819604ca49cc8fd058624e29bac83110b94dce96a85cc9f2b1a6c34e8f130da63e529b8c37b06de309a96ac0ad1d35419e1c28dee8927124c9814f3b896625ca798c4bf16553a362f685e325a9398e25b850c88370fcc22d841a995f38347318e0898df31bc657446b88d614325ecc33f17b23cea3afc5fd1d19114e3af845299f317942f7856a99630e048334ca19e623282638cc7119f205146584ca3812a3c8a639c14518e531ae6358ca294bf179452f536f988214d4626536d89d64dae25b84a2a6d3422c2e25367a01a044c7ac536585a21a229b1c141030d4d86792835aa6bf006400b826ca6bb15f4300917ea6b724c425887f4a2ff45fc7d14815896212bc40a53598c661932867c5a5068a433a9abc22126ab02ac037535381a609c29a8c4b10efd4d3e5008be106f62f1a9a6c19104dd072e0c881caa01f403c346534b8c064b6a9a4c2af173946468c88894a68f115428653458bf22212997c59f265d1dd63ba8536a6873cdc83053418142489271cc59b1c711f0e2fb85f90f854cfe1ee856aa67b190c286533b81ae1f623e9c0d70fa53bee32186451df54ce62dc85c6978710fc21e8bc2a66f186c15242b783c20ada890d2dd2142171a0efc2c31c120bd40ef9120a66b01a41114ac98bf20af4564533384923f82195c32b092e0eea998d23300354cbe0d8853893e700444f94f4382463d0a996c249050a3f82995c5a50a854ca62da916ca127419484946a78c7e18ec10d86a6a64f191c3248158966b065c59a532585b60c22991c5f90c6a12e43264e518c02131c7284f7187e6181c7b684cb08ae3dc28d9c0b302c246ca990c4b7097e04d283fc03320fd4c7e822831f059d4c66021842e9cb70fcc72d4cfd85a20aca632d31919fa319298ec4c108694c6e322864302ad4c660a38c6498c7051c09f8c62a62f365c2a98d66a62b08d40e649198bc624624a4c5530cf9238e4a482d111c54c4e0cb82951d5942c61e790b0a62302540274d0182c602943564cbf848e07b2387ce0905861c3a659d14f0cc931e6259877e98d331a40a2813f18f131a663481471a01328e6518c4e98eb31d46214caf98aa32bc0a08cbe995732a40a08cb8994732ec0a08caa98eb328c0a08cb298cb31d409f8c6499fb051467e530f913e06c44204a43806e357a0c6c097028e4184521818ca61b008c026530b83b6075c1458e88a61302e4094530785760562982c1a503cd4c0e1ea8feaa603058495752ff890204d266ac16319a94bf618b83c706b54bee00f804ca5f305ec7e252f782664bc600792f0a5eb169c56552f38df21e62978c017069548ee00c801724754bbe25e925ca5db089c12c52eb8e5a1a82974c037037e06e469ac5a50a8127ee05289fa9a67) (ReplayFast.packedGroup 6 0x171405d820507b62dd40ba83ef1392277415189cc87df043498d821c869b19dc2ee85d9040a02ec2ea85f504c215c48b1834d055e0a941f78447139227744fa89ef02c208bc05283c11291111e0898a271522154c43e43ef94022dbc5528be1178e04341178161014a0f040e58a6e869b17542ec85710bba0a849a48bd510a1072e059867881770fbc04e862b04c217d415780bb050e0a1413a87b9040a0d34011807703de19dc986868b0d1a3c1c77a86d9088e2ae40e582370a96064440f81b316de154c29a8b7316c22d741ed89d6888f17e453e85e911622944559814b09a50fbe31582610bea0abc05d828504ea1ee4102834d00462b8456e881f1dea1a2c9c340bb84c217d431582af04ea0d340118a150216044405d8aeb149229dc0b680b3271102ee510862b142a042c05d8a8b0462058c04e834d03261ee401181ef0cee2a94986868d1eba1b641de82b103662dd4539853502ee2a3c55083ef07922a5205dc09d069a28840c982610bea18ac1578a15022209d401181ef02c228c452e8a2f0462291433b8a6f261a1a2c34687a71e0e1b641de80f503662dd405d82710a5a05dc37e8a6b088e19fa518c09d069a09842fa862b055e09d40118afd0bd1288613085f50c560abc50a810b022209d43dc8205069a008c5408a5515c22f742f44a1584c217d431582af04ea1ee4102834d0046012403b85f9146228fc08b84d3029628543dc80490bea0984315834d040a0abc5188a3f022e17e403b84d30296296404e8a2094b32bac1588aaa94431ee402485f504c218ac1a68205055e28c451f81170bf201dc269814b04ea008c5108a8b0f762b02510c7b90092045c2fc807709a6052c51082b1159928860b187b90092045c2fc807709a604f41a68023167e288251fc27502060a245248a5514ba294404e8231157128c613085f50c560abc13a87b9040a0d34024864301a2045c144934515f22da45a3809d045e2ae2517c27511621af476282b114ba0a1440f8a508d671acc36d4a2b802201ba315cae7013a0d343dc820516ae064c0118263049e168c0f7804b0d1a1b640d98a2f027a28ac068814b157a0ac40af862b05ea3d1438f4a2b80462b9c04e804b0d2a1d3c0248115263605cc51585f70bf20d1c1b68b930f3a38cc5cc4a2f967628ae5c485351739285655b8a8115c202743dd47b9869a008c130867714560284026868b1e0e1ee451285f5055e28c413a8a09145e042c50a85e9141928be3218a2e9463190c0888a2fa68a28da3dcca2b014219dc3dc4a2b8cee07bc6518a328f7307bc791452f878613cc54f44d3807603aa1f7c03f0bee17e41f7434d84b609841a6809d012a2b647cd8a14869b19dc26985f70bf2096c130834d16462ecc7cd8201008a345c1a7434d89a601dc2fc81ef069a14bc3dc8aef1456296409e8147213a29823dcc2011a2e17dc2fc8045069d1b261de817716e914be2fc8ad91632286452c813d028e2934274c04301d50d3626985f70bf2083c58c803f069a0fbe18f834e869b134c1078b19007e08145858ad900ee190c2fb85f90bb6096c58f83bf0a5e01340008021149a03ac0a5813d155e128c1588347069a0d3c0af8b1516560c741f786c90d5a04a41198489165e13a459443ef96361ce43a7901d0f3a152c59481d709d20fba297c3bf0d161a54774874f0f3a425c5948b2721560d3458d901d165a152c2a981d7160d134e12d826103de009429784d3041e2c8c1c3804d1e9a1a543a487b925a62c7a3dcc20f164601dc3a7879d16520f541db848109361ee45574a118aa62c1a3dcc15f0bf20134768868b0d2229341aa86d3007603ac09e89fb02522c9c05c810514f5134e0f7826104b614bc01280770c8619142fc84d3146628641c382011a2e013434a874f0f3a28e43dc83dd25a628bc1dd8481093628440ac815f1da2427450447b98f6e28fa269c07703de19dc01287b909a62c8a3dcc0250bf2013452c868d027a051c79b909d15ca299a297c02515b22bd47cd8387142a134e7e08ae487df2cbc58d8b07046e42c21a6c5f70bf2004459e40778bee17d41318261001e427c1f78077017a02fc1a682af01ba09d42698a7b155e2b64458809d1c761a4433b92fb00de2862269c3ef00ee0374007826309a6027404a806f1429134e1a680770222190c9a282610bea0d34157827500ee044405f80bd07de2b3433b8a9d0f724c321a6c3ef069a0274573434d80ee02f41f785f7213e2c442698b75077a012400b800f0bea17e408e8b9327020d345c4938d070e4e3a269c077017a2a1c05f8abd0bee427c58883ef002a190c2ed825b09a605f45cc849f15ce02745188b89271a14bc34581911e0e2cdc78788b0946317dc2fc8a308a5f0fbc03b80bd0bee427c5888ae7013a2a1c01180b1271a1a2c335844506222e2c7258b8e89a72a1c2ea85dd053e2e140ea8b370322134a03bc3ef009217dc84f80b10bea0984297815d01ee0454157827500ee293453d8ad9004203d45eec09d15fb38ec3488677009901de1f780230a5e17742ed80f7019e09842fa83ef00920454157827502ee057403b80b10c8617e49c5850908fe0db457e804d1e322a625ded2470b892bf629785dd0bb603dc06783ef02ee1914321924904c60db457e452f80ee4e141f785f7213e17d42fc8bbd01f2042c0628ae72636)))) (q (q (ReplayFast.packedGroup 6 0x58461d834d14ed2a1e56b83b295030ddc51b4a7782123152535c55318b108660cf81970432314c1e08c3f14d60ae4110864702b629dc17f8c4894fb03fc61d4a77833e311400a8c4b026629ce1588c3c94d7067c0cb8219015a40f4629801100b60db411e8c45211638cc8e88c5705d61e74625874f0462340236dc19f032e086462486db05fe2c22487c3c518b51b6e0cf8197043202b411e908b0c562b2c11041a3832e3104533819f0022016c62c81a3073a15149b78a69207a3134018801914c2063c48781ef03661b6c369815d18a6315461f80a509fa22540c5850b09ba05f445082c71895243e0cb80111882299c02d8c5903460e742a2936f18a600645308c55107a18ac61f85c509fa191c286890e94d331146208c47043207c441e4a678346067c62281ab011202b4623821903e2299c1ce8c590a8a4dbc41e4a6780320d8a530c39f14bb0d8c044805a94b7298c8ab4a598142013a52ac0a707d929460f8825494930a246244a45a2a6016a520c3d5065528fe1428c48947322c461e4a31873a3a6a4eec555079e029c5188bf31892044c62a8c3f069a0ddc3a48f2506b60c3418b843913b928de62a8a3382263122518c0a7046e0dec8584a2f98961e6461f4a25814605944fe4a2189360eda50ec3c118a528560518c3e892b1254622858f1fa6314224ac3d902fa282c50482451d5e3f8c61f816118763aec5798e47092a0a5c4e29304941b059461f4a05831e06544668c4493fb15444fac229162e3adc0c7819503de079462249ef877e2d3a4f3c05317e5278e8178c3a837b3c74622400b8a9e0de41e0800b06b63c940de400b86f20f0400581bd8e92480a005c30f189a002c002822d014e278c12a81ef0a9e0de47a68f510ee6013c0e4858117e6310c2938039037a31040f88e531889278e2a78379045a029c1e086f50de21bec792873f0e9e39b42d983ed061a0c5c26589dd98a2475462b49d998922746083810b17e60dfc62a49cd820e31224e4cba50569271615e806902b527065b885c892932524611837b1bbd25261b78375185d24466328ca491cb221442d88e51a65243e0d8889491cb0b1c44648e391c60b0c48748e192160b0c4a347b9858e0b44470472f858e238a36cc8e512211b2616888de8d6f24dc06b87fa8547319465a40bb81422c3496940b38032068c90f834e80ef02ec03b89d100ee02cc089938315f102ce5738077817601dc2fa85f904c609841518275055e42bc05980350202016c075810f150e0db409e90bb02c22e4c05284fd13f61b543a7834d07da2e2c1df910d171d14b61878e6c816709842fa82a304ea0abc52d81ef0166289405d90af0c862e4c2968a8702124d1485d452d96261a843a7869d0da6051c01380970bea0abc2fc816115da27ec27790bb08fe0e7c1b68b8b07df0f041f440b384c217d41518275055e296c05d90af0c86098c2d18205041e3f0c0198b5716222cac0c98bc3005a42ec084839f07422a1c3978b9317162e240b080b3170a02941e0830f04623b9a151c0bb04c207bc151852d0d6e42bc4fa89c9014a05841f78115138a0a1458e80b313ce270410289dd202e0ac41de83c3139a2dd40bb89fc87df098405d86b70a5a27244fa90af07de0a8c03b85d50bba1914131825b0b46044414f86c90f722ed40eb86d900320ef41b547b983a22ef2364c5d50bba14b413080bb0d6e42bc1f78111053e27244fa82a300ee191413185a313de0f0436c8bb503a21b240208b048d930a8c13080bb0d6e42bc2d18645176a074436446d982c202942fc820509a6052c4ee813d139a02e445886791e2608cc3688a05030e298c27b89fc8d6f0fbc08782a30db20fbc089852d0c8a168c3dc92e71f222a1c5888a5b0442063c05985e9005a3f0c35b839f074219bc5c5830f17111ee615186d907de044c29685d50bba1914131825b0b460a7c39780110066075c364c6c904411cbe089805b073e17145318b508db300dc33b452d87de02ec08486d887df190c286852d07dd1b2638e85c48a5b0a8c05d80770bee17d413082af05120a14296811713ce2cd436485f9040a134c4ee814b05622732364c6450b463e5c110452d821a14b49c18a688a5b04342fa826105460abc142828903de4e0c54e852d174e058405985e9040a3f0c35f8b6906da1d3c1588acd17b602943ce90170d922f9a315c3db0c5519de2fb8b248c57491c2b38ed2854702ec2ea85dd0bea09842d181ef054627643158b47166e0abc0868107054a294453e8b1d087a28745a58a270b8918ae0898b36854702ec151862b0cee1b6608589e28cef02ec9c189f88c570a8c084933d020e0fbe5e18b96869b0f0439742a3854602ec2ea85dd0bea098c13085a303de0d3415782a507de27244e08b1d138a04444fc85c514c610f44fe43ef8bba175413085f505460d3415782a5021a044c1f7444780260d921f7c1ef0a5a190c322815b0bea17e4286844709fa0fbc5068a41028e204c22d882287df098c2d181ef0b8a298c1f7452d946e2a7458e8a68888f28cc5338b1d15310fbe1f78b1d087a28e21f7c43d14d50d3605d86430baa1774131826103de0a848578a25150e2c7452d8035021e0fbc02d42a38176190c2ea85dd04c20d3415182a1215e3f0c1cf83ef96562e5c42684fd17250a8e2ee85d50bea09842d182af054a) (ReplayFast.packedGroup 6 0x8bc1148c41188a3b7462341c59576313c04683688347314c0ae8f5f00f2310c11a81c5189628e40d14abb98a601e4621815d157630ec0bc817b1896315c61f8235014a2be45f9837b15792be655d8c3b02122aec61d817b18ae10e462a4abb98a60f0403c8c4302ba30fc052844518ae05f40bb8c4b1d5208d4554c2770cf129a604e8c3e94733b2c02949d396863132425c079188605740bd817d18760cae5a48c4a85a7191c2e641a382f205d451c8c3a80f301e40d18bf314920caa0d1c1a300f230fc04e817b18ae05e4625815d00963d3416992e7188a2a643d3c3c318a50b4e5248078834701e40458a0b1412008c0128c41189a065c0eb81d50c360a4c07e8a9081df28fc625407980f228cc0d14079987e30ec0778c5b00f2212c16940ef97e602740ae8ab701de1e9c00080230cf231041168233188e1ec67e58c448f4f057404e80ef0f763c0c61e823902ea312a0d1c32b011a1e9c0d180790e6a172a3d3cc55187610fc627432b811a022c0ea92e70346313c3d38c3b1892044c19547a7988a05e40b98a73189501e69238c4f0f4e316404581d501f630ec2228c5702fa30fc51980788f4f022c9238c4f03aa315407d843f18751b6e25e843481df169c13a80850116075497381db032e311462082330f4e1b6c0778bf28f4f09d404581d5011a312416981a30226313c195c43f18a90b4e62c807985a601e462d8bf3013a312c0ae808d0116282c50487a704ea3e0c620802325ba0754973804b0a9615942b38c451e9a3a246278a9916660f34628832b18ad1e9e5f9809d02ba02343d38c4100461eec0258c3d0d161a340bb8f070e52315c07a8445087a00246278c55168631348478c528f4f01e462d8bf3013a2aa46278381088a014c62b868b02ee0b567838a3885a72fcc04e8c4b02ba022c623822b05e60b4c13a89d31e290b4e5f98c4b05e608ac04e8ea318823f440f781f11c3a311203ccbf3013a312c0ae808b00f229a461e817718ae194c16a8c4705a61e6413a86f51d463d347b18c4085ab2fcc04e8a69187a05dc03c8c5707a21e9c13a8f8305a91e9e6258c5707a202740ae8f150eda1ec42a58f1105ab1e9c62042d3813a0bcc16982d49553022c2b38f0494d301e40ae8bf314d2313c2a783cf070219d2534c0ed024205fc03c808d17e6282c5048a690032065c620836b0ad21e9c74483cb06563142534c079156e02e40ae808b170501e60458bf300f208cc11c822d188a312c623819f02f205d461d8c3d1f9631040118abb0f75298658b86f700063f9a52dceaf188a163c4f7d10d18a1133611b83bd07b20f4c2d98c5718a631441c980a113de13341f646db82fa30fc9bf8c5681df067c0cb82490a4a0064008805b01de313c530835f073a3164556854526de046436d8aa914d103be0cf8c4518b608cc0e881970492152c00a8969187603bc222817d18ad03be6208c3b087e31542228c57031e02441ea8c5318a203bc2baca3317e503be18b8023203a15d439880ef0cdd212e0cf8c45032e310442585671516296c627484b833e31140cb8c4100322f2c627844518ae298c42580ae95eb067c6228197188200641198c5b15da298c62b8445189e2bbe2b38bca95db08cc62d8227188e2a2c425496982f203fa48dd2e718891cd661d8c3f157202b411e827503ae152c30d891b00b60db44b4811921920e7c6268c53189e0c3c1e0835b0e6a38ec45880f5187a11140588c57003605dc291933f0ed525a6056823d054e044c8458c55087e2ef4627491b847a31241428c59007231340898c550712312c01b91cf26de02b415380572116246c90082c712d12bae14985f30f7a0324705840695cf0c5c1ad436586da0e341b2831d18992b761218c45047a311c1258c5b044a023c04580a7078a1ab438d85b30b1e193c3298c5118ae13b424d8a72957305840b18c3b052a312a545c567189e024c0448085010e2ae45f9876b18a630fc62383c1044e07c475b82550df61d3c5454ab98ace313c62c809300460e04027868b18a62ae41e083c5189e159c62d4ab9987e314c0498089010a3c1c77480230a96282c5048ab9189e0dec3c88a5900121a443698add00fa08c41198c4b18b6157c2b28ae11876111407a8c5704ea197c49e84eb05e22b96277818a95c30a5407f80c724cd2b763d386f71876057c0b18c3d18960a547234ab9987e314c044802318b20e4c52c854b03561a4c34a87810e9e31641c98581212e4dbc5a18c549097314c56e8093015a2fcc6298c3f1572310c043884b189e2b840eb484b987e02b45f9816118a6024c044808506f611149868c570d161a547a686f70e9e2a641198c4b18b6197c42584ea95c30064044836a95bb0efc1e08c5125ca313a55cc161045e2ae43d38b4904ea0f0c1e28c491896315c62d8ad785fe24f2566c44514f92b061278059015d2af61e18f34956f0f146294ab3a6da13b2557cc491dfe3102555c49b1d752a860b1822b0ded2a661188f28952b2a5454c8a9d8216312254acc53020e0f041df83c5189e314462d832525ca1c6454a861b0ace015c9314a99823e0a246218bf304ea01ec1de8c551416282408f828d05060a1c6258c5307820e44627805323de1a2c2a58ef526292a561de83c107860f146278c5718b60c941b1805914c52a463de8e8a951f31241448c3a9517)) (q (ReplayFast.packedGroup 6 0x30ec027827713ea312a35ec23f048a311c6228a15143d1aae03d804f04ea05ac61d80151f224b9c0ea8c47188a092450a8c4b02da3c2416186f925d90966044836280f7096403d8c4a84b301fc33a854b009e09d40b58c3b002a09dc62181d515ba314a03dc07b17e60ef400385bf0122093412c45bf80b2212c62983c318ad01ee2df807b077a005c35545bf80920ef4027827502d630ec3458ef518a60f141e18c5b18ae16fc62182770d7a312c6248ad7015d1af633a854b009e05ac61d800704ee3c846258eaf188919d600b836b18a607140b58c3b077a0f6462b816f01de1bdc3458017087a0d9c62a839b073e31349128bf2809f013c1ec8c5702d630ec1de816f18a6071411dc0b101de19e2027c01706c60db44e88e3b0d22243c5f9804f188608ec6238a1500a516fe1e285bf18b508ee00a823b047a19d2027c90f17e6274471d86910d7a3b141b680ef140a013c623807b0475243e4e886bf0e9e0e7c61f8c5318aa2bf4623823b1466243a027c36d01de27640274a05a57a276600181c693a305ac61d8b0d02d630ec05880f4903f159c2e5423b82d630ec058881f048208f411f823b18b6310c6258c4518b215447e78ec50d7a2ba240fc16b187603bc05880070122024c61f81610cf119d655b8c5b0ace075a12ccab718b505ae0b5825918b6091c622824d18960314539429994d22fca12cc0c5187a05ac12c8c47047e312c11d8a8a84b305ac04780c9018e005c5058a0904b2310c14c8c4f0ad20daa14cc259188628544e68bf3079e312414c80ef002a0a240ec854b13a219d23c5c9dd18a51aae80d805284b32adc50a829902d603bc7bc86f91d8a28bc0478087048a31140ca8ff704b2313a14cc0c513b230f212cc00714b505ae61f825918b62adc0628c3d02be05ac00386ab0122024c14c8c4301de005450f8b0682d71e2c627816b18a2152c972478b84b2316c00386ab0122024c14c8c43018a30f40778555079e207a0b5c25918b6001c355809101260a6462180c5187a03bc1e5816b189e155440f416b82d6193c12c8c5b07961aac5778c4b0532310c077801706d6152c2d9878b1ea228140e4416b966a313c12c8c5b07960eb400386ab0122024c5778c4b0532310c0628c3d019203bc00b836b0a9605ac5598c56966b096462d82991886155459a425984b21aac5778c4b0192031c00b8a0b14124a0c2a5855d189e2cd41da8c50966b001c355809101260a6462180c5187a03bc1e3881f903e27660af8c3e903f276433e416b82d6293c13a82ee84b3001c355809101262bbc62582991886031461e80ef002e005432f8c5702d60ed462883c91dee3de43788ec503da311440f827505ca0bc472b8259188d1e461438c488d573c6c62286ab189e0f4c1ed8c510dd3163c62d46ab98a60a646218b271e3631141de80c5187a03bc3748c5b07ba0f5c62b8c5102d6122435546e9832a0ef40628c3d01de3fdc2aa86e9143e1ce40b5879118ae0c5c1ea8c508f230ef41ad879106ee29dc5f94b27838a314a583c1ed18892bbe0628c3d002a07b4545c2b118890a6652482988ad315842b485f28b7f005c5774299802a0752077cb27044a00540ea8b270532316c11c80ee85332a2c1ed83dd189e315c5578015164e08942df81dd141628240648299052a312c9278b06965f0dec5408bf28b7f2a2c2df83dd18ae0f6c6278b27044a00540f68c450462312c7f68aaf888a30ea545cb27044a0054003809103da31141188c4b03ae2a2c5574b298abe38fa593cc43045e31141128f1a963f163c628471b82ca2af2266c551046e0724374874f0e36133253ec61b03a215b20e7c015000e29f42a58019039e310c0cf8c450b1e442c62841cf961a08dc1e281c5031e001c7948f791ea21db40e782771892312c11f905e961b058461f4b078462311239ac16d1e9a071454c8c450d163ba407680090dee08d41158c43188e1cd45f98f1d0a96159c3c88c4e8e6b067c39a92e6837b05b40e28005161a1a2c7a68ee91e0e03d40048b0718b618ac62783c10f222a642a581bc961b0714026839318b100160b681c5000a000401180f518821afc7898f110e72152c3c88c4f0ace316c583c3c504723ca2582c35b1e4a1d243ce4afd86da2aec3ce8c5695770db427e8a55078a2aec62d4af9877e0f9a55dc36d1576312c5608a62957713f40e28799140e1bea519c3db000e1b86120876a861b08a4051819103921b847628729061a315c1e18fde861b0f6c8558363189a0c348478c5893df027402649d383e23ada425cc5914260c94628831d189a0c3462983bf1466314c1c281c5187e315427e895107ce1d24395908f18821bb4169c2d30a19068e0038225045a1dac623400783462fcc003836d18a60214624811318aa3a6c1c18c4c8347001c6298abb189e02341c8838713a6315203cc39f0e31001e62980071576313c1df89ee800f001c625817902fa30ec62b8079087a315203cc84b0ae9001e62981c5034630fc03c8c4302ba08d40038c3b02f62af462b400780f2310c62981c502ba08d47948f5104ee073c0038678909730fc62981c51096315c0298a398d2a1d3c3ce41c5814a30fa0d1c54b1576313c62981a317e630fc0e2839d073e31646268c5509fa2aec62792e518a601e4621815d0116314418883e70e921d1439586f7211e) (q (ReplayFast.packedGroup 6 0x7140e4c9e70347001c0d18c5b0432111c0e48c47048216dc04841c998a6111c10c854b0392313c0d18c5b18b2001c1e08379061a092c04883d70cf231443a4831726c1111e10c81a318b6111c62185650abe31640568c4718a607246278379078230fc0038a0b141215d461d86e914aa1d3437c879915c2312a2bac447188631640568c4718a6072462783790782024c10c854b187e013c0b0857514aa1d243a687451e4a1be41ad86bd0f320c5c6268c4b0dee314401c8af5253915d60d18c5b18a602b46238093011207246278c59187e001c27784f718ae15d4115893f189515d60b083c10dee0de41e08e7c888f07246278c5918a60de41e080ad188e024c10c854b187e08a42ba884a843307246278c59187e08646218553088e024c0568c4718a6212c11483c106f215d63748c7b0cf9111e0e48c4f18b2086462185530346316c61f8007061a311c12086e118a6024462883c106f20f7418b8b0518ad0c3662181c9000e0c34048857518a50c3662c81c9189e154c0d18c5b187e091c1268c4518961ab479042198392313c0d18c5b187e001c12592dd1e3a49347828ab9188a0044620830d0122016c1b68219187e068c62d8c5307ba315c27b81c5077a0fb455e874b044e1b4c623818b05e23aaa186c1c9189e024c0568c4718a6089c0f883c11d6d07260e481a318b6111c1ed805906d1072662c81a318b628cc6238c53142a013c2a58567188608a418686f50df63d443a781c9031e0644620803700360c741928c4d18a20e14969430d8b7e31140d18c5b1466311c2b38c430452152c2238c53142a30fc4e68255187607bc56086f118820c3462a84fd0f151bc601b8fd68b7f068c62d8a33188e159c62182290a96111c50a8c3f139a30ec0b085bf143d111e0d18c5b1466311c1ed8c3f000e0244112824b048e09346218c4518960654223854b03921ab67a886f50f31111e61f81a318b6093462581631466311c1128a1518a61e6437886f7077e31441928bca8347316402781a30a9615442a78c43189e3c746228447188200dc0cb801b064a2c7a223cc590346153c62785511886152c223808714ce075a223cc590346152c2a78c4f18a60f140e2855118863c746228233187e001c223836d073e315427e83ed163e1d341e986f9207a2944623444780b6393c22341a38346314a24ac22d1e51068e51b8495189e31641bc81c5079e30fc1a687490e9e3c941ad8317087210fc6288c5718761db41ea81a30d59125662c84950112314c89c8c4713860d7c3768e9b189a473c9b7838512a5270e2d3849518a630fc1ec8c5709ee2614355d1850a1112560038495188644e462380ad207912560d18c3f092a315c0b286ab189627446238a1513861e624e8c49518ae30fc0b283d10346001c05688dd188a2c9c50f46ab87a2316461f8007144a311c11f876a892b30fc355816302be312c24a8c3c8d5731640d18c3f0d56311c50a89c30f32312c55b89fc9387013c37a86f11ea22d340e48ff918a2063c6208325006e006a355c007015a23743b58c45047e312c0278007056230f4355813a909708a41e083790aa629543a48f251ea228d23c5cc3f02c208a462c8a15071e2af462b884b00b21e2c1e28c5b14c62aec62592f30e991e2e1148e248dc30f5c370476d987e001c0b2815f18ae2aac61e46e9987e13f453b46bd87820dbc4e14679987e0f041ee8c57150213dc52a4575989e310c11481c5077a277462d83dd18ae2cbc5068a6b0cf9155662d83dd18ae07141de8197033e31046228227141a274a1e6c3db07a6316c62881d7033e163c622427787b20dac00c832518a23c7492686e91889090e8508c53189206f613a8289050a30ec0de8c4a847728540b5cf4d00a503be61d816d13c502c611e89d0809f005c0278c4f04ee30f405883bd079a0f1c2aa8c5681632c9c0b58c3b161a05ac61d823b04ea02c4625804f189e10fc62a80ef1e523d342ba8243188609dc61e80ef002a287c58b8c45032207947228c411f9607bc1788eb9188d15d61ab80530ae902c60b58c3b0486310c07780b1155108ee0b5823b187515562aa8c5084871e2c62b8679048631141258c5b01de08f46238a1502d630ec1248c4b02da1af437b86cd011e001c61f82f302da2b9427246bd84ee30f4355c49b163d19e60b58c3b164e03bc0588015170605b4625801513a119d61ea855589360eea13bc6ab0aaa316c33a8c4302d630ec0b3804f189e03bc0588b2718a60f0462484450cf2315c13a827715ae312a355c16b187619d462186ab04ee312c13a86bd0aaa316c003876d18ae1e2e0278c4f02d62aba3b6c65f05dd1aae6238a1513b21aaa35ec55518b609341238a8b1895155633a8c43009e313c3b685550cea310c0b58c3b047e312c13b8b270d791556593804f189e19d462185550edb1e2c623455582d630ec33a8c430d7a312413b8c4b009e313c1e7816701de3de43b689f50aaa001c82f46bd809e1af462749f5809e313c1e7816b1876059c07780b104ea2c9c33c49d9809e28746274675802a19d412489d1947e0752487c65f15191af61e786ab82d630ec0b3823a8ceb312c1588f97188901ee06580cd0ad1013e0b58c3b161a1aac621816b1876013c13b8c4b01de19d42a5807b0d7a09d40038c49121e29fc623490f942a01ec33a854b02d6) (ReplayFast.packedGroup 6 0x274e25e8e8093a317e45f849cd87ba3f7212bc2571bdd1f060b281630f81271e57184a0938b031c13649c3968a42724d6d35f065124fe14f82a104920f3a490c6031f1d246e015833325d6018246ec1b11d9d212e07c82a4903f117c82647bb82f613aa3d8c2c71ed91e9e72b807c8f2306ec0df85a31fb51bee1c286fa837b0f74126865f02fa06f415d9013054e0bba3c5c019234506f6126817d03791db60b081868e9b17bc13582691eee409239ac133027205dc24e46f58dea21ea38ac32906c51bee29a89528deb0cc443a46f18966431a374c2010de11b864e386648dbb05e412482e48d8f0b0c16889208d5f27ec35789e08d63165438a82b28d5b02fc09a4429885211d44ca467d86520d9a214c811097a12e44c48647094e10a4213898108aa11cc4ab84e30c02131c1fb867d1ca2188c3d187a10f561d943ad87711f76112c5db813f06de332233ec57d131e15ec2a0851d132519e64d789be8b7f11945b145758056025c0a086c7025115562d18f88899b138c24ac17d0e190cb619683b8888f11f41e6c6150c5d0dae2d1928a86cb0af40ab432b9b42360c1588d18861b12f428641f18b461732027c04f191232040f88c8685ab19241814299899626b2146c17723e509de2f185f1053d095e4a48387185509561178a1e84770cfc21985ed204907de35880da83cb078467e41dd8b4e073689b82f4838f0af42d193228347391c0a9419f82fa13aa05dc5ef0bc20a72058c0bf258901fe051849480fb0aec183404f809e35ec0fa8d4e809f07dc0f98d4c809705d40a9400b814a2ad2003c1971e2206ec8f59054800b00fc94e4003800a09d40e68c43001630ec03f8003000e3e0c6208aed1235001e0d180ba800b0734621800b1876068c5f9807f0006024c0278007000a311c113822b038e31146258c4f18b2067c1c0805303ba0b543454005839a310c03f800b1876000c0028c4b009631145768c41032e02c2025c00518960734621800b1876068c5f980030126013c003819f03ba30f43dd801d0046310410081b8800b000c62981cd1886002c61d81a317e601fc040807d012608e40028c5b00961a2c39a902c83bb3b8c0f2813b097627120e6c1a317e630fc0018093039a31047b186950e9e01fc11a8c4b046e316c62980810112001c62c83930f3a0fb462b84ef127d073603f8229188e08bc3d841c780fe08ac6258227188a08b462d8229188628fc703407f834601fc05dc0af000501fe0e680bb00fe002c61d80030126068c5f98ab718a6316c1e181c718ae310c6248ad70655073605d807f001630ec001809303462fcc13a81cd1496310a0e6cc53038f287462783c3078a315c62d856704ed06f632f82ea8177002c61d8003187e058462980930112068c5f986f71e061a2c0128053017631341bd8c551686313a0cac08703a903be0cb8a9081770e44029400b809e001c07f800b0f22312a005c00b189e013c00380ff152a09d405d8c4314d6000c0498235187e058c52740bb809e001c52480fe80172a74629804f000e03fc54a82750006024c04481a317e6282c504800b188e30fc08f81bd050e0a341418c43189647bc11a81630a96293a005c1a30006093c057400383ba313c077800307b2283462b400383ba313c0ca800b188603bc0018c3b02da312c0038eaf188a08a450a823b0d161a4c77a86f91e420954528854b03de3104748836a8007314c0ee8c4f032a002c621822903462fcc027800701fe09d411d868b1dea071c0e680030a964b944eb8c510176313211dcc5303ba313c0d18bf3032a28549a08053189a0db47ce40ef98a603bc0ca800b188608a40d18bf3142a08ec6268025070e3d7211dc0ef03ba313c0ca800b188608a450a831d04763ca2121c36d0e3108ee11d81dd189e0d9c2a582428477068c5f9819506da08ea121c0ef032a002c621822903462fcc50a8a6081df314c3d38c57032a002c6218229142a068c5f9824301de312c1e28a6318b5090e0278007152a03fa0eecc53032a002c621822903462fcc50a837b078229ac12b400b8016092c89b81948017314c0ca800718b2024412183cd189e002c62d855507ba077462b8445151d090e62c8195049e090c40f8c4e8487152c0d18bf30726065450a800b18b60f5c1864195988e065462c4219804a02ea0e7d2e71f0608820e4c37b14b102ee1c380ba838b06440118a5903661b74349419583462fcc0ca854b0486065400385510aa6316c627824116b5065610c8c5b03462fcc00381c9038a310c2b7819511ba02446228299047e3c846258f511dea1a2c02981a317e60e341ca8c4d18aa42ac55b8eef18ad07160e4821918b6001c81e81cf189e33e462981a317e60e040278a0b141207141b28c411f06065c30d8a91189a1af401287390d2a29620e7c04f07a60d846298c51088e007400d81d1039d111e0d18bf318a60e4c05d41c983462fcc0e482438486310a1e7ce8903ad0d960d18bf30046013c0038b3318a20f5462b8445151e2b320e4c21918b6068c5f98007046e065446e8c4505323c8477a868b0392313c1e784468393068c5f983650391065611b81a317e60ef45938447189e13340ca8c451f96064462044478702095a10cc1a317e6001c1208c5304320242186cc51203a1ce434a81c884330f5c62883db189e407439c86950726)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e0e0cb8cd719c6317c66d815f0bae0bcc6758b419dfe339a145cceb087e371a062c0c5074200dc5c58b41058219dc0cb81bf023214f429f89431eee0a2c06685f30c6a466c1674b41818a0e841ce8b411dfe43225a0cceb1b8e10fc6e740c5832e00dc0628b828baf04fc01385d716810eee7f883ba96a30f141f643bb87ae0eec4a18b50971b0cec7bb80cd24dd030e0618e77037d2e2e0cb8b899f06075412585ca97073ddc0df4b25806e2c925bcc4251c5d2dce84e84e90a8d2dbe15586151ed12da601e81be96c30d5c635416796c2059c0b0816d19fd2d865b0815f02d233625b0ccd519a52d6e25980d7209d2d5e85e838f21992d4600d81d703aa101473b4b4f87ae0ed25a6c405019d2d2e0ba937696933cbc3114b3f9c1a385487c4b3d8fbe15dc3ee4b3396663504279899e832b065402d4b35806a4cc2599c4f5133d2cbe01c834e964f0f742e44b1f82a6056c25d92a2962f089c79447fd8b4a1ff44a58f76961b10e421e8ce8960f17942f7856c960b166c2ce88d495fb19248b28af5841a1732577c5191ea924063258b2a88bb11741fb84c712011cde1358b0e8de708ac82486f30e6d2bb618e842e8fef19943b884c50a011fd63fb84650fe92ba6157811895cb05040014ae395ba045a570c0d713351ff63fe854095bb005c00980ea95af460442e47fd96f606dc2a447ef9296478a3f3c7ef0fce1ff2536ce4d09d11f9e16887e693770efc53649b9819e386a4d5c9ab1c2d26ce16182b48fdf0b1c16187ee93570b1c4b449958bde24fa4b4d35b096612bc3fb49438bde09ac8f149358b5224d2496c989102229844bb48ed8c961924966854691c3248c96c87f28f7308d41188d628eeb3ef424e475d827e4a02362c7b911c117762f285dd0bd617c49254669818e25a22c8c5ef0bca17ac2f881a51285163639a84a28b17032c09c44298bde17942398367085206848d1448f8c020fdc263862323fe112a214cad70cd211cc1b183d9011e468423a846f08aa24b4300842912a20d4c0f68590885319a4237847308ea0d8c56b88ed125a180422a83d9011e46841a984290b222d7c0f344298cd211bc239847506c62b3456b892d07ee180422a83d90112023c1b391a10e3217c42048353091e10a421a832f0d8a26ec2cd85130afa1dd2247c3f70c02133c225875d0ec21d943cb87c91d06162c2c6848b091e361c25384ad0242079c1b287d8925b261c1b1808906ce468422a89950d8a24b24cac607132924b626383f706a6112c3ae87970a2626322c8c3f7098e112c3ae87650f2e38142c585911b1923b622a835311da24b430083f7098e2e32496c4c7132a0fdc303844b125a1d843e492a891db261c1b1808906ce468422a83530c020fdc4c484cf08961d743cb85130d8a260a334cad708e60d8c38c83d9153a19a443446c58bde179482a9165025e16841a2806f0ada2b2c2e59065039e001a334c47306c61c641ec846f0cd22a744bc466988ea11cc38c91a106ce0d8c1ec8a9d159a19a44d5808908aa26cc3628dfd1d2e0e141c98ded1d3630e2362c4730e320d8c1ec8a9d08ea4684566866906ce26ac4d9808d0112023c54e8acd08e617bc2f285f1081207b45718e9d137223b45728ae10d8a2b745744ae5a2c62b92476ca9d15c6115474e89b90be210241778ae90d8a2b845728b5f11d92ba60b4815f1a6d2b9656f90a700e52b8e661858f19992b8664a858f190926e6687858f1a4523b65bf87a11c2623b48c9892493672a744bf49ab937211542f785e50be210a421a832f26ba26cc8b283450ada172c8328f828cd311cc1b1871907b22a748d0846f0bca26ac3348ae3130126be4d789b893572b34239871906c60f6454e847508de11542f88ad715c226ac21a842915c7132c4bc49ab865e0d144d54ae1811a023c83282ee95bb0a3c8d14ad788e60d8c1ec8fb306cd2b3606f80e7003526ae4b189ab099626cc9ae89b8935726ac9ae8678958303e48494a5182be2942502c459140910a626084289577057c768434d814a0d3255cc60722a12ade1bc937083f716740fd4053813e014a55ac3c524052a0600a8a8095670aec86b4a7f8bda29fa557c3c717c52aae23989f48cfb176433e44478556111a36ec2950db929160568a4483833bb40e04aa9803e4c42534c5a314d12a7625c8b7882e705cc75d41818146060254ac5a320e12a3e2d188be95170f148ae4a81801e497a53fc40324ed29de31f929e94e702fc9204a6b8b3a47d20fec59f03f929a615c929094cf09a48c44a61896644a252dc57d2205296618e83270869258e4b184cb12bd1b167f486c520ad0a3624d828c94ab010473c4a51812e4d8a525c03f063e0d2a4a4c1751d5d091e1238b588a5b0dcc296437f8b4216dc1af913284af095c4a4837f06ee0dc4610425784ae292c1c583831851292e6ec8391183d095e12b8dda949336946d5467d8bc217bc2f3867c947f11cc5d64a3787e217b48e98418946b132c70c4a338b462b22517c1d71e2214842a14a2584ca2f4a50fc4cb26c928762da90a48edf1dbc8264a1589be2afa506c61321c63ff4681824b1d45282e02c8069015d28261d589d707511ce639c86bc940b12bc72449fd85763dd24fac0e7068210ca4f3c607058e3ebc804865893c711bc5b5448d895a048c24649dd8bee407a4ecc2c12221) (ReplayFast.packedGroup 6 0x116c4334c47858e2b5a615cc2b10c931162b78b070ada179c2ec8715011e310e0449168987b30f44394c4181c6045261fc0771da92c7e007806b163d06160ba8184987b15f44504c3b8b36254a61cd319086130b6897877e85a70bd412782d2985715f4233888697e7295421a4bf1a1fa127a5f7c5b706be15ba228cb7f0f421d6c70985fd0ef62ae426582c10b4e2c1c2b78353266e03b42284be382fa02425eecf9307ba42925eac4b31745113e30d83f10bda17c46da82a506a603b42274bd184d643925e3c26f1c6a3eba33bc0e10ced2f0e2d38e16977b0b640484baf87e6035c86249a38996117c83e4827904e268a410c81509662082413ca61104d258e5d787fe8d631ac44a6495d89560fd478f827091d3191c2e348d988b62572363c4cf12c507ae0f586c711b107ae16182c711d106960d281ea8a530b0c2944bbb85b62c225dbc5f9254d2ed630c8f93054e28542708e5726492ece1f8909890d321ac25488688a77144c29d4507897a141a5d7c4ad129d25463ff84b112a1239e48f82c311cd2eb665f821e973f3f8c5cf8664974b13743324b9f953a4a8a5ccc32f14ed2e5e1978b95a33a3ce25c9d17d15392e3e260925c971b137418382651cae2dc48d34b8b8c023e3a5c4c0ab00e52e0e0c18bb69703168c9004b4d89ae4b7c90c84a08d6312cc3ff452b89ae3e82294c1e10d6112d629585290a663d520a1c9b3058632dc73982f70172050c094835509692d0616d89fc848b07b465f82450cc52cd61568f5890df15dc4374b2588ea398258ec4d70cc1141e26b85068d0b1a142814b1381a2329a575c3f317012b9e1f98f5495cb0d440384ae189722eba568c0b9090204a2564c5a51591175e2eb8cee8edf117c3b7452b8a562efa04fc09d013e3f32567c46f17dd2ade2eb8cec88d712f4235489f90e2227c2bc88a295272a4c61992ad1be12a5e2ff860310a1177612285dc9527410c55b8c2c94ef130421b4a178bc2178c2388b9e937317e4919842514a9232629081970a851ce637f826f0f2e06ac287921e8e63117c22d88c88d6f05f47d482e6854700d402d4207a5b224ca0cac56706c60f6435583630112159c02d80351f862b2c4dc86b706c6022404683d9142e159c2e5805b006a06547e18037239e171410385a305461bee40491910e723282151c719032a3f0c01b8567239e426c37d82a3211a1cc46aa4a5da11a342a398c7311a5213dc6ae4a45948a05140a08cbc948b000c09f8c7c8547319457282a28df7344c6848d190df6345250bc5670b96016c01a800f148a477c7e180370e3206548e78a17026a2a744ac847f1b5236f46dc86fb1aad285e56589b98b8a2076323815a8fcb19042e2473998e2051c09f8c608e630e143ff471d896e12f420346e9991e051c69846b794ba004435b8a5d002201547e18567006e074c1538acb151e453235fcd4509fa37ea35bc1d5011e0d8a12cc39d1d25065601c839d00b6031618e839d04b100de01b8197018a016c04380891e0a06547ce821086e70dcc833453f9bce37cc1b78df8832b00dc0cb80c500b6021c78281950dda06fc108853f03723f0c57e8c8c8bd30a4c1dd8aea842f1adc2f44195806e031402d80871e0a065c10b81948d6f1ce435f4699905a133c40e45b3878a08b42d94181878a0602062c197018a493401b81bf210a06e42d285c680c70efc1f38f9f00c501ee1af807a8cef382c21a45d78bae111421e8dc88baf372c21f8dd488072b3421943bb8c6a17cc145c4050806006a062c0c5032e084601b81bf0a3a4ba203dc35d208a0d7403d801a830b17b44dc406580ca1d1a062c197018a421492685ca818b065c01b8b250a7e06e493a839d04220e8414585d7021a3bfc06281850776333a2ebc28b032e2c9401b8b8b073a085c19d855f0c3608441d08677172a2cd408c43bb887e332a145c037032e2e2c1ce8217164a157c33b83bb0515111e402880f18fe47321ddcb8d0c7a29dc859428b806e065c5c5839d042e074c592853f06760eec8328f770c3609d42a5821100b20e841b68447053e046453180c30fca285c2eb83e90e923c947898ae705162a4a2ebca9717a210fc5dd4447832e2c947bb923d0bae2e2c223833f074201641088037073a085c19d9065037214fc2d381ab021a3bfc1538b4d0e3a087c2db85b5207a05fc2628699102239ac30386548d3331bc6358c67087e326c34c82c70d6e39ac741469999362b840918c5c8baf065c01b81b9056308344f640c58422031464f428b91622b3c21e8ad0842f065c81b81be8423065c01b8b89037e03e47bb40c581a203141088217006e335c6758b8320fe08241584217a6262d02108c39d06da065c01b8f111f0608f400382110d32152c0df903703de0cec7bb83bb01f233cc6788c5f078e2b9c3988f371626336a0c2c18507420e7469f843f1a75061601b839d018a0e840b385d7042e31b4374828b163a2e5c5c78184963b3e0c003827503de2c7421f8c928dd3031401b8b8319ae33ac37482b18562338210bc059042e1a642e6428b97260a2a5cbc0a3087e36425c9c6d11e2617a421f82751a424b9c1588d848baf059c6e78cf51a4a04fc2eb8c970d32364c17980a3030a1b4478985e9056209d49738d888baf04fc0cb8097004e175c7ca805f05e607bc0038d92971f0a2c21f82f31b21)) (q (ReplayFast.packedGroup 6 0x223444d84af21724064299814fa5b220a203dc9ab0a5900767d981950c022af457886270f421d6c3d18275003a449c61681f1049e053c118852d04420fcc03d8b5302da1132118c6010c4e1e8c3a988631136294c80c8b55030614cc41442218c02069631387a3224e053c3d0875b0ea614b403d841a829f45ac3bf407b8c4e1eb4392865309962d5417a90e0803b040c7cb814f03a6065430d9227003a02242db835f1596172c2b58eab2116386c02b806b074a0114110401d829e069425d922702063e5c0ca8af103a2074c55e8fb30c020db430d80911362024c02c81bb00f6169c2af862b0752292470b907d134646441188281089606ec0488093027a385c83e89a302e213448c882310216044466e8efb07da0eec3a4874b003a3d34369804d030e3002118cd491a4e08c46aa444b8e4602bc033828a80f71f9456585cb208e01ea0d2c0fb089501ee0ac815b01c6386c03d856a829f040c0ca8af1157a180430d81a503e2282c5ba814f01f6293c2c5817e94a73f344314a4f81f6186c50583b7059e07440bf81f104c601dc09c800f213e03340378b2915962a3a505c5b706be0f7c196856a829f06543008abd15e2069415e810303a207c403b81d3076e26c416780fb02fe04ac505916315b630e40a781bf151d282e15e81f100ee458c56d8b29029e101c86f8a8e87bf16dc1af83de936302445ba8a0a8a5b385c4d190bd058e4382225c12d02fd106e20d83f320324ae4225844d01ea38f42964103832a3ecc300861b15e22af431387a30f5a1d4c3928103058226c452985cb0b4e30ac446889b07e612bc85c8a5d083126c61608601157a189c3d18753149e172c2d38c2b111a226c4d890b920322976299898e94a70b047d9824f047e2e4c5e18bf0949f49941608601157a189c3d68725049e08fc8458b9313f3446c70b4103832a186c0818057149e2396529829c8207065430d810314be49fc1d44103820627e412788e50be23ecc0ca8af1157a1804886849d094e30ec55e86270f5a1c942288b551f5e4382472c353032a3ecc3008af1157a189c3d0875b0c360a9493f80ed1a0e23924fcc1030c022af431387a10eb6113c0f8910d2566129c24e4103832a2fbc55e81030b7227e402c8057012203ec99b8a4f94be0d7483249f9832a2bc455e81030c0229744fc8a5f1882098c0d249f98c36152c13a927f18862e9c5f38b4713f22f6c0b8823501420f0c5274a5d957a2972621c61b24fe0ea4371835d0c360a942ae80f9080d31060ca835d17de2bc455e81030b72180404880fb266e09a48328a5d1872099a61dc88d07e612d44c74c398c022af431387a30dfe05fc2c582bd00d644545474a5d83e206968ad92b282072fbc30d8e950ada2c1c2e587e50bda149405d82a524fe041c08180f901f605cc1d58e1b15222dd4895803f034a31bc52e4c2b957a385a5f8cfb30ada17b48c28bf0982b117c4424b9385ea218a576c45b1343117c4d04ad7932e3a0a55ec45b10e9296601e81528f77186c38687bb0549292692192b2846305c41188abc8e472cc459486ab8c82173231ec63d06ba1574064871c8b2318ac99b457da2e215f44a841958d5630ac0ca85a70b6a16dc61e87230be209ac1348591098a138c275907d097205dc22a8c391ab610ba2c8c1950b6a30f42d38ad70b2211541638e1690d30c748d04723832a16d461e85a718561aac2fc861b0e461314271907d0c6a0ff425c8455039a17ca391c1950b6a30f42d38c2b0d5617e430d859108aa41f470b86c7058218d41fe8b2924fd16460ca85b50b4e30ac3558c3d17261b1c741907d0f8a118461d88690efd07362928c46832b30ac35585f9032a17c45838cf9051e0a0438c870d0b2207341ec84e3230a15a627581770945073654e86c71b01065661586ab0c36065462581d3188607321a5c9511491073630d8c4b03a2074c2fc9185039a15ac2f68523159a10d42b4870d05c60a1414a83b509ca0244978834b0b1a0154620456989c613ac0bb92cc839b1c6438a86330e460b3a0cacc2b0d562b5c30d8fb3187a065422a81cd03a6074452c8fb51f2e15a42b58523159a17b461e8ad715da022454e84b9086a172c56592f1069600fc9658eab211608822b4cc3d16fe1e843ad85fd0bf20d4c38c8569153a0fc4363844a94b32b5c6158fb3032a1154355861b230a29642b58523187a0ed454e8aed8d8e4aaa52cc5f90e320d8c38a8a9d0026296412982cf1d3e1b1c60a41cd88aa2dfc3d687250c36073493f41959f66186c3558c4503a630ac0e88aed011a0bac61e8ad717261b1c0ca8289058e367a0cac089032a15ac2f6852308062b341b0ce9b022d06561b0819518932b3408b4aeda30a311c2b5836307fe2bb2623c5ed0a462b342184c2b8d5611bc18686aa8d8f30f4363857d09962252355c6ab0b4e30ac2da8c3d188e385a524cc3b16a91aae615861b0c3e1aac23f8a491896312414283470dea36a2624ca49098a30ac6244c4d8afa21ea625c56f0ada0f649094a4998562b5c7d98c3d16fe1eb43928a49039b0b040e64a499f6630f43558a4896d3086c5b4821e9493187c23f8c2b068e1bd46e246ab9856186c3558c45068e13140e98c4b058205f4147828516a630f42e587e50c6645dc432876b0e2a40cc5244c4b98561aac2628c498e1a30f46238b5290cf) (q (ReplayFast.packedGroup 6 0x171a2c5c5e1053d148e8f68542853f0a84291829e8afb132c280456b8a422b322b0c23d2615155645288728a47232493d41a58c3e007409785a120aa4594022851d0c36148c83491a320ca07440d2801b1c162b348598b0e8a47011428e861b0bee470c1a48ba908fe256418e8ffd006e1b8c73b87af0bd20a0408d44ff8c320b8c5d244b594c225c2229c501239639ba1a0c4b70c990cb639282d28607119444342d58aee44f4232888885372cac2918af107ba4612118c231112a45c485c401d803a0a56118887a84ef42541ea844a846315dc43e4195857612ec0968450829f296c4378a5b10d901ce16a85c6803b007450e82a70c360dac0a782d900e6148c04485b70b8a191c11885091656131462584d5187a0a540ca8f892546003c05f90c2846300740a782a705b2148c2db85c50c8e0224039836b0c3e08c413b8f89060644341ec847f05360a540b98a7f09390c0e044856f052a11fc14dc119023a038c02d4277803a053c03982a705b2148c2db85c50b3209da118c01d029e0a9c16c85230b6e1714323859915960224039836b143a186c1af856b053609dc1188adf20fe0e9214dc4e3141509de8938abd040f18045aa414f803a2874153830313fa0994039814f060a192432589010a1230f42628e3309b206561b5912f042e0d02039d2ef00e5053e039801d157a2874300836b13fa44bc89390bd111a0fcc25a814e81cf4cec4424073803a28741b582a700e6021404682d901f627f4182832d053609dc7d8863f0c96159c0e680e7040e30f402d811d08aa0652103c473040d073608a8119086a11cc74d40738bf2007450e82a70c3613fc29185b71f6a2b2c2e585c50c8e073403980e701be386c2b68a7d0ad60a3c1948acc80e7191c2cc852300e620740ab8fc314e6085401f8ae1254501ce044836b00e615541fe8ae108a64bc41ea858c8aab0dac61e81bb026e1b1c37d83410a4b12a425888068a47395c4f6830a89ff007415383031cae16dc565830488a72b8497b9094839b11cc1af81cd0ad50c0e4f6830288a32a0c983444b87fa12e420dc58d017e128a1d3c2650b990d7672b933901210d063bf8ec70f8a0b0474192f506090cb656591bd05b20c12110c4af10f1085e63f8874838302148ec4195a25e15f485e4185a11a12c48c841038e1a11ac271407b8bf218d41fe85f2803b00740ca807b020605f4110817d08e6186c74a832d0b96085c2aa92010ad6191c0e6410380f6065400e8473020606140e8862b052a0a141d18339159a04620c2c195003a01ec08185b90b6e11cc0e083a7075236d452f8e1b00b203e406f8185012107060ca801d00f611cc2fc835d068202140ba90951c96106c1ce8c13159a03942128f4914ce40fc0e0441b832a007403d81031f660d0407d835d15e2169c30082c108e6186c1d5805720ca0a8408684370c8e129c2e6824f07be226c3908b9287bf195c3e287cb0efe1c9417a89a321c10d060ca801d00f6040c2dc8340820711cc081844b08e6040c1a0cfb305d50cb623981030b963a542fc861b17de15b43b585ed0a4a148c1d58aab15823122081c61b03a608fc2b688e9039901ee0ca801d08e61c34196807b0b6e040c0bd83df08d649f41d384e303a2157c7058635040d01ee386807b03a6172c20d821783a6085a196c195003a11cc19685b7068203ec1ef9109074649f419c931f03a2157c0d24341832a007419685b715e216e42d384730bf2024402c83a907560d4c1ae862b07be0d0498f83b501da2b0454e83f108a21c34300889b08be207c227d1ff089d1146300845308be1142229c88f234a133c22987c6874f11cc02b8341074d0f7e1ae862b266e17c45559064865b065400e84ff03a6112c27f81d31d2a11cc30d85cb0aaa15ac1d481cd0ed612e419683de8aab07440e9835d06be15845668b75208e1dac0d281bb0682011a27fc61b0ada2c1c2f682a5155603e470d44d196ea07c2103c5f90746442419c926e834b17e4705926e803b00740ca81a502fa081c110c5b50b6e040a103c1950442074c00e81a502fa0a3c160861b1d2a2b2c2e587e5049e134490085990c8e168c8458b2b1d5602ac55e84e5040e191c99382311fc617ca268c17d042f172c08180890a59069611081d1003a13140ca854b04ea1c3426885a70b6e18ac0818555157a1804313907d034a1e8c3d087ab111a226c3a9875b0ee240ac1f984af1c564064226821709fd1556042890108f23cc428683a30752191c59d80370b9a2a3c76a44d18442074c00e84d1011202342e5852da11638ca268c1950442007438681d30206112e2e5841b810a4da2110c01d032a2fbc110817d083616d4081441b803a08840be82c1032a2fbc30d856d1596172c127823f16ea040c0489201015616643238b2b157a13941188207a24e18e4392870505ea081c418826e8463148c0ad8a8101c6386a110c19517de0074262870d00f6169c081817b266e297c1a98abd034b41f4831888c820713ac27684791cc501ee5f78b070f764614595401d832a2bc4110801d0206074c55e8fb304ea180431387ad0e4a0b04175815d00f6093c0d28b9284433ecc3008abd0c4e1eb43928103003a0b040e9926521fa155411085a71c2e45245c94221a4ca15542e24207840e1fe20b6d28f0f8901ee30086270f461d4c2e585a700f6) (ReplayFast.packedGroup 6 0x168431985f70c32067437782e103fe17a42bd921d021618f6878886489430b8499482db09421c8c5dd8e9089430a9c0ff40cd800e007430c932905c2487c2d085210dde471c2aa8f7723a215ec2e2865f0b9a0b8c04880ad09a20b041a18af1003a168400391d1265228242f785ed0442033408880f9019e0484250462b85c2186451282db1f2602442c8c17b054915ee2f7884a8237215c08d87d08aab001c00e93290cad12860e986390e2e0ad2170c2e10b7a3f9217dc50f21dd030e00c80c285b317bc2f0927f0755030e00b80131d221694061407383ae08f410d403785f61932003c007003a01cc01b85a10b8a0a4c1ee8af0800f00742d08073006e001c3fe85c50e9a3df430d916506fe1eec26880fd15e211e40be829b8b220ea2003c01d0b4201cc01b85c51faa17343a6800704ce3aac05692550b423df430d916506860cec5a281b9254a23242508ffd1cee0e6c38e850c800f00740398037000e0a4c04682a705350a4e2d08fdc800f28942d085c50b9a1d342fb8f7d0c3645941bf835d06760b6482280071ffa4cdc14e863d154d00de039801d0b4200dc25e9069053e0a4c4a58e0b159a461a14fc00f068a0a7c3154293803a00dc1498656853f41a42fb85410bda179c2f08bf285271684834861b20aa459428e92d0851f1dfc0e9c59d1069046e635838106f22fd45fe40378c3e0074097807303a600dc2aa91bf0af617f4147832f02350a3e0e9801d0b4201cc14781b70b8a169c30f812f006e15544a586ef0a8217bc2f08b7b0fa6385c07c9010851f01cc00e85a10b8a169c0e9861f025e00dc2aa894b0dde150c2f785e11fba0f743e98e17058202ec152810b0a15046e3e981d0806f00742d08ba920aa14747268a6d0e462f245e9801d20aa0c7481b85b722ca186c7fe80370bee098c1068b7502360a3c5318f871cfd046e30d8ffd059e39dc4ee8281052612dc09c811b0a0a05fa0e9c01d0b421b1c00e8bd3003a187c097929b0af6155414f832f0fa6074a2bdc6b10af61f1e79d87dc83a745e45aa81d307e6471214fc01d0c3e04bc94d8723053e0d9c2aa91c703561bb43e9881302161f1a409c01d2536155439187d30b42148437780bb058227e23e9c46110cd1f1e87886b1217a1f1c3e991c4853f168429086ef0bc217bc14f82a517a60bfc3f7ceab1fb91b1e00c80130372352a0d2c0e12639030e7bb8b7b0a8101ce03981a5003a030c06ec33f2359030e06e81ab018645e436347e596aa49c44634221844212bc43a4221844222123e3c5fd0ae51b1e2c282eb9d9e2df206ec01d034a030c03985a10f8e1b1c2a185210bc217b43a680f901ba033c0958fdd011e075c17547c78b4215242a18343054e0332377c1d7249a463a371d21d1eee0e92363c5a10a9240d47bb4073834a00742d080730cab0cfc23986c680e71614061807322f2189c310c7a30dfe44522c5c2f511c107fe29081d7017501ce0ff808d011e00740d2807301861d342d085490a8640d41a185e116f6075c07c82eb85d60a9220cc10d075501ce06181a5003a0a9c039833f0832161622d8c14889f020c5c84419803a069489380c3054e01cc810832f22f207448e28b5483a30fcc0e841ff803a16840618fdc83a32e6c20c40cd8b1603e45bd4073a04228943a685a10bee15048e385ed0bce1784290858b148601cc16b8aad0b8a0f6c1d240c3834a0074939851d0b423df430d91650f7606ac06681d10186113c7bb87ef14fa169c0ff862109ea1a9445992431c6d128681f8bd283ff00740d285a11efa186c8b287bb0e9a1b8c0ff8e76889f037492b41ff834a00742d08f7d06760d0c1bf851d22ca49cc0dc8b45119229f420385b909760ed40ff844f2486231c103444f8bfa113c5bf41ff833e43f425040c3803a069406685a11efa186c8b287bb068614743a685f703fe16143f7894b0776195427180c30ddd1eee1ce80371ff91bbe00e851d0b42495c3f746a588be116c49840c381f2030c08686a5087a1b9a32ac0f90c360a8401b811b1156030a2c2c01d034a0dfc2d08f7d0e9a186c2fb851d068607fc4a583bb1fd649cc27187ef01f2449c06691650676195437783f10f8e24b45bf87a30ea628dc4cb90bd0b0a37d2377d26f21662f04371465581f20a8401b86e32466046a0ffc01d034a0744066927322ca06ac2d08f7d06760d0c197837f0a3a186c3a680750372270c4648a7d1ffa169c2dc839d022e03ec048811f050e02bc822824f1cee0fc43dd86210e6213d449681ff0fc913d68e08465238907fe89386390efe1c9437787050f8a0be40ff865509ea1fd40a382728feb116c40947e588be1fd42ce8b5b12611eee893892d03a72dfc85e87a320de47120e8c5a11efa0d0c1bf91650e9a0a9c512902106ba06e416c80fb11924cda066c1a5003a49cc8b285a11efa0d0c1bf851d0c361d342fb845507420e6c7fe903703a2074c2d38f77077606e407c84e30f7639dc91983f1019a1f1c4d8817f050a43223e3d15b065e24b45bf907d0f4641bc4cb47bb8d4a1b0422286e68f5f261431b8f6110191c8e2d08721a04a295c2a146fb88be21aa2f4c5a10bde17a2363d0690a8217b429084028b1717bc2c541a5834a195e43286538af621f2315c5490a860d145bd45238bde148a039c29d03ae493412e80728bd31484152924d1e22)))) (q (q (ReplayFast.packedGroup 6 0x11e450442d58a06085416a863d853e088400385850c0218f23c7c40509c204c4252477b98d6154c329cc7518c631cc67d463d8c4e2d5431e87a3238a44fc3a9865320310a3e8938601051d18f6424882f0b3a2d9a14fc503053e3cc431e46b7a2c225c231ec01d03ca1804897822116a9119645989708827443c8a3432d8c7a436c4b4429f853e1de400e8503042a0b54232912f08f20cb4409435d8b9a3f5476a876a865b0b0c196863885ab2cac480864715e2171432f8b8c853f0074897819526f207942094215803a0b541ae85a10d6e140c16a835d01ba08544639243003a001c5769252834b130494b833f053e17b40d28b7a842b0d7416a85a1003a085435bc5c51fba0f747d04299899e0a6210ac585044208522b6c5c50b4e268a1aec01d05290c0e848898285ab140c00e82d51656191c57889cd0b890b5616a801d0a060c0c22a835d0461119642e857710bd0d7694b833f047614843c791c6846344bc1184303803a22dc00391b5051d0b964d3846513790b562c282d485b3241423288fa85ab001c00e91b5224e0a3a10ac1d32179079616a8303032b44f444a401d8a06001c00e891d0d6d007628182d91e62140c00e81e524e6065400382e70c3e06ec43782af1aa2117c8c841958a06007416c800711d206520f2c8811026180c31387a30e2233f40f088fc832b0aec26091ad01ca2b7c0ad401d800e00747d9870d02fa16d4281891d05c9007616c8007003a16848b281ab03ca171490d8455032a1c8a0f2c01d22ca06ac1ae80070166161489f41dd8b4217dc72a401d957a00720cac5a720fa13147d0401d8a060b64798801c816723bc25788ea803b0d74921801d10de385c5bf87a30f5a1c4439281dd000e1dec41d81e511bd007600382d911d20d748ad81950576129c28181bb0ada023c2db835f17de0bbc2e285cb1f22004405982150746007440e456d81221ecc27585b9221a12742f185ed0f4e15b23d9c0910b7215bc3d3c2490f4d0d7616c85031e620d72208c00710a90d761ae800708221ade2da870d0d6e0b96172823f0b95104620884f510e62bb2208c7e5225e219a1aec0070a06247447285a122ca0b64474837f06ba17142d38195035624c43d989a10822226a3d9c4f50f66384c8e68ad69263001c281891d11ca1f968b2860103561f9248ec6330c2e48042da870d05be19042e58e5706be2fbc746933291fb38c441d48f78b963e0c2b748e9810e021404482ef0f4d23968978abd10cd236e40884b312ed1fae49184b30fe518f631e88f709621faa435c86b0fc122de43c84b10fa922ce259880a914b38343d68725167e44e4907489b88ca241a439cabd217921be003926b10db001c934486b800e218c44d888d030611945b688549043476c708441184de1c1489f84f50c710b66281841124e645940d582d9000e205489384a7268e44fa40ac8eb09661fa23bcc87509661f52208c779082220d229dc81510422672208c81310f6180c25381b10a76104443a4779a25e1de441a4867800e42f45aa860310a91de620985030ef211ac8c5879588be22523bcc7951cb21de48c588868ef31de48fd87da88273b0440941af8c0606bc209470b90a215ee41f855510bd0a3e313828f0f45140e281886489f312dc27c41af917206bc48e44f98bc215ea209c8b90aaa2472128d231025d06be0f08e0905861c3c38987111e16094472c870b0e3e09c40d7827b05ee104c27c91b28ca706ac8e445038a06194a42bc44b176120962ce88b68a07209443243e389ae2d2c33243e188d238343d687250f561dc43018e6f030612c416482cb1f9a140c1f183e11d6d212e6589033183e0e146144829981e30441c08daa904b11846269165035644fc409c007108d1fb6256897a8fa7189c3d186ff16aa166488a8d028fa348ec1a447758dfa1c1c13c4723a27e215238bd13f11f91b1e46d88f70afa1faa358c6b1096612bc41246b18c02074232bc24f0b4e46e231ec4b30fd917a617386c51b3915560f08cae803b04441824007800e00742d086550aa915ee2f684d70eea2c72250c2bd13b90a265e58a290cc101ce78e807283ff1864153829c823700f4020815a819b14747fe831d234503261448116800f001c00e85a10b8a16ec30c86330bee03340d5811b0a7a07fc3a6833b0be6032417184d1168a101c8a2822105b3074c71b40c98bee18cc30c853d0e9a17cc2d085c50b760b8499482d9019203bc472927f14110b6678282a483ff033408d8045003a001c2d085c50b7618648e181b903fe199417184d083ff033408d8045000e00748e181b90b4217142dd81ff09fe13420ffc0070236007406680452652470c0dc85a10fa646fc30f847f04420b640428e9b03fd0b662e285bb09a107fe0bd8e8521d5046e0668007003a16842e285bb05c24ca430c86330bee40942f791ef023607fc17185cd0ed60e920ffc5a1204a148437781ff0bd2041c16c411b803a40942f68007019a16842e287d30236197c2bd411b800e033400e93290fa612842d08ba90af60b8c16090250cfa18640d582e1157e18f47d085cd09a2142412786ed1f362d144e1932113fe046a31ec007019a00743e985a1175215ec1718619157e187c23f863d09a22d1231ec007003a4ca4812867d0a3e18cc2fb8619243a18f22bdc007003a4ca4812867d0a3e) (ReplayFast.packedGroup 6 0x113e20883e2856f130450180110896048430186230f461c4430f8411056e22ba225c3fd24f2425220fc011125207c626081f0883b46b419787771f460374494400d8c0618943d186ff04e24d2c016859b0a263b340d6841d18f21e5c9a98313001a1cb42308332883b00b431287a30a263b340d68797016e0c4c4ed89e081c303a40708b7a88230af4260825101ee1ff419f894b036e19da205c4b11f190fa642e883120610f8e2ce88ae87bf166c70687a10c0606845aa43b987e643da1d8c59d26a10bb649084a705d90d6628c85ab06b2155a1afc5190b5a4ada196c63314650c863d186ff0f424674306401d803a201a176d13f065e14c45ca422f812a08ba0a7c14f113d029e0538b50852b117c24741c58bca0712148c175026d09f61908b7884ef005c5404255852219a211ec59b228108de25785be845f00ac53a421385722a52101c23d145d08060518aa08017059400541f18c521e8c37f87770a262e5c7d141e588be1fd20edc44b076a02345ef827683a300448ad8f8c838b17c41f192de83870cbc7d141a18a263b34205867e832b118446c415d8ff212b449d41038fda202a032cc7f088e12b44b6401d89522022008c01d0a0601942d1865500220a5207bc33f238d004600e836b00ca168c28192591702152c2fc80070c3e0abc00882bd098210742dc886f05ce2e1c56d80f6802300741b5861f000e0abc03285a30a0649645c0854b06da21bc1738d9b0022040c2db85b901ee08347cd82011f062dd49918c8b1afa359c0ae83b7013608bc7b58d9881ef366c2d181ef13da03da081cd9b06d60db42e588f71b46096c1318f9b04020d7c1e28091191635f40ae809b04663d7a008c007003a0dac5c082e710de187c1578d51032a27b41098c8b0052366c04d82031afa00442db84d102ba152c0f781031ace08bc12a89bb078236648868d968207001c00e836b17020b9c032850310de187c1578d51032a27b41098c8b0052366c04d8601002216e42db81ef06da070c0ea85670abe159400c81a11b2e01ec1da81031b32367c0318445102613cc13e4195802216e42d38007003a0dac5c082e700ca168c281925910de187c1578b871b36152c2fc89d1032a093c56d84a7110218041ef419583de03de6c7841f03a2029c6b3818f01ed0046003801d06d62e04173886f0c3e0abc6a885cb0022001c00e836b17020b9c30f82af0a0621bc6cd8da3078a172c131854b032a07c40378b751ace322c0ae823703220ec2008c25b1b4600440e28f911b3244342b741cf8be217947f08b06838b00440f681e481ef08a44f4406581ee04f400e85a303de140c1b680070c3e0dac1578411089e17dc3fe894b002e076454083b903b6023c04683bd23a20bb41678351039e07140d58f9b00ca21b4576872280cb366c645809b00ca0fa20e2c007011e02341768527238e16141978007236a189c3d18753038a21b44498938838b0db46ce8d9b1ace35441d081c51819076e07b8503003a113c3fe836b0b460cb426885cd1faa076c09582bd2462252c90f8179951e05440bc444f88220a52196c32d08232af400e81cf049e10742d38b8106d621bc70b84110d06218a20fd2e703aa065c10d441da2c600720f8c5cb003a096c5c0836b000e4b9c0ea8019076a21bc1738d991b4607962c78d7c82f317b42f785e1019e05ec0bc866483b73e6c91f41d1997e2da207bc01d01ee021404484d081ef03dc046801d0b46074422a85851c66142a0e8c007003a140c07b81cf049e0654003801d0b46140c8e891b506d6189c3d68725011e076c04682ed06da074420890db11c1074630f8007055e21b470b8b531a5e359c6cd80a5046e1c6a0e7c1f10039065604785a30b6e2fbc2e58acb03aa28ac0e740f7803a140c0e881e5032a113c20e8503003a1ff400b83b50f1e11ac00e85a30a061ff407b85cd000e007430085850c4e1eb439287ab0ee21e8c3a9861f055e093c10691c7243e178420f82c10b15107e197915b0b0a140c33284c52192034420f888512461404402444fa29e2c220cac01d03a207942818195083b13745784195803a168c900819483a30744196c01d0b463f720e8c503003a0cb425a87fd002e252c2fb80070c02168c30f905522ca0abc1da832f035607440f885c508f22bc41278b751f22169c262817b127a143422790c9094e034456a841d0ae615dc22d8938883b3a0c83e87c50f961d4c392841d0aef339421f8d96883b3ebc20e923883a30cb4281801d0ffa003c0378007096a45940d59055065e15dc12781d115da1ac438b45778aee16e42e545778b46069c57e821e83a3449c0e88bc70d4907463008b7f03a21eac3b8913f0d8d12d63fe800f1296168c15c826116be01bc5d6432d803a168c28180070c3e12d4157832d03e2171423c933d15e22dd40bd8e2315d2047456e8057165e03ac56a83a2865b12d455e886f10d6385c2d3913710de2af44358b53000e180431387ad0e4a0cb417a88730996438225ac36b003911ae3fe9231002e0ed43c784c283cb168c5ba89c0832b06540f28577096a1f6a1aec72f11c507960ca81e50c3e209c59e92d911110b5685484e484631464688421589c22a7200ec215003a140c11880dd052908c6281821508d60a7c00e8230853f168432a42158a06085431e829f0b420b548e8801d06ba)) (q (ReplayFast.packedGroup 6 0x370a172c63509762772074c34501d22b82169c401173d07c64be84a9130903ce31b80f3003a102c0f842cba1a625f2162c91321a624aa15bc4ff0c3212dc26b8b1d138e0f5c1da8b4d002e04ca13dc3fd08960c7c251423b895a202211bc7d903e312b444741e38bfe17f417241df8c02452a0e2c1e3058906ce7f7875d04e100360068846835f00445c541ad8c0218920d1c59b11e105763cb850f0a8d050e7e18c0881b73cc409740d396ea4cd404840b78ffa0942032c63700c9027e325864920b1003600880d3001a027c06d8143269606ac22a9035269606ac8b285a10c0618943d186ff04e200b43d087ad0e4a187c90f85cd0b8a152416986ef0a1e0c8c1278bcb1f7a0b2c16482af0cfe0be46d78db71b7635d405b80a5062e0f049a68ee68287180c31287a30dfe09c4068934b0356050c0f291fb1829050e22a80f3067e28fc2198647250d03ce23086fa81b7180c06980110c4a1e8c37f827101a2027c22a800d0c3e036c0798f31055e047c08c8fc3034503ce008934b0356459430186250f461bfc13880d10e2203cc828873081e704f422a801116d608ec1f890f708c206ba06dc61f057a10442c284bf1e62094204fc01101b6027c006934b0356459443a92d90772203206dc0f3013e003479880d300224d2c0d586030c4a1e8c37f8271097e04f4293861f04a2459415e814316aa036c20690f70af503ce079809f224e003430180d316aa1674008934b035640d48b286030c4a1e8c37f8271005a1684293861f243e471c28783231e7202dc0ae83b523a222944964193958e06ca079c00d0b42180c00886250f461bfc9a58271035603cc25384bb16aa4a642ce81ab206a459401685270c0618943d186ff0c3e487c2878f39016e057615781d91b6e35d418d841c81e7003404f8011269606ac81a860302ba487c2878f3901e6456c5aa859d03260fdc45e4193a43e179c25040f384ee03ca0aec0d300224d2c0d591650c0618943d186ff04e204f429387a10c3e094415e81430e162d5428c860d081a036a0a1c011238a0ee438540f39eee471a04fd2ef0286180c06980110c4a00349a581ab01ee45940ae84a712a21ebc28c8321065e180c31287a90efa0d7c9a587a30dfe09c401687a10e0e1cec079835706b20e6404f8f0282bb180c0698b5500224d2c0d5800d22ca03dc0a186250f4205740c981ad130a25e428c83f70c1906b62ce86030c4a1eac3b88501098e0f844a741938ffe202440688070a3211720aec60301a6004400686250f461bfc13880d10972280c22581210c0618943d187111365050e00880d3001a149c204813d01b74d2c30186250f461bfc138802d0f421c1c3888555058626cc657827b0172064c0d986b301b50036008815d028600340c2c45b12e1050e0ae80d3035a07140f8801109de050c301846516a9050e30186250f461eb439287110b3606141ef8b55095a050a0e2c60301a6004431287a3269606ac09e81850f5a1c9438882b7057a168c0ef41ad835a057400881c50c0614ec5aa81f1a2d64b6488c41c58c0618943d18185224a441a0d6c1ad0c06034c00886250f5a1c943d18711269606ac0e282b70b320af40ef41c5835a0574301830316a906b609e8011030b180c64e917f006218943d185130dfe09c40d68f3907be0fe41fd89de81e70b2c079827a82bb180c00886250f461bfc11b815d030a107c87d8b8f07d230b20c2c0110389057630f82af0022057411b80d3002207c415b86030b3632740c2892083e300440f882b78aaa20f211bd2ef0022071430f82af01a6004415b846f097a2e3c1a58921046e17a42838102846f180c31287a30eee08dc3d042b781a6004419682ed22e2180c00886250f561dc43d186ff04e22d54068844f03de0ada227c4731762446488e8b8312f50bb600882ec865b0cb417688a5131d0bb630186250f461bfc2cd82ed22fd107e008800c87d33dcc081434b88de180c00886250f461bfc1a5827117663ce21a5c587195d0ade301834b223a0f8488c41c5801a1e520adc1c50be5034e00880d302b6187c15786030c4a0adc49187a307e61ce215bc5a117b2244c230815d88de36f20adc15d02b6004430186250f461bfc15b87f923f624ca15bc59b0fd624820aec0d302b6057211bc5130a6e405433f415d8022180c31287a3097a11bc11b80d11ee610dc1978ecd02ba0ada11bc603194d034e11b815b07d2149c00886031c06188c3d4877d0f461bfc3d0826f03564594069916f1f1d034e138802d0b3a244c49587f30a320d5c30680d30ab60fe420ecef9269a1b5c0d943e98022180c70186230f4645bc15bd11f0efd08de0ad8011046e0a7c30186a50c461e8c2d0916f0d4a180c20e8922846f056c008916f0c0624a42cd8f8e82b708dc0ad82b7171e3cc425f861f025e4ca412882bd0022206c1f4441d8ea60bee1f9901905f61e5a1f4c3b90af50ade5c7885a82b7056c00882371e62180c204881b0c461e8c3bb89291f4a244a0adc011046e3cc40ad8b8f1035056e30182b71e62056c31187a30eee0fa20adc923097e0af40ad806b13c611bc7d38a76856f180c5894237924e08dc00882b70d4a248c25783f30c061f4c87b892a846f249c15b8603002224a42cd823712450ade3018011056e380c20e90e6856f107c07286030c3e113c5aa82b72305) (q (ReplayFast.packedGroup 6 0x1ea43be82170589079e5668ae0832b12c400e407588be11840d98800809f01d4059804f0022079c0ca845f07ee25b415b896e83cf013c03a80b30c3202ec00888e10c521eac3d687710e4a079c15b880508a625ba0f3c075002225b41fb8195a1ee25ca03ac04f0166187c03a912301e70adc032407588b6004431487a30ea601d2027c04f0b0a45e400880bb009e18943d5877101e623844bb896f0afa2012079d1790022013c31287a30ea6449c03ad1c92031013e8bc804f0b4a02ec00880f30c4a1e8c3d087ad0e22384c3928319032a0ae44b6828f12da01d42c381e6851f02ec14789352349065622a85f7068212dc0ca82171202206a18cc45b01e50a3e7d7824f17a506564808194842f412c5ff420794da045a079d1c7002202ec10380f30c9602ec47089771d424aaa103d179040e1fac3e388db0b523a62103c32f252a188a0f3c3f70cfd03ce8e3804f0b4a40d4079826316762a3a079c22320062cea03ac99b21fe2062027c0bb0632081c2bd80b305c240d40f391c700ea16848e8801101e611543988577009d081e103861f12b20a3a079c0f3224e3e32079d12709ea03ca103c31901660adc008820708ce180410b42078c3e019400880f3040d0c6605d82988573085c2fe85ff11b620ac18c89a6842f085c7c742998b421fbc5e941e383c613d47c740f3a38a15642f440bba2ca02ea070c5ed01c24c7205dc0b3017603cc5e982ff0b42487c8e390350dde178428f834317a2006a0eec5ed0bce265205dd165017602ca079c0b301e60b6c8b280bb854e02ec15c40f38c3e04bc0ee826101e5084e42b8bb117ae0c7c0ed40f3816603cc109845122ca0a9c2d0827b03ba0a6417e80ba8533103c99183050d4a0b0414c4451a5de084e079861f12b203cc23380f308aa0654008850d094e43320eec61f025e02cc0ee80f304264bbc22a840f04f600446f488570d4a4332207c45f08c2259a14ccec70ebe16a414c427b88d24702109c61f01e6256405980f308aa3bcc325850c81e702cc0798b4101e6080e30f812e839b12fc15d845081e745940794193a4662dca079cbd304c203ca05dc3050c92487c10180ba81e702cc5e9819325de00442d08549054e09945c48e9b01e6109c216811e81e73a6c6de842108560734579827b01e61a0c2f4419397a609848e38193042629b45e9861f04ca3a6c93042138326470c5e980b304ba075c10982fd0176487a109c5a1065e02cc00885f70682084c18282db1101077615381dc85b318fc2fb8545013e17b42f78105127d0b4e59384ea85730a9c18442138bfa3e2c3d187530ac9077615c830a83270a9c059c61f032602cc00682bb0ba105762f182d2816700341b5815d22ca155c059801111520b620aec00d02ba40d4109415d832600340ae82bb0c3e17420aed1650b4207742ab915b0c06004431282d9194e1e8c8e284f50ea619e4197840f02b907760c984bb001a18d40ee45578326155c15d800c8ba3130407b82508aaf16842fb8fab2445064e0c9855711d6003435985d114d11ace0c987790aae064c8e28011124117465128b3b238d155e22d85568ab3035c2ac45578326155c40a80110ab2035c3f445598ba23d1c31145578022180c65380d70fa90c6606b8e6683a7035c78f91fa8327459454b80110c4a1e8c37f81d3001a07bc293827104de00b43ea887d26a62d7c31287a90efa169c28c90f70ab2155c18c8191032511a6234882483a700449779165152e22dc0e98f8e8d6314644e546a588c2258a258c4b10efd1a0e4888af3022915962b286798b3a471484088bc88cf209423391c481fb186407e467786960e94432466980b2282232acb7b077506a62f981a91c1503f617180fd054918f604683b48c1b390c13389c08bd316743f145bf843a0d2a2dbcf0b1e962d92069c5a301a5163e2c7887885b33e3416c8f8e895b203c256897e8b5b183c305890c8b5703fc27084a48b1f12a443b458b8b0a226422b888a8af7168423c85cd1faa47442bbced50ed628222b9c82308ae205a2b7c64916f6151a001cc691956000a2b3c65d153904de09b817502ee19922b2c21716c5072601181c88abf25cc255897c85b317fc30182d881e703cc7c6437d86fa0b1c36445559dc217122a7d25b21b114fe0f088d48a6f023c880446b8c6a3ffa1bec9450586241a14cc29908d50dce1b9837d0a6e378c1bb8ddc86e70dcc29f453b92e2167c45d437386e6377c1bc8dda8a6f0e0c1b88df08a6330746e9837b1b99141e9ab821a8a0724e4268c2c7247112d624f84a50c8e445a1a0c635068112c6256848f896225e214cc299098e26da235c2991379113e33c84c7135d107e4e7878c883b18d4860440d9a820dec69e43e9881a0fa41ca8389071e3082208cc6b17ee0dd4634800308220504654441199720dd465d440d87d210341c583831865103661383911bc50fa61f4840d070a0e1c61a440d985e0e346fc440b8b4214842a343f987f230221fdc3fb0aa2154c6d843fb9ad6153c6bb43f99ad60dec6b743e99bce377c1c98c2287c33e44756830687bf34e468f8c911476309a1ccc4c71cf50d7e0088dbc86b302740c5434b90962a4a196c5ed0bc62082191c6df0d760dbc36043219052305c6dd837b1b5d0c6e5118ee122750c0e0478f3e85df05f40cf808f05dd0bb66d88d770aa6) (ReplayFast.packedGroup 6 0x2ae2101c1b1220907fe1f9860b1ea907b6045808d0b81078e76b83048387177c86e41b38032437a0d4c52706d6056a0c2c52702b706ec03a41038e4e3d92079c525046d02ee008801d0356166c29c401d80ea011c00e8929101603cc4c1818322e2078c00380bb131e117c3b78fbf098a2762079c01d008e056c23281030c6a078c07980bb803a011c0f1800700ea24a405d880a82b7078c023801d000e202c9778971030a156205dc0bb1efd03ce4c7861902b502ee3d187ad0dfe1c4439281b2803b03cc05d81e3000e166c0f381a9038600720f3c00717150076247801c81e74bbc05dc1e3000e02ec893859b1c723e34733841510e902ee0f1861f0176079c07988da83cf02ec0f1861f03ce204415b859b088d079e2cd8e6701ae21d205dc1e3000e079c31b80ba83cf166c86641c3842611543148bf90f4603443bb81c282b717e41fe84f902b5078e03a800c83bf3e3c2e7879a8387070c57041d18972112a0e2c633176d03f613580fc835312a411d4195942e3a1a0bcc607143d05c67b39304825b029438d412b85b607fa07dc2bd163d03e62598bae81d3181c51a40e1898a2cca04fc269128501ee0af857480eb01d4008809f00f6168c1308ab300fa0b7c5b88b5e80f7004403d80c9a65e20d204fc36b019201ec04f81b110690326064807b008e44bc45b932f124220ba064d2ef00f61de453587cd174620da03ac01100e902ce22a8b9880eb2204059807481771de486640b384c2168c58482c11ef60ba204fc2a71ab101ee023887a80eb0044023887b00ea210c99788a080eb485c41a4073845a0f9202acba10f39013e15e82e4808f45940278055008e02cc81a8073243e1ff415e85a505c248c48e880d3025605e2039c04f008e01543fe9035243e169405d80b30bc217bc2f682bd00e603e448a82a51f6e027a02ac04701ee471c05980c90c32011c1a1832f00ea013c008921f206a17bc03d805508aa487c2d083430dde16848e885ef05c22dec07e809117a602b450440c980ea011c1a1832f009e004490f90350bde178403d915b03c6015203dc5f704ee1952035c33d068a419413b8b7b00f5011e064804f008e18cc5199035057a1684547806b1a95011e2d0804f008e03a4070854681d3011c1a28075009e02cc06486190c3e174407482e103d202ec2d085f7025a11545b585ed0be203ea096c047009e039419e834500ea02cc06486190c3e174407482e103d202ec2d080110bee18a43d1871120ca03ec2f6852116f62dac0eb8b0f24fe048416082b481f7039417086190c6606a42f9842101f6183488886dd050a0462074c27701d22dec2b7807b067a4192023c0750b42011c0b885470a1e187c4ac81d1238220942ce88c308ba22f202ac6291bfe0742023c0c901660b842d08619009e17dc13b8a1508d605c42b788ed01c604b40a6809100aa011a0b8c61f00ea013c06480b308fe256417081e90b4204f40088d4b1ac2362c01f80391932234461a40c98406013a03ac075171e013a03ad1c7009e01d425f85a1016614ac31984a101760044197850d08aa18a43d187530cf21dfc06485ff0abd032631487a30ea619e43c28f8f0992157c28c90f70192169c7f285c90582093c83d40c98b2612141f9896c813f233410d40638136018a03ac04f097e16842e28fdd07ba1422027c07508aa027c027801101ee084c3528b8a80eb071405980bb009e01d42d0809f0c3200440ca821326460afc0ef8bfb05b1027e05980750c32013c0088599013e115407b82e1038a09ec06485ff21ee329c1f880d1086610c432582168193117c4c2409f838a01d405982e1009e004431487ad0e4a1eac3b887a30eca166430c80bb0b3a05c406481df0816151c0f681d70bde147c93f81e7159a0b0404f821b049e0bd449387f3256a24920efc345067a1084215828e8193166402780c903bd0a3e17086190c6617dc83285f30a422dec0eb80fd161e04dc50a820b96ea2f4a064c0b3009e01d407b81c5042618642cc82e10176004431487ab0ee21eb4392859d02e2085c325833d068a1e843ad863320ca0a3c1f880c9100e202440683990ffd032605980bb0c32004431487ab0ee21eb4392859d02e2084c319859905c2085c325833d068a419414784250bda04dc94c80c91b6633142c4820b1afd03260598619026e17dc30c863318de082c10e80c9035103ee04280fb06c10a3e2fb85f30ad610c210bc3450c6617dc91885070846492a0b8c3e302e21f8a0e2d2ef009d06563148f8d032a1e8a0b8c453238101d602780bb0022187c07b8171038a45e431287a30f5a1bfc3888725081e01d43c941df8a8e102c2f6851f080507160b8804f01ee07142308956838b013c07b9179097a05c422a80bb0022085c7bf4171809e03dc2d080bb00220a3c0e28171065e151c205851f1312264c4ab8357052a079c4c04171a2f2188c3d587710f5a1c943d4873b0f4626244c9892f1022255c1d8839703be14047378f9902e22a2a0e2c28f009e03dc05d80b304ea004415c91790c461ea43be873b0f461c4437f832f132624bc4ab826f0a320e5c1ab81c50ab6491439e42b98b42151c2f68ace851f00448bc86230f5a1c943d08e130f521df43d187110dfe013c07b80bb051e0b143d881b310110a3e8bc804f097a004407b80bb08de188c10bc7a11c26))))) (q (q (q (ReplayFast.packedGroup 6 0x35c40628c09053a320c6958d6f09fa02ac6b2812d06f2024c0428b371672014c6b583c1033e35dc11680a7087e2a7c3a28cdf0042008c10086f7090633046a38d6702be02f414b8d0d0f7a295424c80b0833f35bc0298d6b07820a74641805d1ae203146048d2b0156359409680890352359c32f890f1cc6067a0d4c20109d9014e2448d6900ba35c40628c09053a320c6958d6f09fa02ac6b2812d06f20c74514854b1aea014c34986950df21e043a787990b02160c0538d67000e06a46bb865f2429122602e8d71018a302414e8c831a5635bc27e8379065e01ec1cc86950e9e0f3c6b683ab0e310a7669580c51812007c02e8d71025a0de46b784fd13de1a3434a8f370e9e0de46b78093010a418403083e719820efc29542278a023302062c05d1ae204b41bc8d6f012602140548c831a5613f40628d69044e04f40a381411982343428086ad020735b424083bf02060eca113c0a9190635bc0628d6900ba35c469584fd06f2024c85b8a070d41031611380c51ad5089e6b78d2b0152320c02e8d71069a1d1c79b90611982086621f810119bd071e0a08481015f1ab4686405d825a35bc049805d1ad60f040578c83043234ac1138d6900560a746b38d7507621d243a38f25145a3cdc35e81c707f61204487429d9a5602b46b283791ade024c11581631ebd089e10c83a106f2219210cc0af190601746b58c091ade0f041bc80931d6a2aa2104cc831812007c6b783c106f2024c20f869b0e861d241f384ef1c8612040e3c093010a41840308aaf0a7102be1bc80a9015630246b280531ade04b402e8d6b1a5602ac6b283c106f2024c044868b0d261a5439f86f90e9e0fb42778d750f32359c0cf864f0cbe35dc1fd85b280f702a46048d6b015635946b780931aea2c0c0e3869480bb04b41bc8d6f215635a46ba805d190602a40558c091aca2c0c34982190f0235b4972854b0022160a02ec12d21560de46b7809300ba35940568d2b181202bc3db8d7700f64b94078d2d31ad901ee6b48d6f1aea04b41bc8093010a2cdc59c855d0ac629046b683bf07ce13bc0e08e431eb2197c240849900220a746868fc511ea01ec0788cde815f107c3a4405d825a017459c8b370112093c104839f015d082651187150ac6172a096cd6f1ae604b40e4c4f71a5504b66b981c9190634ac6b78379025a08246b783c309f230240568d65044e358c2ac87471e6e41246a38199197d107e1bc841e841335dc1048d65015a302469583791ade1e743a4841f9e9a2aa2104cd6f06f208b40968d2a839312246b58d731a5602ac6b28d6f06f2072420f8d62839302a46b780870a8e07241048b58839330240e48d468a8f1a543a783791ade0f0c2ab44899ae6151c2448d6d064a157c64180ab0ab5157e6b98547091235b419284f9181202b42adcd65045a2d3c6bb44f99ade0f0c1bc809315120de455444899ade0f0c1bc85590e921d1c7a68a2d1e6e12246b280ab015a13e4641448986f235bc1158d670ab6320c2448d69155203146044489876642dc2408489027a0a44686455b86f202a40298c088ab30de46b7855781260f9a2a3cd2b1ade35cc1e1800b06f235bc0498f6486f335bc044836d06f235c41c183771ad23e746b54539998214ae2808d6c86f335bc04483791aea0e145a18d6886f335bc6b583791ae914a60848cde8a4b41840878cc08a0304f40a08d0d017e41d2123c2471ac513e65548c0889eb232470744ed8e8a425a264ca7114de1932242c1e10a321c3c32b8484896307ec79986ea84a30fd406b90f2834b13040d28250883f089c096441d813a2792206c41f07d10dee1bd8ab680c736ec76c8db700c6323a191c021153d09862f685ef019d094e206825307020de460242539a760e4c601424d8d9e3bc405c812903d71204271408383764c3c59640198026005c00c86330c6a094c20e808309921aa40f582cf0d8640fc1738ea70606233495186b905e2302c3538e9103de3bf41268a63155a1b9c7868f3d07923ae20f5c6350026005c00c8e4b253a0c8a041c013083a22ac009841d003212c426486a90c6a179c2ef863316623e047d6903f01061a0435a8e4b0e8207ac2b8855304c2078445c44c98c763e447e481d48963004c338841d8c66016c0448ea50839092e28e861323463a8c047824b06c6438a254d2bb0f61123e2ce81e10f0609c2242c59d0a5111a648f896112d6200c09190ca88cf45e496d4465836e06d400d440d881a301a0f2c1e50ae50b4616888ac87af16842e28fbd07ae46c48124459905a279c3fd419b83362712229c8a721962182228c8a310e22d843ef444b8b4243d41da91d507ae199a223c0a507d910961e38f28838f1d3c1d840c98f763df2059c0110192071c05941df808a00fc45f40b3971e03942c7859b03be02cc7c64403835200321f1cff30b890f3e1df879e87630dbc1f74399804a01349a0809d1a590e5e8ee819c86530ca4144437b961a175a1b0d26924d50d0e1c9837918310c665fb82d906f631aa174ca231dc21982172d0c90a810b665228d05148a31b465642c58bda433c70542b99daa3aac2764231932208c446242b78c3641548b280cd008a4b3a14ac67d1d261502147c1d723ba0f3a135cf410b4e428c15940f988ae03e211dc0d7111508de5ee84e51f25080e2cf8202842f11640ff416d82da) (ReplayFast.packedGroup 6 0xc5448b4081a6821a2c78388b10d2a1d3c0128023044a02040578d67088e13dc6b983d917c502be01182c90f724c0409e814119060814759407f9a56041466f8161021e30246b780a500f60db41e084451ae602bc68680f10d363ca403f8d6501962a14641407f804601fc1158d7714c6359a065c10f181234ac0828cdf02c235bc052807b088a35cc06580af06da35d4197844308920d4c23e845500be401c3458ee914ca05ac6b6831f09264c0c24b92e31f8d05ae11092fd0a9a3d5433f92d7111503c60b58c08815f302403d836d051a05dc6b6816b00461d24212822501220f7405740cb9a5635bc0878c09014a01ec1b68d6926821a543a783ee81633d24641407b9a56032c0878c09016235a46b7807b1ad235bc9a086950e9e02741f78d6b0e3203c20c4cf4d200a35d20b8c77504e1032e6b8805f12b202c46b480231c52032c6b782a309c6120460493410d161c9c1d98d6d07aa496c27540cb9ae635c401184390e6635ac1b383690c5e004c046861500b64362058c0b11ad6032c6b88171087235ca0b8c0cb00be35c44ac80b11ad608641e6854e8197017c0828cdf08fe02c46b58347088a35cc2d0916d1eb20f747ab8fdc8163017c02189f680bf017c06580b1023904b621e8a131ae502c605880230545032e02f8d711ade032c1c880ff82023022065c05f1ae235bc05880cb1ad604b46b984f301ca1c6407f412d94362f5c72040ff9ada35cc54e895f21da4b22065c05f1ae235bc1bb80b110c903161a68d2a8163017c318829f01ca017c6b88d6f1a5613f44c380bb130502be3db8d76815313f469540a78e3235b203dc387021e302202fc473085635a46b7840900be35ac0878719181235b41c3802526820c44807405f885635a46b7840906de0c3c0878c09004a403c9a0405581364df403040298d361d245909049156a07bc0f98d47048e35da011c023190602a460480291ae634ac6b7837900a728e48034023805235cc69581651ade13dc1e1837901260f9c3a586d3030e014c6608d2b0046021409e8141015d014e6b780291ae634ac27b83c306f2024c0138147240a0182011c05300aa34340118c8300bb050469540238052008c02a90951a1a014c09e8d2b027e330406084d280ab014c09e8023010a4dda029cd2b005235cc0b28d6f09ee024c0c380291ae635bc1bc80548053008c1bc8d6f012634ac09680291ad2017c6048399004a1a2c346869106aa3cdc36980b11a1a014c85b92af030e320c27780ab1c86359424082f30252359c05c80fe80a700a46b4837900be30241cc86950e9e1a4436980231a5604b46b7809300ba320c0558d6500a6390c27780a7031635dc179890f1acd014e02e8c831a5602c4686813f1982008c06080291ad2017c03d837918120e64345872700a635bc24083b31ada0c94269842917ad02c60148d6906f2017c60483990d161c9c02980231ade02140658135216a031202ec0291ad20de402f8c0907321a2c39380531a56008c6b78085028201746868d6d019604d424083b280bf014c0148d2b004602140548c8300be05040a38d0d1982032c09a803501d6043c5eb405f805235a46b780a9190602b46b28053004634ac0968379216e1a5c35083550e9e2ad46bb805f04aa2d2c4878cdf15a2343202fc0ad00a60de402c81a880a700a46b480231a5604b41bc8d6f012604f40298d0d00be02b40548d65190600ac85b869d0d421b4c3a78ab51aee06f46b3830905e608ac0c489130ca213f41e08d71073e35aa02fc0531a1a04f40148d69004634ac09683791ade024c6048399004a2a8c3458691255e320c1aa86d30156061c6b284ef05e6390c6b3848104aa04a405c8cde80a704f40148d69004634ac09685e50be20de46b78093010e2cdc0298c0907322a8c7a68c83015601ec0348d6502e23f4c6b18d6d077e2c5a029c13d005235a469583791ade024c05680a91aca320c85b80b10d3e1a8437c874f156a35dc0de8d6705e60eba014c0231a5604b46b7809300a6302405680a90072359464180291ae242ac6b583c1033e08240878cc102a6009c058805f0d2e080437b8d67045a06f46bb42099a56014c60480390152320c0148d71033e0e84056802306f2024c0428087035209545a58cdf1a1a23fc29241a99aca34ac6b383090fe1067e09e8141028e3434660842b217d00a60298c090152320c0118d2b010a00a409e814126ee3432014c0531812008c695812d1ade27ec36a874f033e00a418e834d1ad5067e6b78d2b004604b44fd86cf1e6e014c60480a91906024c030412d82c605846b380ff84aa337a014c0a91906008c2f285f1166e2ce401480271a8e3304060921c80a7012407f8053023901760a3822680a7008c0248d2b215635ac10480ab1aca03fc66f81611ade0f0404980531e9a2c5c6b1805d0bba359a02ec0491a5642ac6b58209015635946b783c104021a2c02e40ff809234ac01183791ade024c12a8d6701fe330408f8021215601346b5868b0782082405582011ac903fe0118085018e03fc13482551ace34ac1bc8d6f008604147ec90651ae235b41df812d027a13a419c8864825b058c6b789fb03521b446b2841f0156320a062c481018902c601185e50be2021c59b81ef03e602c2062c3b31ad902c60b88d6280bb3024029c379200d008e2448d6900ba)) (q (ReplayFast.packedGroup 6 0x2ce41a48ac91495009e000809519060174019803b004e35a41ce8048804f009c04a8c8300ba00cc011806e807700ec6b98d71087235aa02ec03b00ba35ca01dc03b0026475201dd2e11ad20254641802300de009e09e8d2b000233046b880271a1a02d40af86af1add009e6b880271ae6126c03f8cdf087e00ea053c749069901fe013807f1ae5009e6b78d7109e6029c6958165014a061c36a874f004e1e72053c0951906017409e821c8137126c0bb8675002e04ea04ac001198202060308d2a80ff126c0b9407b80023304030c147001101766b8800119823024010852f1add014602283a90691012618f905d1c95009e1bb82431ad500266b7809b0002330401380491ae201446b48383082a42dc48d869b001207da028c0491ae235bc0008cc1004e01446b683bf00aa0e3c6ba405180a2090c6b78d2b017230241ce871880a301246b88d6f000233040138d6b06ee0f0402a404980a235bc04d80011982009c0248d6b073e1c646b683bf00c21a5c35087270e9e0fac02e90ab00f50176277839f0e3235b46b78d690766120402e807b839235ca02eca2307b2133427240499ade00046608027078201246b4836f00a90126028802307423a6a01dce4b1ad500c621c84450a5235c2015cbd30dda487a005c023001628c4005831d09de35bc0008cc118120084050802b06c60ef46ba8393153500ae6b78c0901420004660802109de008c1b6839b009a1a4434a86d30e9e00ac1f683bd078a275c04885b91aed00ae277850b00530004660817b02ee337c6958d0d027e1db2005c00b1ad213bc6b78d2b0052302400f8d6d08f21c62014c39f0e3214a46b78d6d077e02942778001198205845238c83043a04f4829876c803f4d0478b83ce801735a46b88001198210546ba8631002225d2000c001005200ac0058cdf017a35bc1868101181200ec03d400b803e35a4014800109de008c02480bf1a1a01fc0188c09004a002c34886d31e9234ac5288c828063012403f80010056007c00b801500ba35ac6b48d71166e2ce46958d6f0a1602946ba8ad5145235dc2a582110f6e351c3a480310a6a1cac3b9833708b615fa03fc01f1ad200ac6b883891ae90126076802900020124604803525de03aa024c02b0092047203dc4d31905017e01289ee80bb00ac6b8801f1ad20dc401480231e92320c02e8d6d00be337c0808c09045e2aa434584390e4e35cc5578d2b02f6071a02fc02b087e35c202ec02300523d24641802b1ae201fc0158d71003e35a40148101181210e46b992c30195007e6b7801f1ad600ac6b8802900460ddc02e87491e9a3d246418aa90432302202ec01f1ad600ac0628d70803f00ac6b8831d003e30241ce8101025a337a00fcd6f00f6320c00f803b805635c41c88aa90d2a1d3c34886d3012a00a400084ef07ce0f0c1df8d731ada42d40548d0c803f00a401180b1017e343418e803b073a30246ba8d6f00ba007a01dc0bd19be00ac0968d708057017c01d802b0d1e35a2015cd6f0076017c0878c0900560efc053407b804600a47a4405f821e30246b58d6f07f20f040158d69014200a400084ef00462cec6418a89155100ee23c800080570004277805e80532ce459b80010052320c011803b15c900a6000813d005235a40158c091a5635bc05c84bf0a1a3e8485583f880a330246b78d75003f007c1c98050805700040148d69021e35c42858081073a286a014c029012e34aa014c001005635c40148cdf021e04f42778c091a561db40c486d0805300a4015c07b19be00ac07f80cb9a1a0004277838b15521a4436980a994a234aa015c07b19be04f40548d6b06e200ac02880fe815334ac015813d000213bc01180610d3a1b4c0c3816502c635cc6b383d91fa625245318f6e80f70004015813d09de018434e86d30eda34aa028caa9012a283a014c1051ae1002e0288c08800335bc000800b015235c2000c0291ad2002c6b8807b00020e74040c1011ad601fe21f8cde800335bc69580a5010235cc005807b06da3024000807f19062aa405c811d0d2a05ec3a7850115f235b2000cc091ade34ac005807b06da04f405c8c830002047205cc0a515521a3479b8ebe800304f460480811ae6002c6b88d6f00f60db40a58d0d02be27ec36886cf1e9a3bc44f780010252120472083a8810334ac00580291ad201ec0408cdf023a0e742228d6a810335bc03d836d0202014e0298c088053002c6b88d6f005235cc27983c3087a337c0808c0900bf4d0434a874f0f3d00a6695832f001601ec0148cdf02020eaa014cd6f001635c427e80a500f60db4014805f1a1a02fc0bb90b5020604d202fc02900be35bc0058d7109fa2944641807f80463d2202fcd6f00f6002c6b884fd014a0db450386d4805305846b7800b1ae2017c09e89fb0da21b3c7898ef11e6e10fc85b8d6b19060f640a58d0d049a22c49848e29090213940be8d67210e0b0c844400b9ade01ec1b6802308aa043c0828d2b1812337c03f8d6b073635a46ba93410d161a4c7a687270df202bc6b980811a1a002c6b280290f32320c6b3803b0302298c6bb40afa6821a543a784f707861e7a040c3d9051a05dc5438d6c80174d0434687290d163c1c0128d6b02c2029459b8b39017222c4307808100161bdc1e283bf1aee35b456a8325015e19bc0c7801b0082423c6a340af8626) (q (ReplayFast.packedGroup 6 0x14455880c908ee240418282a70bf6266445387390f8a4a4c32d4051813640a40bb81ed0ec62a3453182cf039a4bbc2d085cd22ca41540bd85f7014e14149bd8b451d221c742ae8050814f45942d085f7154e270c08a407980f2141425380110b4246142e683dd014e29e415c80ad2652282420688251715029e03c84bf097a004404e84c501361e943ea8bd5111901e63b185a1014e026c057817702fa0b3c2d085f7008e01e400885cd154e0caa057ca8d1c65026e2d0809b0b99029e2d080470bee00340578633265213749ac82e10c3217142868f050cbe029a057c5a101530ae42e640a79d222d1409d927f057e17c48328a5514b102762d3916c8137136c26e8e56812f395c15f4095857e2f3a040c8031e86258203fc69908b101ee5a2921e80f306648964073905e06c4427406fa3fa2282036d30f1621018630384cb07e6115c7588aeb08c61ed48eb868902c602943b083c50472072c226405f811a0224719405d811a0224047852c80a714c41a18dc70702306a026c465008d01260088ecc8077060c7df862905821fdc3d540338a3a15045a18a0c806317b429e843480533df46818a0d008a27da011d295103d008607086bf133d002e4c886d90015007e00092c705d9002e98b8da0801305dc130801a80030004695400587ba197c9414001801235bc27b80a5000a35b41e4816507ca01ec641801f1ad2002c0048d6f09ee02940028d6d079205940118cdf006200044348d77045a08cc6b28d63210604f483c40019ade35ac00083f906ee0082000cf4d1ade02940008cc1005249b46044031801235bc27b80a5000a35b43a48e2c8047008c6b2801f1ad201ec64180091ade13dc05280051ada0f240b283eb0e961b4c21e8445030e35c46b5813d1686420c1ed8f6e8047007c6b4800b001235bc27b80a5000a35b41e4816500e635dc22288691ad5007e005807b190600246b784f7000a35b400f8142801700246b784f7014a00146b683c9000233041b680311ad6002c6b4802f0622007c1f38c090e920e7c39592c11ae1002e0188d6b06da01ec64180091ade13dc0b280011982008c1ce8c09009a002a018c009006635a401884391ae100ce0028d6d001235bc27b801f00523022018c36d00f6320c0048d6f09ee02940b28023074203c4368804d030d00a60188008804304246b8400b804227bc7a7905a801300146b68009077e35ba004c0091ae6002c0248d770076359c0b180091ae235cc0008cc1004600cc6048021013a27bc02e86910f721b4c856802909fa35ba019c0491aee00ec6b380091ae60004011805300661ee4856817b023100ce6b980491aee0f7401d8d6702c600246b880011982008c7bc86f900f6320c019805f027a04fc0368d0d03de05dc0488241090e359202fc1630dee1b344fd8d6e8093012403d8c828017002c6b7405d9e0227ba024c0491ad200ec6b38239001235c46b781630046029427e89e5009b04f459d4049801235c401d8d6702c608e40248c0900023304026805d1906025c9a18ee480bb0db47e1404d801235c401d8d67009a014e0528d6e809b00146b6816304720c440008cc1082a00bc794872b066501261c5809d1e02017a01dc0091ae200046608d6f09fa00ec1918c08807700246b88d6f004635cc03d8c8314c635dc005803b1ad600146b683171aea39b479280a680770f64026400b9ae20db41c183771ad2286c6b540099ae60024005803b00f601241fc404d800a008c513817d1d5e3dba024cfc3190500ee6b98865001700ec23c800a80770db40028d6d001235ac18b83c70002330401183a11ade30246ba80a500420134078868b1dd23c1c1ad83fb14c6359c0b182011532358c856817702f6343466f80b5027e4c0438780f4801700246b480051ada35bc052836d1ad635d40058d0d02ee0ec43a487471e4a28b435e83b307f612048f3400b800a35b46b780a5000233041d8813f02be02d4052802f062e1d243a3874b1e4a1cac3398ef10da61af419a851702520fdc3058533030e13ec70f4009800a35b48558d691ade0294004836d073e30249a086950e9e4b4a004c00121560f641b1832700121b6c005400994463d5c00440278ad2138a004c3d906c60c9c0098023000242ac23f8ae1263a1394037817719062444004400580023304695800500c2320a002cd2b000a35a46b780a5004e0f4c1ea8d6b1ae601241b7816509ee061c09e821d00a5009e02e8d6f1a56009c0008cc1007601e46b58e4b0e323f4c240839f1a1a2aec604407980ba009c00080791812087483f807f0a0a026c1b2407f80f2302483f821d00ba0004146836509760eda03ccd6f078200146b4830f00ba131469580a50002330401783ad26822bec34583550c1601e427784fb051a343405a815f027e04a4335848b07ee146c72e40799ade00146b493410d221b4c1e0805d1a5602940008cc1004600a4048822500f22884686407982be04fc20e405d9a5635bc05280051ad235cc0b284f70092061c09e821d015e3022024c0051ad2009c3688f4d2682302402480791ad501260028d690da23d349a08c09006235ca01dc0051ad20db41b787191ad500160008cc1000a02046414005863e009c01f803b000a11cc1a7400580462b7c4a58005236200fc011806f07aa489c8cd403b807e008c0378adf063e) (ReplayFast.packedGroup 6 0x117c2fe832f009200444c1804703564662058c25b0b7a171a057c511040502a613b82be80c7450c03140a791921bba031c4750442018c2d08033014e11f44328295015216842a085e10c5a044c1a540a990ca115419780a9243e143c0578033108e168422a85f50c1e2b9c444845d110611ac0278485106d02be42d884507e602bc80c40a9806611540d580a8815f1d5c3b440a990ca02a4444851904de117438288830c72013c8e240a9865e2f1480c40a788fa11d411080a900c602bc44687e1014e218a057c5a1052a21947ac811304a602bc30580b10fae0fcc28c82170ba60cbc38288ce8163182c0c1885b07e61ac48fd40af90be060c3ee40a9a28611d42d080630c0e115411087670ea602a417d84d08153168430384cb0cb21f242e285cd0b4e093c0578a05015102be805885a815311f4432406388fa168415684750c5a408403140a78306035c71587590e4a1b2c38282f905ee052437982728143030c0d9409b8182427204cc6010b59025e15e80d2810312cc0e9401985ce18d400c86e480ff25944b58803123e060c25440798a3207fa028c7fd01fa082a022c64b16ed00be0d885130b3a07841378e691d921c0c37e802f02aa1e1c7a081fd03f616542cb82b30132051411c83cb02d23cb201fc1e101ae47ec247826b0df900f639980338b424154506839b063a092c68140178b762dc42708cb28007000c25b8b2b007a000c25b85a10082127426b80030b42010401e84b7006600fc00b858c807f000c25b85a1008200f424e84d51fba459482a804525de0d2201ec5a121ea00f2019c5f70b42000c1a0804f057600fc0198051056e0a62028c051006600fc00185f70b420d0415d804f0c6a17145e9809f1cee4a22028c5a1000612dc59580408067000c02785a1096e142426a92a50a1a17dc01f8341057600cc2e28fdd22ca415427a81ab21563ff4196861326d60484229404187fa2ea201fd145000500ce00191450066187c06d403d800612dc8ea85088067011c001803309aa13642fb85a10682173410680968067000c25b85088007014404d80030bbe11bc2d085e10a82470c04e803300820cbc2fd85e5175211ec22a82af1cee186401e80110c521e8c3d487530efa00fc840894d12ee434c4b9403f93020b2c4a7403d8bee000c2ef85a10bc2150c04d846f00a215048e1809d03720d4423d832f0356115440786f112e900ce04d847b00a2000c0198619025e168423785e10a861504726809d069200f403c81ef213a00fa03cc09b00a2000c23780658b42018e2f091e08067026c23780510b42000c2ef85e10a86150404e8349007a003418e91c3035611ec03c85f703720d441908080800701442d0809b08de000c2a0809d23860104019403da0423a42019c09b00a2168400185410a8600f40318eff019a11bc04e8349063a2f245d4847b00f200cc05380650ce21b0485984e70d5200442a989b480cb17dc2f9827f055d018e04d846f00a2168400185411c9a00f404e83490a862f2416780330cca11ec0978ba90bee17cc18e8079022206ac1578281027203342e6824f26aa018c008846680c711a418c807e807b16840018541013611bc028809d1c9a470c2a1847b006600f4332812f213a06e40f7803f813611ec028812f0b421504237809d06920c742a181ab179201e427785cd06424d54031801108d100f62d080030a82026c23780510a862ea40288e4d00f217dc053909d1156045412a85f28007026c23780510b42179c29080031a9600f425f84a1037100f628e85210b421bbc028809b000601e401e803f21da045402085ef08f60abc148927e808311bc2d0928d1a9500f604d846f0b4201440018d4b0a42044401e809b022204142fb80030a3a01040ee800c8083026c068846f0b4201446a581ab08f611544cc9207218a25d201fc09b08de168402880030bce17dc2f78ac30a3a19f4290851f0a1e2ea423d8079007e006c39b800d0b5a01044ad896104a2200a020c5bf0822203a01fc5ef0b42352c290851f1752006c067810b007b40840dc400380ca01e404d8521001e00fc2d0854900821474377803d014e04e4028867d006602a433280af0c960c141a58fdd02160ef40b387ff00060b645fb865318ce4d0405082351e0102be0198508815314742d080510cfa01e42e682ff069624443ff406580f2026c23d803f0b4215240db851d014e014433e846f006601942e6824f1d560d2c7ee8825122619941608e20814f00cc7d0403f80663e8404d847b0a3a0114023803f0a3e014423791b7001e19f409c8450813b4a842a1409b8066142a040c8e7010101e602880330b4217dc03c8543238e179c2f785e10072274c561407980a2168437685cc80a32bc4019c0510b4200cc05784db00f100ce01980510ec613142d085f7010a02340bb817d02f6137458482cf06a22f4c12785c51fba459482a8afd14ca027432689d10c36141404d87bb013e0a6a04ec00d055e1b6463b845881372ac4103403380a2168401984db09ba01e65ba85cc806701443b185a1015e02340be82cf006607b48b640338b4217dc8b290550e66184c23b8f57006606dc066846d05022b0a028c5a100a201e490080a880f301442d0807921aa0ae405781ed0b8d01e603c887e80a345b404d8a8d00f2027426285a12052298c0f6916525de)))) (q (q (ReplayFast.packedGroup 6 0x24440f2835f0fbd005e5e985a11faa17142dd80ad04ce453c3b592d5073a0cec01c832f26ce00c4332801702f6021c90f8047206a002406880c8810f18cc5a2810280af18cc2fb85490a8217b452140378b42000c23f83a100ae4a142a44005a286001401b403f95623a6c2a240378c32168401b8523007e01561718591222100fe2d091d105c200fc3b585cc807f168401f80550062021c7488721007e015404381ab0c32000c15b82e90062256429e808b012b004487440878b42171401f861923a2487c7de808680ab000c15b80310bee034a01fc037007e168404f91d10c5500fe2d085c5265216848e88bd30cd229e201bc5a111924ca43774005a652168405385f7000600c4994847f01a6186431985a1013e4744952927f0b8a001402a80ab006e17cc915850f1116210401f87de80ab4ca430c8031000611fc2d0809f24fe17142d382e317a601542fb80d3012a03940888153024202ac11840e585422f44082922e81a70b8430c8633176a3e4c85282a7051e48dc11b40cb8006018c4b74037806e02ac8d780ca806f47a401b40cb8bee17c42f186330b4217b42a193290652101481280ef065e0fc4018800305c2032c16082e317a6093c3b583a908aa08847108bbf126d032e8358919020e042c1d440ab808e055400640939e5e052a043d3290062168400186330bee149c1748ba908fe25640558087008e00440068b4526f606745218df31bee30d41708a91062e40e40488de70126408a043c0030b4202ac018847f26520ba404386630b7a2f4c3b58de4810f46bc055847f04420b0406580870b9a093c3b5878d1c42247a065cebd0b9902ae76a85cc8117095c438403180622f4a01bc00d10fd00c604585a120d200c492c833f051211cc1d14031806200dc2d0808b0c6601ae8348acd0a4201aa018c0e5006101ae90f89b90a8100c62d080550062054a02aca6501562b7c2a440318116032c2d091d120d20ed47ea8031006e069402a817302ba045496a90a680ab13041fe84a3042a2b840a6876b00d63a3a01bc0370b42015415f932280ab16848e880cb20d20d8c018808b1712015409b80d280ab011c00886ed064236bc6dd8cc7191e3b641e086e900a900c62d0803101531bb496a85488063168483480cb26520f8c054834b0a821524412803112aa129c0d740a981fa032c319808b0152011c43f40a9884202a207ec0370196022c0018bb1022e0abc7558ed5050e4002065c08b164902a62fb80fc8117185c01b8619001a178494b80030b4241a42a183e30116007e30b8611132218641578af7003e000432e808f81e203b2045c5e1252e185c2d0906907c6150c04e8611006e18640068991264602a400d8197055e44c42b3801e806f022c19f80370bc200ac2d080370bc2150c30b808b03560cfc74986110bf617dc080887101720c843198427154e173201bc08b006e16840e2833d019612e499181d1142a023c39a81311cae1732065c5a101960b7c1d38b710b89032e0458003006e0cf41a285f70cc619942dd84e502f6057c90f852116f6037c0044037867e168431985f70bda17c40208401084609f4210854301de04ac0158633023e045c01b92f90cc9023e2d0911305fa112a045c5a1038a022c25c83fd15c2106c83981da8117023c2dd808b05be395c5e9408b853e000c0459055019616840b186651c86023c2dd84e502f618cc2fb8ee102ce471c0d58b451d224dec2a0834b054a17b452a843308aa11d4438809905d5059e2d08ab10a91058e2d085e10a81057e3198d5e811f40942f086610cc60b7c00185a11c8638ca045c08b011e0b742de8f5282ab18840a5c007035905260dd801c828f17dc0c941459c9a470c136414383c223120a0c6490a86459429086ee826b0da47708555011e02248b3412f8c2218cc2fa870d1eae08fc094932d050a47c48ee81d4825b12547d941298c223ecc2da8c4a8213252c2d081a7197e096c2e3404d802201340234103880e17dc1cb86e28203004496d40fd833a47aa07ac36f10c901d630883050bc22c24183826501fa199c2d385c316e203d422a810b02fe048408081ab00ea150c98741018c22185c2fd82eb046103d607a80ff8c2221fa07ec4df09c2395a07acb0900ea03d40dd85a1264503d618386330c2e175418285e30ac22c24008807503762d142d0844b08d6270c0248fcb01ea375c6bc8cd119ee2b146c540f58c32178c72385aa81e32244263889881db36fc2a98dac808b28941eb80ed16e2005c18284e1008903b633384df09c20c1472b91b881d700444aa40b784ee02da070c47b23290376008932e81b70b5c5de40d39222203a067c8610fbe060c44c40cd8cda2a9204ac63309860252065c1d71e0a102a064c89112ba222a062c5b50b95030e305860f10a102f61b38e931fe902e63c68e9307d102d615d8f8480932af497785850092004400e804d835609bc38287ad035901260268049035e117c88e404d88aa2dac024804701ba06ac71b827b08020ffc026404980921154253850c80930124079804908aa084c11040498442115435182210bf2129c22a8011017202d45b580e50c660fc42f185ed0be20ffc2008437065e180402480bd008e03bc8d190f703e102f623089528173117c11080dd235a18041978049130502d60798221094e115420780e5086e) (q (ReplayFast.packedGroup 6 0x262a018c14b220e1e8a00cc029002e168c170801b0062025c044801913820b041278049000e41ec42c403180520af42d182e1003618cc775802b00ee2dd484f81b308d60e5c00c8407037e295407d402b8b460af491089c08053007c110814b0f460014616401f805200340a587a3003e0b8427f801b22ee000c25f8633057a025c1a880770122046c0348790803f00ac003877700064514897877f22c2007c818402b8006451429d877f0d6e237445d4029801a055400e401f8d6e12ac41c401b81fe1864006c00d002f0dac00b40198cca0f74331401782b60dac00b400b8032465c00591e5055a01943164019a286168401e8bd30016005c3f7400b803217847308063001500662d2854315ea450c00c801f00360dac2d285431a6a0cbc0d5800b005247a4738833b05ce184c8b68bcb001200ac1d08d330fce140c22b86f08057018c1d440298c6a02742fb8041179239341a48029247618448b68bd3006e12940f681328033007c00d8003098616941b5801b228600ac918801913e100ae738809f0385007e2d2801f03862c9200fcd35032a00ac213842d0e6602f43c688648037169404e8d350bee450c00f801b0c6618448f487d08037000c69a801f0442450c2d292bf06d6150c197800b09c60b9c0198031003645b42d38bd3041e48f469981210a06115c0b687551301006e69a833b0b4a02744a5801a80631ccc0184033a28611f4019803186d60b9c2d280310b99007e8d491f68017000c43c40018c3e21fc02381ab0126252c2d2800109ea3e442e54001808a06dc0d5836b055e0034004894b000616942fb800105ce1b646cf844f00f60a2c0059055003e119401f837f07ae1294098820a807f14741b582af1b42000c043804f007e30341ca839322ea226443080cf0d09013e04491bb0b4e028a00fd06921ea0cec56e84a508fe2bcc08c400b85ce1b645c3800b0c3a26b400f400186d60abc0008045001a002400185a51f66264402780f11b7e03b42a885551b8202845e5404f86d6000c022807b00d501161b582af001a00244a5800322ca4cac4c881d90bda178428f8001003e1994370828902ea12d4047401f8002264417386d9001636845e585511b4500264a5801f011a002403a8051000616942718635008a46ac03f81b71fba17dc28e8613077501161b580ab00060024271801f00f60dac4a5817d00a216942fb80450a3a02741dd861b0db20abc0678d2e808b002400f85a5011a3f7200fc0090006169402f84ea80134ca408480750b4a002400f821b23a22dd200fc5a524ea0024084807506d6000c2d2821f003e011402e84e4808b01d4918863300a20dac00185f7009e12442f986190c2201aa00fc5a5021201d410f82630012178402b4009929616943778075246201441b5808d09c205ec0be8055001a01fc0db9251003e147c004887f201a04447ac401f929618cc1b580030bee34d44eb801f152217cc91982c5008a130a03fc17b010a252c2d2932b0a9222fc28f81df1676054400440758b4a01fc99585e100060dac8b28549012a147c514832f02820af402889ed04c6015c270805501e602649b380a9053e01d204cc36b001a02648f880f7055e0c844aa4099800603cc2d28549065e45941b58075201a018c43c40959fba023402e82d280ff169457a40518b4a17bc2a182b100a101ae006809880a301fc028807f00d616948e8817b041501464a585ef0b4a02c499481d723a20dac9b3802b00a20abc053406b8bde34d403f93290b4a17948e889d72462150c2f5800303de025405b806b0136054409e81452286256423f878d01d648b205bc5ef1a6a48c40018115022e109c23f82ab028902564a585a501624ca40eb91d106d601448f487fd055e030408a407f8006138c0e085a50bde150c0d5809d1a6a17942f5836b012a029c74d80b70336286c8328be520d201ec190807e816f000c08e81150856051c95f847e814f17bc2d287fd0182031c17240958bca0dac04a8e710e9a0aba04ac5ef1a6a179474d80950556398423a8144812b16942f7809d06d6000c03d82af0506419483480948147214c4309229114d018e0018062813f000c0ca84c280f305dc7194075801a01d403c40998356033c04c88f4812b11fc571407f92b2025403f40558c32015204ccbe910c1021e48f8965100625ac0c187be80f712ec15e80b680a743e473a83d1059a1c94382868705ea0bdc1378279014605947fd403780ba0a4a018c5a101520d8409a805310c9005e0018031000a4ca400b800d00ea00dc197822100f24034065800300c6030c1f98aef112d01d622a900d0b15005e59a801708aa4ca40028099006e0cbc0018031044201e4008804703562d2200bc0750b4247449948017141101e64c88079111501d64328b35265216841b68295002e00c4001847f0f19015e8e8809116e2171c11f8662808b0b5433240378b4215042f093290a923a441448677002f168400b85410bc2015a00bc5a11faa2f4c2e280ad0b76099c8a78017006e01141808074806f16847ea8bd3015a099c00b85c50cba16ec8a7876b20fe0bc42d3803126ce00dc994807b020e04340bf8121010e08c2045c4b111a5021e00880491a863344010818d193101ee2d08fd517a602b413380170bc200c403d85c50b76453c83f9367006e000c8438b730272) (ReplayFast.packedGroup 6 0x4473086130c8e1554021864726e6008a010c733002100563238007002a4d542e640158c96191c1118035002a4b5402140158022192c3238b6f000e00d439985071e3a00ac25e800103d610b48ca8339004a023429b85c517960ea4083801525fe01240108d330faa1dec1ae4015802a32fa012c0110e660092028c04906c234ca024c011000246541be837a804b191c01240398c62004201ac011086618c473086130832000e0868002800f27d401c8433006a001a01cc0390087004473086130005001e0218006807f181c32c84c5099e00c201dc02b007500f60bc802680670034015847300a610bc19c8033007900ee39a803a807b00ec8ea803c806f36540288d96806702fc39a863d17bd003e977800f01c2012401b400f8576034457f8fa1001e0c2c03e803300ce298c73240338576034457f836b1f42003c185807d00e200041538ea4801f12fc15d815702ee395c019826506d62bfc038800f007d014e006802b086101461ba8864809f0e1c432404d87262192023c38510c901161c6886480830d5c432403f890204ea01ec49f10ed00ee25188768067135443b402f897621da015c4b910ed00a631a8876804f12bc030402580023f72011c3a306e6219200dc00b0021000e05c8864800300443088e7100221844730801108ea0044308862d1cc2002c1a380010636044c33b4001818a185c0008e7117024ca412780028003093c0968fb32652000426f8b75004a000e02284b100650006127870d058204b400092010b32000c72b80250035000e7d992010c921664386824f0582185c2da80010c660f646258e8d0046000c097801b807a00aa001c70d05b60f82000d2ef21aa451401f801b0006000401380330a26166c02685b6804f451443b90d5004e0fdc2628633005200dc00180010b361232013c6330052451486a803710ee00ec1608123005e274c013403ba1aa3ecc02386330052451402080030002166c43b911100760fdc7ad402b9c4200aa000c0011319013600081428093000411d404780022642022c001261d010600084ac807f0004903403d8002463201dc00111e900de000880e80670004420402b80022182013c001111500762bc88648023000443f400d87fa21da003c3e910c90006000804d10f5000600380bb00022202003c0111efe1e843d18777000e166c2898fa3065e17f479340078806001c006859b004d0036015801d057a0032003c1ab000e052c3d18777206100ae0c2802a8063425443b402b8062166c0598033000203743bf82210806001c0a587a1006e1bfc3bb802b04e2232c20b8fa2806f166c45a89230efe17f40d0400181660002015c007058e00aa019c7a30296100a018c527029100ae8669041094e3a82013c87703ce12ac43a40258c2218cc7ab81290e1a3ecc2da8249050a00940158e8d07b2009a017c0d7139100362d1800d08d500ae00681ce805300341a84027801a1c52012c00d2659008e0068e88803f41dc33d4019859a1c0200bc6fd1c26412c73a4005800a0022006c6ab001a01dc41a400d8bee07bc0dd801903de0034432801f17c228f47e1934f14021f0c00b401f801a21942fb85f500224c3c50c8b231f86482200cc1ef003e008c00688650c8617dc32285f90c822cb400c8be103f200040378b9d16ae08842868b0109de115408887c1148e1322011c00d0bee17642ea85f5029e3b7c729878a803f00342fb85f9068e007c00685f70bf21bd200fcb1903ea2d72006c36d004a008c01380ad0752099400f827500ee17dc2fa81bb261e00a44ea8ad90222042c0064027804600ac0188023004a093c32185f70bea190403b8b2b005e06ec9878033163600ec0468027007a480401b808a807b17d432089912242284201dc0230062190c59585f5005e00cc2ea864100ae00dc44c4031804600942fa8c3f005601dc7558a79207a45644f58990805701dc00c402386da190c3228641004609d40038b9d0056044c088810b14022c0406684c88047009401184792679008e011832f074a0e8c08980111739008e2fc86010bee100c20986270f461d4c018803b0bf217dc20184130c02189c3d1875300620884011403b8bf200042fb84030c8215b44d240318bf2088480c896e804f1914153802904be036c182402586da190c32285f90c82176c0188001009200445ce8beb08f20e7c1cd811102162c045008be1177213245528025268219b40b0869104ea1b4c9a482f1255e0d6409f8bed15a60f647e98026806f17dc03b85f5261e00dc2fc82210bea17dc03b8b050c82457a01bc5f50bf226a407c89be806717d43ef402f8bee17d403b930f0376190c595826504ba175432081e9161614fc01482ff054e00cc58a8a4d263601e433288d7005e0b42019c0d10bf208842fa85f7160a413a018c5f510fd00ae024801117d500a62fb85f5037601b200fc077187e17d415785f70bf206ec588930f26ea01cc000921100de0b345c240198bee17d40414017870e2ee2006ca7b0cda2932004c77f0c721f1402940058efe1f1438486050a22387c5d584411ce90006004800d00020012004c00d02961e8c004801f044200645ea80170022007c00d896f1246012401d4019a2321dfa004c00d003200a402381b5003600241229111157e0b8c5ba802a8033007c1108019025a00c400389710772))) (q (ReplayFast.packedGroup 5 0x5601b85a90b4e005403080210046019422a804b044200e400c822100ba0cc41f990190eae144c3b44039802a008c010804b0442115432780370b52169c00c805d0b6216bc03480550c9e389c01d80e91c0205840528edb1d85006600485990b8900562d4887c800b014441f859f036244d4002801923f2129c2788015112d009e01189030042012c01388f8806f16a447980210046012c01ac84d1092009e0d18026805f008c010804b04422124426859b0079002e01a84308007000c00540178226002a00ac041002d004e198898e801700740054011805e0042005c0430072013400580130002015c0078015006d004e00d80490071002e01c804b009a006c1a3800b000201b402d801306ce015c035406d80160224752836900d7003c0354015802a3032035cd9501ea365a01bc0371819003e007836080232f340084069801e1b12033d1f700210196738801080c7398400840618c26004202fc47100210176007892280b3003c42c4057801e0b9a02ac00f12810146007885e809b11f4008404980960d1a01dc00f128e3dc44a0400b80224554008800b0075011e00088808077004401c8475008d00ae0f5802b001a012400d804b00a600cc21780df0075012e23a80108093004400691f6808311ec008403ba2f600ea01ad06d0021008e9068010803b450c008400f80220ab4008803501c208848f28043001e22240059021110e20dc00e80ae801f0044007803501c208848f280230082002c02440418022003c025860f23ca010c0008023232a11543a887590eb61c148fd87e10fba132c02092b0801f004401a80e10442465422a800e8097004401a80e10442465422a804d001f003c025404d8022479402180010046465422a8035009a212442a88510f9e030c26580411cb64342026c2a900210126008919508aa0122025cf2b12dd003e0078023006a039a024d01921a20cc43ed4047868e1bd46d34045898e133c4c440238022000415d82a9016a0c2c11f826506062ab400880e1008a0aa405a800105760c2c8108265001606ec023803505de1bd41a382f1022a038c038802302b20f7c0128d53005e131c8c8404780220aec05a82a9008a00048ca8fc3021e012c0f14045a3ca0042021cf57002100d68cb8010804b009402680471849009661880451bc1008e0ba81e2802b3a4c6ca804f1b35001e008802b097a40340f58e610c2a184c2f18631232a00d4003810704b20b9c0284007804a004473085e30046001c01a800b0c6213044f981bf0029009601280108047004432391950046010c02c8fd5204d010e0088023004b398430986470b8a0ea41ed8a088047) (q (ReplayFast.packedGroup 4 0x9c02c801911820022002c0230009001e0028021008200040078011000a0084015801703d60114003400b800a00840058047000a0164006801d005d003600c859b0011002e0208002800b006401480010032264c00c889d003a00540078059003a0064428800d0c12467c87c9229246a001406c80d504521f14008800b07ea14543cb400f80b2004c000801d001e009400f400380060882015c003068d00a60018888804b007400987d50006016406b88810046003401a4013800621d402c801d0faa000401391fb004a1bf40098e13002a43e2013c0191212009c485402587e6020200fc003003221d444087dd10a2035c00640198032006c43d4019800621d400c801d108d0066023851107e601642d48789241500460148010801f000c43a400d859a09c40b886fd0dfe384c383871f21f239d45d582f505ee16a41e8816f22e608f2005c191003d001e0128deb1bf6013c61b400380020074001800b09de001c0f5800d00ce00ca003c0030016015c007805f1a65000e025800700c6178c03080030861002e00792ef00ae1024015804b0032002c0188123024a049c4c484cf007e375469b8dd10f8a1bfc1378271005a20cc4fd40319a36347415a84cf087610f43898e5f120d002e00381211392034400540198062014c09080d11391) (ReplayFast.packedGroup 0 0x1900020194030887c8003006c0058007000a000c00e80470002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36460 : (runProg 6 (evenMask 217) (s36460,get4 s36460 0) p36460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h64 h76 h80 h84 h90 h93 h102 h104 h107 h116 h117 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4145 u20 20) u38 38) u84 84) u102 102)
  have u67 := (R (R (R (R Z4146 u20 20) u38 38) u84 84) u102 102)
  have u5 := (R (R (R (R Z4147 u20 20) u38 38) u84 84) u102 102)
  have u69 := (R (R (R (R Z4148 u20 20) u38 38) u84 84) u102 102)
  have u26 := (R (R (R (R (R Z5077 u20 20) u38 38) u84 84) u90 90) u102 102)
  have u29 := (R (R (R (R (R Z5104 u20 20) u38 38) u84 84) u93 93) u102 102)
  have u43 := (R (R (R (R (R Z5139 u20 20) u38 38) u84 84) u102 102) u107 107)
  have u53 := (R (R (R (R (R Z5144 u20 20) u38 38) u84 84) u102 102) u117 117)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s36460 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4995,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1103,(R Z6022 u116 116),Z1103,Z1103⟩,⟨(R u121 Z2119 121),(R Z6779 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 (R u43 Z3021 43) 57)⟩,⟨⟨(R u7 Z316 7),(R (R (R (R Z5147 u20 20) u38 38) u84 84) u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1369,Z6186,Z1369,Z1369⟩,⟨Z2295,(R Z6957 u116 116),Z2295,Z2295⟩,Z3328⟩,⟨⟨(R u76 Z574 76),Z5487,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1643,(R (R Z6342 u80 80) u116 116),Z1643,Z1643⟩,⟨(R Z2477 u64 64),(R Z7299 u80 80),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3566⟩,⟨⟨Z768,(R (R Z5731 u38 38) u102 102),Z768,Z768⟩,⟨Z1828,Z6524,Z1828,Z1828⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z7649 u28 28),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5036,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1127,Z6056,Z1127,Z1127⟩,⟨Z2164,(R Z6858 u104 104),Z2164,Z2164⟩,Z3079⟩,⟨⟨(R u7 Z341 7),(R (R Z5182 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1391,Z6222,Z1391,Z1391⟩,⟨Z2345,Z7054,Z2345,Z2345⟩,Z3380⟩,⟨⟨Z599,Z5597,Z599,Z599⟩,⟨(R u65 Z1694 65),Z6380,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),(R Z7378 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3616⟩,⟨⟨(R u65 Z851 65),Z5773,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1859,Z6576,Z1859,Z1859⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z7739 u28 28) u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5071 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1165 71),Z6102,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2202 43),Z6887,(R u43 Z2202 43),(R u43 Z2202 43)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z421 65),(R (R Z5262 u38 38) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1553,Z6258,Z1553,Z1553⟩,⟨(R u126 Z2393 126),(R Z7097 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3441⟩,⟨⟨Z654,Z5632,Z654,Z654⟩,⟨Z1753,Z6424,Z1753,Z1753⟩,⟨(R Z2607 u116 116),(R (R (R Z7481 u80 80) u104 104) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3663⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5954,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),Z6638,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2877 u117 117),(R Z7767 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R (R Z5125 u20 20) u84 84),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨(R u120 Z1223 120),Z6138,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u43 Z2250 43),Z6918,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3258 u128 128)⟩,⟨⟨Z473,Z5437,Z473,Z473⟩,⟨Z1597,(R Z6302 u80 80),Z1597,Z1597⟩,⟨Z2443,(R Z7233 u104 104),Z2443,Z2443⟩,Z3500⟩,⟨⟨(R u7 Z710 7),Z5685,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1803,Z6466,Z1803,Z1803⟩,⟨Z2655,(R Z7562 u116 116),Z2655,Z2655⟩,Z3722⟩,⟨⟨(R u53 (R u29 Z1032 29) 53),Z5988,(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨Z2035,(R (R Z6682 u104 104) u116 116),Z2035,Z2035⟩,⟨(R u121 Z2955 121),(R Z7809 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4920 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5005 u38 38) u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1108,Z6030,Z1108,Z1108⟩,⟨Z2136,(R Z6808 u28 28),Z2136,Z2136⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z322 71),(R (R Z5152 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1375,(R Z6196 u28 28),Z1375,Z1375⟩,⟨Z2310,(R Z6990 u116 116),Z2310,Z2310⟩,Z3341⟩,⟨⟨(R u76 Z581 76),Z5494,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6352,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z7310 u28 28),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,Z3574⟩,⟨⟨Z782,(R (R Z5737 u38 38) u102 102),Z782,Z782⟩,⟨Z1832,(R Z6538 u28 28),Z1832,Z1832⟩,⟨(R u53 Z2729 53),(R Z7678 u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5046,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1135 7),Z6068,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2175,(R Z6864 u104 104),Z2175,Z2175⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z361 71),(R (R Z5211 u38 38) u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1427,Z6232,Z1427,Z1427⟩,⟨(R u62 Z2351 62),Z7060,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3386⟩,⟨⟨(R Z621 u5 5),(R (R Z5602 u38 38) u102 102),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u65 Z1701 65),Z6390,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2561,(R Z7403 u80 80),Z2561,Z2561⟩,Z3633⟩,⟨⟨Z859,Z5788,Z859,Z859⟩,⟨(R (R Z1869 u104 104) u116 116),Z6588,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u53 Z2836 53),(R Z7744 u28 28),(R u53 Z2836 53),(R u53 Z2836 53)⟩,Z3862⟩⟩,⟨⟨⟨Z141,(R (R Z5092 u20 20) u84 84),Z141,Z141⟩,⟨(R u71 Z1172 71),(R Z6110 u80 80),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2209 43),(R Z6891 u28 28),(R u43 Z2209 43),(R u43 Z2209 43)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u65 Z428 65),Z5270,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1558,Z6272,Z1558,Z1558⟩,⟨Z2404,Z7149,Z2404,Z2404⟩,Z3449⟩,⟨⟨(R Z678 u30 30),Z5646,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1760 u102 102),Z6436,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2612 u116 116),(R Z7502 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3691⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z5962,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R u7 Z1992 7),(R Z6648 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z7778,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,Z3885⟩⟩,⟨⟨⟨Z287,(R (R Z5130 u20 20) u84 84),Z287,Z287⟩,⟨(R u121 Z1276 121),Z6154,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2259,Z6924,Z2259,Z2259⟩,Z3263⟩,⟨⟨Z484,Z5453,Z484,Z484⟩,⟨(R Z1602 u93 93),(R (R Z6312 u28 28) u80 80),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2451,Z7258,Z2451,Z2451⟩,Z3506⟩,⟨⟨(R u7 Z719 7),Z5697,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1816 u67 67) u107 107),Z6478,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2659,(R Z7589 u28 28),Z2659,Z2659⟩,Z3742⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z5996,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6692,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z2959 121),Z7814,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4955 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5011 u38 38) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1115,Z6038,Z1115,Z1115⟩,⟨Z2147,(R (R Z6843 u28 28) u104 104),Z2147,Z2147⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5170 u20 20) u84 84),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1379,Z6206,Z1379,Z1379⟩,⟨Z2322,(R Z7014 u116 116),Z2322,Z2322⟩,Z3355⟩,⟨⟨(R u76 Z588 76),Z5508,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u1 Z1666 1),(R Z6362 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),(R Z7353 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3591⟩,⟨⟨(R u1 Z814 1),(R (R Z5745 u38 38) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1836,(R Z6548 u28 28),Z1836,Z1836⟩,⟨(R u53 Z2738 53),(R Z7713 u104 104),(R u53 Z2738 53),(R u53 Z2738 53)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5060 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1143 7),Z6080,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2185,(R Z6875 u104 104),Z2185,Z2185⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨Z387,Z5239,Z387,Z387⟩,⟨(R u29 Z1461 29),Z6240,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u62 Z2364 62),(R Z7068 u80 80),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3415⟩,⟨⟨Z638,Z5610,Z638,Z638⟩,⟨Z1726,Z6400,Z1726,Z1726⟩,⟨Z2570,(R (R (R Z7451 u28 28) u80 80) u116 116),Z2570,Z2570⟩,Z3644⟩,⟨⟨(R u26 Z882 26),Z5822,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u53 Z1888 53),Z6608,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2840 53),(R Z7753 u28 28),(R u53 Z2840 53),(R u53 Z2840 53)⟩,Z3868⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),(R (R Z5097 u20 20) u84 84),(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨Z1196,Z6118,Z1196,Z1196⟩,⟨(R u43 Z2214 43),Z6895,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3230⟩,⟨⟨Z440,Z5291,Z440,Z440⟩,⟨(R u29 Z1566 29),Z6284,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u43 Z2418 43),(R Z7168 u116 116),(R u43 Z2418 43),(R u43 Z2418 43)⟩,Z3471⟩,⟨⟨Z696,(R (R Z5656 u38 38) u102 102),Z696,Z696⟩,⟨(R Z1764 u102 102),Z6446,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2620,(R Z7522 u28 28),Z2620,Z2620⟩,Z3707⟩,⟨⟨Z958,(R Z5970 u80 80),Z958,Z958⟩,⟨(R u7 Z1997 7),Z6660,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),(R Z7788 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4908 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R (R Z5136 u20 20) u84 84),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z6164 u116 116),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2282,(R Z6932 u80 80),Z2282,Z2282⟩,Z3320⟩,⟨⟨(R u43 Z509 43),(R (R Z5458 u38 38) u102 102),(R u43 Z509 43),(R u43 Z509 43)⟩,⟨Z1606,(R Z6324 u80 80),Z1606,Z1606⟩,⟨Z2458,(R Z7273 u104 104),Z2458,Z2458⟩,Z3545⟩,⟨⟨(R u7 Z725 7),(R (R Z5711 u38 38) u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1820,(R Z6488 u116 116),Z1820,Z1820⟩,⟨(R Z2663 u116 116),(R Z7593 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3762⟩,⟨⟨Z1077,Z6004,Z1077,Z1077⟩,⟨Z2083,Z6708,Z2083,Z2083⟩,⟨(R u121 Z2963 121),(R (R Z7825 u104 104) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5020,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1123,Z6046,Z1123,Z1123⟩,⟨(R Z2157 u58 58),Z6849,(R Z2157 u58 58),(R Z2157 u58 58)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z337 7),(R (R Z5176 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1387,(R Z6214 u104 104),Z1387,Z1387⟩,⟨Z2334,(R Z7032 u116 116),Z2334,Z2334⟩,Z3373⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z5591,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u1 Z1674 1),Z6370,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7360 u28 28) u116 116),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3611⟩,⟨⟨(R u65 Z843 65),Z5766,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1842,(R Z6558 u28 28),Z1842,Z1842⟩,⟨Z2772,(R Z7735 u28 28),Z2772,Z2772⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5065 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1149 7),Z6090,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2194 43),Z6882,(R u43 Z2194 43),(R u43 Z2194 43)⟩,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u1 Z398 1),Z5253,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1541 126),Z6248,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2380 126),(R Z7074 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3425⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5616,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1740,(R Z6412 u28 28),Z1740,Z1740⟩,⟨(R Z2582 u58 58),(R (R Z7466 u80 80) u116 116),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3651⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5837,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),(R Z6622 u116 116),(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨(R u120 Z2858 120),(R (R Z7759 u28 28) u104 104),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R (R (R Z5116 u20 20) u38 38) u84 84) u102 102),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R Z1207 u20 20) u56 56),Z6128,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u43 Z2244 43),(R Z6899 u116 116),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u26 Z460 26),Z5431,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1585,(R Z6294 u80 80),Z1585,Z1585⟩,⟨Z2431,(R Z7193 u80 80),Z2431,Z2431⟩,Z3489⟩,⟨⟨(R Z702 u80 80),Z5665,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u43 Z1782 43),(R Z6456 u28 28),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2635,(R (R Z7529 u28 28) u116 116),Z2635,Z2635⟩,Z3715⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5978,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u71 Z2021 71),Z6672,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2951 121),(R Z7798 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4914 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R (R (R Z5141 u20 20) u38 38) u84 84) u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1363 u25 25) u28 28),(R Z6176 u80 80),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R u76 Z2286 76),(R Z6938 u80 80),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3324⟩,⟨⟨(R u76 Z522 76),Z5467,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6334 u80 80),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2467,(R Z7293 u80 80),Z2467,Z2467⟩,Z3550⟩,⟨⟨(R u71 Z748 71),(R (R Z5725 u38 38) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1824,Z6508,Z1824,Z1824⟩,⟨Z2669,(R Z7628 u116 116),Z2669,Z2669⟩,Z3778⟩,⟨⟨Z1095,Z6014,Z1095,Z1095⟩,⟨(R u57 (R u43 Z2097 43) 57),Z6732,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7844 u104 104) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5000,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1104,(R Z6024 u116 116),Z1104,Z1104⟩,⟨(R u121 Z2126 121),(R Z6786 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5149 u20 20) u84 84),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1370,Z6188,Z1370,Z1370⟩,⟨Z2297,(R Z6961 u28 28),Z2297,Z2297⟩,Z3333⟩,⟨⟨(R u76 Z575 76),Z5488,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1654 u128 128),(R (R Z6344 u80 80) u116 116),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2480 u64 64),(R Z7300 u80 80),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3568⟩,⟨⟨Z774,(R (R Z5732 u38 38) u102 102),Z774,Z774⟩,⟨Z1829,Z6532,Z1829,Z1829⟩,⟨(R (R Z2691 u20 20) u56 56),(R (R Z7650 u28 28) u116 116),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5040,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1128,Z6060,Z1128,Z1128⟩,⟨Z2167,Z6859,Z2167,Z2167⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u7 Z342 7),(R (R Z5185 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1392,Z6224,Z1392,Z1392⟩,⟨Z2346,Z7055,Z2346,Z2346⟩,Z3382⟩,⟨⟨(R u29 Z609 29),(R (R Z5598 u38 38) u102 102),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R u65 Z1695 65),(R Z6382 u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),Z7385,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3618⟩,⟨⟨(R u65 Z853 65),Z5774,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6580,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7740 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5072 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1167 71),Z6104,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2204 43),Z6888,(R u43 Z2204 43),(R u43 Z2204 43)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z422 65),(R (R Z5263 u38 38) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u29 Z1554 29),Z6260,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2396 u102 102),Z7115,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3443⟩,⟨⟨Z656,Z5636,Z656,Z656⟩,⟨Z1754,Z6428,Z1754,Z1754⟩,⟨(R Z2608 u116 116),(R (R Z7484 u80 80) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3665⟩,⟨⟨Z917,Z5956,Z917,Z917⟩,⟨(R u7 Z1986 7),Z6642,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2908 120),(R (R Z7768 u28 28) u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R (R Z5126 u20 20) u84 84),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨(R u120 Z1224 120),Z6144,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2253,Z6919,Z2253,Z2253⟩,(R Z3259 u128 128)⟩,⟨⟨(R u76 Z477 76),Z5438,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1598,(R Z6304 u80 80),Z1598,Z1598⟩,⟨(R Z2448 u107 107),(R Z7243 u104 104),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3501⟩,⟨⟨(R u7 Z713 7),Z5686,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1813 u67 67) u107 107),Z6468,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2656,(R Z7568 u28 28),Z2656,Z2656⟩,Z3733⟩,⟨⟨(R u53 (R u29 Z1038 29) 53),(R Z5990 u28 28),(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨Z2048,(R (R Z6684 u104 104) u116 116),Z2048,Z2048⟩,⟨(R u121 Z2956 121),(R (R Z7810 u104 104) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4926 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5006 u38 38) u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1110,Z6032,Z1110,Z1110⟩,⟨Z2141,Z6818,Z2141,Z2141⟩,(R u57 (R u43 Z3032 43) 57)⟩,⟨⟨(R u71 Z330 71),(R (R Z5155 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1376,Z6198,Z1376,Z1376⟩,⟨(R Z2316 u61 61),(R Z6992 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3351⟩,⟨⟨(R u76 Z582 76),Z5498,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6354,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z7316,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3575⟩,⟨⟨(R Z783 u12 12),(R (R Z5738 u38 38) u102 102),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1833,(R Z6542 u28 28),Z1833,Z1833⟩,⟨(R u53 Z2731 53),(R Z7683 u116 116),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5050,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1137 7),Z6070,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2177,Z6865,Z2177,Z2177⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R u71 Z363 71),Z5214,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u76 Z1430 76),(R Z6234 u80 80),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 Z2354 62),Z7061,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3388⟩,⟨⟨Z626,(R (R Z5603 u38 38) u102 102),Z626,Z626⟩,⟨(R u65 Z1703 65),Z6392,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2563,(R (R Z7413 u28 28) u80 80),Z2563,Z2563⟩,Z3635⟩,⟨⟨Z864,Z5817,Z864,Z864⟩,⟨(R (R Z1870 u104 104) u116 116),Z6592,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u53 Z2837 53),(R (R Z7749 u28 28) u104 104),(R u53 Z2837 53),(R u53 Z2837 53)⟩,Z3863⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R (R Z5094 u20 20) u84 84),(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨(R u71 Z1174 71),(R Z6112 u80 80),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2210 43),Z6892,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u65 Z430 65),Z5276,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1559,(R Z6276 u104 104),Z1559,Z1559⟩,⟨(R u43 Z2407 43),(R Z7153 u104 104),(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3458⟩,⟨⟨Z683,Z5652,Z683,Z683⟩,⟨(R Z1761 u102 102),Z6438,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2613,Z7508,Z2613,Z2613⟩,Z3692⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z5964,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R u7 Z1993 7),Z6650,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),Z7779,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩,Z3886⟩⟩,⟨⟨⟨Z290,(R (R Z5131 u20 20) u84 84),Z290,Z290⟩,⟨(R u121 Z1277 121),Z6158,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2279,Z6925,Z2279,Z2279⟩,Z3317⟩,⟨⟨(R Z491 u90 90),(R (R Z5454 u38 38) u102 102),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1603 u93 93),(R Z6314 u80 80),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R Z2452 u107 107),(R Z7260 u104 104),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3530⟩,⟨⟨(R u7 Z720 7),Z5707,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1817 u67 67) u107 107),Z6480,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R Z2660 u116 116),(R Z7590 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3754⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5998,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z6694 u116 116),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u121 Z2960 121),(R Z7815 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5014,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1116,Z6040,Z1116,Z1116⟩,⟨Z2149,(R Z6844 u28 28),Z2149,Z2149⟩,(R u121 Z3046 121)⟩,⟨⟨Z334,(R (R Z5171 u20 20) u84 84),Z334,Z334⟩,⟨Z1381,Z6208,Z1381,Z1381⟩,⟨Z2323,(R Z7017 u104 104),Z2323,Z2323⟩,Z3357⟩,⟨⟨(R u76 Z592 76),(R (R Z5587 u38 38) u102 102),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u1 Z1668 1),(R Z6364 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7354 u28 28),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3593⟩,⟨⟨(R u1 Z817 1),(R (R Z5746 u38 38) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1837,(R (R Z6550 u28 28) u104 104),Z1837,Z1837⟩,⟨(R (R u53 Z2740 53) u61 61),(R Z7723 u104 104),(R (R u53 Z2740 53) u61 61),(R (R u53 Z2740 53) u61 61)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5061 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1145 7),(R Z6082 u104 104),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2186,(R (R Z6876 u104 104) u116 116),Z2186,Z2186⟩,(R u126 (R u121 Z3151 121) 126)⟩,⟨⟨(R u1 Z389 1),Z5242,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z6242,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨(R u62 Z2367 62),(R Z7069 u80 80),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3417⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z5611,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R Z1734 u38 38),Z6404,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2572,(R (R Z7456 u80 80) u104 104),Z2572,Z2572⟩,Z3645⟩,⟨⟨(R Z887 u20 20),Z5827,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1893 u5 5) u38 38),(R Z6610 u104 104),(R (R Z1893 u5 5) u38 38),(R (R Z1893 u5 5) u38 38)⟩,⟨(R Z2850 u56 56),(R Z7755 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3873⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),(R (R Z5100 u20 20) u84 84),(R (R (R Z166 u3 3) u12 12) u20 20),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨(R Z1203 u20 20),Z6120,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u43 Z2215 43),(R Z6896 u104 104),(R u43 Z2215 43),(R u43 Z2215 43)⟩,Z3231⟩,⟨⟨(R u26 Z446 26),Z5296,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u29 Z1568 29),(R Z6286 u116 116),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2425,(R Z7173 u80 80),Z2425,Z2425⟩,Z3472⟩,⟨⟨(R Z699 u80 80),(R (R Z5657 u38 38) u102 102),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1765,Z6448,Z1765,Z1765⟩,⟨Z2623,(R Z7523 u28 28),Z2623,Z2623⟩,Z3708⟩,⟨⟨Z961,(R Z5972 u80 80),Z961,Z961⟩,⟨(R u71 Z2016 71),Z6664,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R Z7789 u104 104) u116 116),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩,(R (R Z4909 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R (R Z5137 u20 20) u84 84),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6170,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2283 76),(R Z6933 u80 80),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3321⟩,⟨⟨(R u43 Z512 43),(R (R Z5459 u38 38) u102 102),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1614,(R Z6328 u80 80),Z1614,Z1614⟩,⟨Z2459,(R Z7278 u104 104),Z2459,Z2459⟩,Z3546⟩,⟨⟨(R u71 Z742 71),(R (R Z5712 u38 38) u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1821,Z6490,Z1821,Z1821⟩,⟨(R Z2664 u116 116),(R Z7594 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3763⟩,⟨⟨Z1079,Z6008,Z1079,Z1079⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6713,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u121 Z2964 121),(R Z7828 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4980 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5029,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1124,Z6048,Z1124,Z1124⟩,⟨(R Z2159 u58 58),(R Z6851 u104 104),(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z338 7),(R (R Z5177 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1388,(R Z6216 u104 104),Z1388,Z1388⟩,⟨Z2336,Z7037,Z2336,Z2336⟩,Z3375⟩,⟨⟨(R u76 Z596 76),Z5592,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u1 Z1677 1),Z6374,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2522 57),Z7366,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3613⟩,⟨⟨(R u65 Z845 65),Z5767,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1846,(R Z6560 u28 28),Z1846,Z1846⟩,⟨(R u62 (R u53 Z2777 53) 62),(R (R Z7736 u28 28) u104 104),(R u62 (R u53 Z2777 53) 62),(R u62 (R u53 Z2777 53) 62)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5066 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1158 71),Z6092,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2195 43),Z6884,(R u43 Z2195 43),(R u43 Z2195 43)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u1 Z402 1),(R (R Z5258 u38 38) u102 102),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u126 Z1542 126),Z6252,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2384 126),(R Z7075 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3427⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z5626,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1741,Z6416,Z1741,Z1741⟩,⟨(R Z2585 u58 58),(R (R Z7469 u80 80) u104 104),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3656⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5842,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6632,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u120 Z2859 120),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3877⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5117 u20 20) u84 84),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u120 Z1212 120),(R Z6130 u28 28),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u43 Z2245 43),Z6900,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3237 u61 61)⟩,⟨⟨(R Z462 u12 12),Z5433,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1586,(R Z6296 u80 80),Z1586,Z1586⟩,⟨Z2435,(R (R Z7197 u80 80) u104 104),Z2435,Z2435⟩,Z3493⟩,⟨⟨(R Z704 u80 80),Z5670,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1788 u3 3),Z6460,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2637,Z7535,Z2637,Z2637⟩,Z3716⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5980,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u71 Z2022 71),(R Z6674 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2952 121),Z7799,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4915 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R (R (R Z5142 u20 20) u38 38) u84 84) u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1364 u25 25) u28 28),Z6178,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R u76 Z2287 76),(R Z6939 u80 80),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3325⟩,⟨⟨(R u76 Z525 76),Z5468,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1633,(R Z6336 u80 80),Z1633,Z1633⟩,⟨Z2469,(R Z7294 u80 80),Z2469,Z2469⟩,Z3551⟩,⟨⟨(R u71 Z749 71),(R (R Z5726 u38 38) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1825,Z6512,Z1825,Z1825⟩,⟨Z2674,(R Z7641 u116 116),Z2674,Z2674⟩,Z3780⟩,⟨⟨(R Z1098 u30 30),Z6016,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z6733 u80 80),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨Z3018,(R (R Z7846 u104 104) u116 116),Z3018,Z3018⟩,Z4989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5002 u38 38) u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1105,Z6026,Z1105,Z1105⟩,⟨(R u121 Z2128 121),(R (R Z6788 u80 80) u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z320 71),(R (R Z5150 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1372,Z6192,Z1372,Z1372⟩,⟨Z2300,Z6979,Z2300,Z2300⟩,Z3337⟩,⟨⟨(R u76 Z576 76),Z5489,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6348 u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2481,(R (R Z7302 u80 80) u104 104),Z2481,Z2481⟩,Z3570⟩,⟨⟨(R Z779 u12 12),(R (R Z5733 u38 38) u102 102),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1830,(R Z6534 u28 28),Z1830,Z1830⟩,⟨(R u53 Z2722 53),(R Z7668 u104 104),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5041,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1129,(R Z6062 u28 28),Z1129,Z1129⟩,⟨Z2171,Z6860,Z2171,Z2171⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z343 7),(R (R Z5186 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1393,(R Z6226 u116 116),Z1393,Z1393⟩,⟨Z2347,(R Z7058 u28 28),Z2347,Z2347⟩,Z3384⟩,⟨⟨(R u29 Z615 29),(R (R Z5600 u38 38) u102 102),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R u65 Z1698 65),(R Z6384 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),(R Z7388 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3619⟩,⟨⟨(R u65 Z854 65),Z5778,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6584 u104 104),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u126 Z2816 126),(R Z7741 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5089 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1169 71),Z6106,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2207 43),Z6889,(R u43 Z2207 43),(R u43 Z2207 43)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u65 Z424 65),(R (R Z5266 u38 38) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u29 Z1555 29),Z6264,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2401,(R Z7133 u28 28),Z2401,Z2401⟩,Z3445⟩,⟨⟨Z657,Z5637,Z657,Z657⟩,⟨Z1758,(R Z6432 u104 104),Z1758,Z1758⟩,⟨(R Z2610 u116 116),(R (R Z7486 u80 80) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3689⟩,⟨⟨Z935,Z5958,Z935,Z935⟩,⟨(R u7 Z1987 7),Z6644,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z7772,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u38 38),(R (R (R (R Z5127 u20 20) u38 38) u84 84) u102 102),(R (R Z271 u5 5) u38 38),(R (R Z271 u5 5) u38 38)⟩,⟨(R u120 Z1228 120),Z6148,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2254,(R Z6922 u28 28),Z2254,Z2254⟩,(R Z3260 u128 128)⟩,⟨⟨(R u76 Z479 76),Z5441,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1600 u93 93),(R Z6308 u80 80),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2449 u107 107),(R Z7248 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3503⟩,⟨⟨(R u7 Z714 7),Z5691,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1814 u67 67),Z6472,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2657,(R Z7578 u28 28),Z2657,Z2657⟩,Z3735⟩,⟨⟨(R (R Z1070 u69 69) u93 93),(R Z5992 u28 28),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R (R Z2051 u38 38) u56 56),(R Z6688 u104 104),(R (R Z2051 u38 38) u56 56),(R (R Z2051 u38 38) u56 56)⟩,⟨(R u121 Z2957 121),Z7812,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4929⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5007 u38 38) u102 102),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1113,Z6034,Z1113,Z1113⟩,⟨Z2143,(R Z6839 u28 28),Z2143,Z2143⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z331 71),(R (R Z5156 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1377,Z6200,Z1377,Z1377⟩,⟨(R Z2318 u61 61),(R Z6997 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3352⟩,⟨⟨(R u76 Z586 76),Z5501,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1659,Z6356,Z1659,Z1659⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z7322 u28 28),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,Z3579⟩,⟨⟨(R Z784 u12 12),(R (R Z5741 u38 38) u102 102),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1834,(R Z6544 u28 28),Z1834,Z1834⟩,⟨(R u53 Z2732 53),Z7686,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5056,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1139 7),Z6076,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2180,(R Z6867 u116 116),Z2180,Z2180⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R u71 Z366 71),Z5220,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u76 Z1439 76),(R Z6236 u80 80),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2358 62),(R Z7063 u104 104),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3390⟩,⟨⟨Z629,(R (R Z5606 u38 38) u102 102),Z629,Z629⟩,⟨(R u65 Z1704 65),(R Z6394 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2564,(R (R Z7418 u80 80) u104 104),Z2564,Z2564⟩,Z3641⟩,⟨⟨(R u26 Z873 26),Z5818,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1871,(R Z6596 u116 116),Z1871,Z1871⟩,⟨(R u53 Z2838 53),(R Z7751 u28 28),(R u53 Z2838 53),(R u53 Z2838 53)⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z5095 u20 20) u84 84),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R u71 Z1175 71),Z6114,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 Z2212 43),Z6893,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨(R u65 Z431 65),Z5285,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1560,Z6278,Z1560,Z1560⟩,⟨Z2411,Z7160,Z2411,Z2411⟩,Z3469⟩,⟨⟨Z686,(R (R Z5653 u38 38) u102 102),Z686,Z686⟩,⟨Z1762,Z6440,Z1762,Z1762⟩,⟨Z2616,(R Z7510 u116 116),Z2616,Z2616⟩,Z3694⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z5966,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R u7 Z1995 7),Z6652,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z7780 u116 116),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩,(R (R Z4904 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5132 u20 20) u84 84),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6160,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2280,(R Z6927 u104 104),Z2280,Z2280⟩,Z3318⟩,⟨⟨Z493,(R (R Z5456 u38 38) u102 102),Z493,Z493⟩,⟨Z1604,(R Z6316 u80 80),Z1604,Z1604⟩,⟨(R Z2453 u107 107),Z7261,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3531⟩,⟨⟨(R u7 Z722 7),(R (R Z5709 u38 38) u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1818,Z6484,Z1818,Z1818⟩,⟨(R Z2661 u116 116),(R Z7591 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3756⟩,⟨⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z6000,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨(R Z2055 u56 56),(R Z6702 u116 116),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2961 121),Z7816,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5015,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1118,(R Z6042 u80 80),Z1118,Z1118⟩,⟨Z2151,(R Z6845 u28 28),Z2151,Z2151⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z335 7),(R (R Z5172 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1384,Z6210,Z1384,Z1384⟩,⟨Z2325,Z7024,Z2325,Z2325⟩,Z3359⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z5588,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u1 Z1669 1),Z6366,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2515 57),(R (R Z7357 u28 28) u104 104),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3594⟩,⟨⟨(R u1 Z823 1),(R (R Z5752 u38 38) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1838,(R (R Z6552 u28 28) u104 104),Z1838,Z1838⟩,⟨(R (R u53 Z2741 53) u61 61),(R Z7733 u28 28),(R (R u53 Z2741 53) u61 61),(R (R u53 Z2741 53) u61 61)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z5062 u20 20) u38 38) u84 84) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1146 7),(R Z6084 u104 104),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2187,(R Z6879 u116 116),Z2187,Z2187⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u1 Z392 1),Z5246,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z6244,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨(R Z2370 u38 38),(R (R Z7072 u28 28) u80 80),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3422⟩,⟨⟨(R Z647 u69 69),Z5612,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1735 u38 38),Z6408,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2576,(R Z7457 u80 80),Z2576,Z2576⟩,Z3647⟩,⟨⟨Z897,Z5830,Z897,Z897⟩,⟨(R (R (R Z1920 u69 69) u102 102) u117 117),Z6614,(R (R (R Z1920 u69 69) u102 102) u117 117),(R (R (R Z1920 u69 69) u102 102) u117 117)⟩,⟨(R u120 Z2856 120),(R Z7756 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3874⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5101 u20 20) u84 84),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R Z1205 u20 20) u56 56),Z6122,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2242,Z6897,Z2242,Z2242⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u26 Z450 26),Z5301,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1578,(R Z6288 u116 116),Z1578,Z1578⟩,⟨Z2429,Z7179,Z2429,Z2429⟩,Z3475⟩,⟨⟨(R Z700 u80 80),(R (R Z5661 u38 38) u102 102),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u43 Z1770 43),Z6452,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2632,(R (R Z7526 u28 28) u104 104),Z2632,Z2632⟩,Z3710⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5974,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u71 Z2018 71),(R Z6666 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2949 121),Z7791,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R (R Z4910 u20 20) u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R (R (R Z5138 u20 20) u38 38) u84 84) u102 102),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1341,Z6172,Z1341,Z1341⟩,⟨(R u76 Z2284 76),(R (R Z6936 u28 28) u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3322⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z5462 u38 38) u102 102),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z6330 u80 80) u104 104),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2461,(R Z7283 u104 104),Z2461,Z2461⟩,Z3547⟩,⟨⟨(R u71 Z745 71),(R (R Z5715 u38 38) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1822,Z6492,Z1822,Z1822⟩,⟨Z2665,(R (R Z7595 u28 28) u116 116),Z2665,Z2665⟩,Z3775⟩,⟨⟨Z1082,(R Z6010 u104 104),Z1082,Z1082⟩,⟨(R u57 Z2089 57),Z6715,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7837,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4981⟩⟩⟩,⟨⟨⟨⟨Z35,Z5034,Z35,Z35⟩,⟨Z1125,Z6050,Z1125,Z1125⟩,⟨(R Z2161 u58 58),(R Z6854 u116 116),(R Z2161 u58 58),(R Z2161 u58 58)⟩,(R Z3069 u107 107)⟩,⟨⟨(R u7 Z339 7),(R (R Z5178 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1389,Z6218,Z1389,Z1389⟩,⟨Z2342,(R Z7038 u80 80),Z2342,Z2342⟩,Z3376⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z5593,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u65 Z1689 65),Z6376,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2535 121),Z7367,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3614⟩,⟨⟨(R u65 Z847 65),Z5768,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1848,(R (R Z6562 u28 28) u116 116),Z1848,Z1848⟩,⟨(R u62 (R u53 Z2781 53) 62),(R Z7737 u28 28),(R u62 (R u53 Z2781 53) 62),(R u62 (R u53 Z2781 53) 62)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5067 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1161 71),(R Z6094 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2196 43),Z6885,(R u43 Z2196 43),(R u43 Z2196 43)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u65 Z415 65),(R (R Z5260 u38 38) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1546 126),(R Z6254 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2386 126),(R (R Z7077 u80 80) u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3428⟩,⟨⟨Z652,Z5627,Z652,Z652⟩,⟨Z1746,Z6420,Z1746,Z1746⟩,⟨Z2596,(R (R Z7472 u80 80) u116 116),Z2596,Z2596⟩,Z3658⟩,⟨⟨(R Z913 u84 84),Z5846,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1977,(R Z6634 u104 104),Z1977,Z1977⟩,⟨(R u120 Z2860 120),(R (R Z7764 u28 28) u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3878⟩⟩,⟨⟨⟨Z247,(R (R Z5121 u20 20) u84 84),Z247,Z247⟩,⟨(R u120 Z1217 120),Z6134,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u43 Z2247 43),Z6901,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3254⟩,⟨⟨(R u76 Z467 76),Z5435,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1588,(R Z6298 u80 80),Z1588,Z1588⟩,⟨Z2437,(R Z7210 u104 104),Z2437,Z2437⟩,Z3495⟩,⟨⟨Z705,Z5671,Z705,Z705⟩,⟨Z1794,Z6462,Z1794,Z1794⟩,⟨Z2651,Z7543,Z2651,Z2651⟩,Z3718⟩,⟨⟨(R Z969 u67 67),Z5982,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u71 Z2023 71),(R Z6678 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2953 121),(R Z7801 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4916 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R (R (R Z5143 u20 20) u38 38) u84 84) u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1365 u25 25) u28 28),Z6182,(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R u76 Z2288 76),(R (R Z6941 u80 80) u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3326⟩,⟨⟨Z531,Z5472,Z531,Z531⟩,⟨Z1634,(R Z6338 u80 80),Z1634,Z1634⟩,⟨Z2472,(R (R Z7297 u28 28) u80 80),Z2472,Z2472⟩,Z3563⟩,⟨⟨(R u71 Z751 71),(R (R Z5727 u38 38) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1826,(R Z6516 u104 104),Z1826,Z1826⟩,⟨Z2680,(R Z7643 u28 28),Z2680,Z2680⟩,Z3789⟩,⟨⟨(R Z1101 u30 30),Z6018,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2115 121),(R Z6743 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3019 57),(R Z7847 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5004 u38 38) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1106,Z6028,Z1106,Z1106⟩,⟨(R Z2131 u107 107),(R (R Z6791 u80 80) u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u57 (R u43 Z3030 43) 57)⟩,⟨⟨(R u71 Z321 71),(R (R Z5151 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1373,(R Z6194 u28 28),Z1373,Z1373⟩,⟨Z2306,(R Z6980 u116 116),Z2306,Z2306⟩,Z3339⟩,⟨⟨(R u76 Z580 76),Z5493,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6350,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z7303 u80 80),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3572⟩,⟨⟨(R Z780 u12 12),(R (R Z5736 u38 38) u102 102),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1831,(R Z6536 u28 28),Z1831,Z1831⟩,⟨(R u53 Z2726 53),Z7675,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5042,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1132 7),(R Z6064 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2173,(R Z6861 u116 116),Z2173,Z2173⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z344 7),(R (R Z5192 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u76 Z1426 76),(R Z6228 u116 116),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2348,Z7059,Z2348,Z2348⟩,Z3385⟩,⟨⟨(R u29 Z618 29),(R (R Z5601 u38 38) u102 102),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R u65 Z1700 65),Z6386,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,(R (R Z7401 u28 28) u80 80),Z2560,Z2560⟩,Z3620⟩,⟨⟨(R u65 Z856 65),Z5782,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1868 u116 116),Z6586,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2825,(R (R Z7743 u28 28) u104 104),Z2825,Z2825⟩,Z3861⟩⟩,⟨⟨⟨Z87,(R (R (R (R Z5091 u20 20) u38 38) u84 84) u102 102),Z87,Z87⟩,⟨(R u71 Z1171 71),Z6108,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2208 43),Z6890,(R u43 Z2208 43),(R u43 Z2208 43)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z427 65),(R (R Z5267 u38 38) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u29 Z1557 29),Z6268,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u43 Z2402 43),(R (R Z7135 u28 28) u116 116),(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3446⟩,⟨⟨Z663,Z5642,Z663,Z663⟩,⟨(R Z1759 u102 102),Z6434,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2611,(R Z7491 u28 28),Z2611,Z2611⟩,Z3690⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z5960,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨(R u7 Z1990 7),(R Z6646 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7777 u104 104),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,Z3883⟩⟩,⟨⟨⟨Z284,(R (R Z5128 u20 20) u84 84),Z284,Z284⟩,⟨(R Z1229 u84 84),(R Z6150 u104 104),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2256,Z6923,Z2256,Z2256⟩,(R Z3261 u128 128)⟩,⟨⟨(R u76 Z481 76),Z5452,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1601 u93 93),(R (R Z6310 u28 28) u80 80),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R Z2450 u107 107),(R (R Z7252 u28 28) u104 104),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3505⟩,⟨⟨(R u7 Z716 7),Z5692,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z6476 u104 104),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2658,(R Z7588 u28 28),Z2658,Z2658⟩,Z3737⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z5994,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R Z2052 u38 38),Z6690,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2958 121),(R Z7813 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5010 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,Z6036,Z1114,Z1114⟩,⟨Z2145,(R Z6841 u28 28),Z2145,Z2145⟩,(R u57 (R u43 Z3034 43) 57)⟩,⟨⟨(R u71 Z332 71),(R (R Z5165 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1378,Z6202,Z1378,Z1378⟩,⟨(R Z2321 u61 61),(R (R Z6999 u28 28) u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3353⟩,⟨⟨(R u76 Z587 76),Z5502,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u1 Z1663 1),Z6360,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z7340,Z2507,Z2507⟩,Z3589⟩,⟨⟨Z811,(R (R Z5742 u38 38) u102 102),Z811,Z811⟩,⟨Z1835,(R Z6546 u28 28),Z1835,Z1835⟩,⟨(R u53 Z2735 53),(R Z7688 u28 28),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5058 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1141 7),Z6078,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2183,(R Z6874 u104 104),Z2183,Z2183⟩,(R Z3120 u128 128)⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z5236 u38 38) u102 102),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6238,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2360 62),Z7064,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3413⟩,⟨⟨Z632,(R (R Z5607 u38 38) u102 102),Z632,Z632⟩,⟨Z1712,Z6398,Z1712,Z1712⟩,⟨Z2567,(R (R Z7444 u28 28) u80 80),Z2567,Z2567⟩,Z3642⟩,⟨⟨(R u26 Z881 26),Z5821,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u53 Z1885 53),Z6600,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2839 53),(R (R Z7752 u28 28) u116 116),(R u53 Z2839 53),(R u53 Z2839 53)⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z5096 u20 20) u84 84),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨Z1182,Z6116,Z1182,Z1182⟩,⟨(R u43 Z2213 43),Z6894,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3211⟩,⟨⟨Z436,Z5287,Z436,Z436⟩,⟨(R u29 Z1564 29),Z6280,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u43 Z2413 43),(R Z7163 u104 104),(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3470⟩,⟨⟨Z687,(R (R Z5655 u38 38) u102 102),Z687,Z687⟩,⟨(R Z1763 u102 102),(R Z6444 u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2619,(R Z7520 u116 116),Z2619,Z2619⟩,Z3696⟩,⟨⟨(R Z943 u3 3),Z5968,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u7 Z1996 7),(R Z6656 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),(R Z7787 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4906 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R (R Z5133 u20 20) u84 84),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z6162 u116 116),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2281 76),Z6928,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3319⟩,⟨⟨(R u43 Z506 43),(R (R Z5457 u38 38) u102 102),(R u43 Z506 43),(R u43 Z506 43)⟩,⟨(R Z1605 u93 93),(R Z6318 u80 80),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2454,Z7262,Z2454,Z2454⟩,Z3534⟩,⟨⟨(R u7 Z723 7),(R (R Z5710 u38 38) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1819,(R Z6486 u116 116),Z1819,Z1819⟩,⟨(R Z2662 u116 116),(R (R Z7592 u28 28) u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3760⟩,⟨⟨Z1076,Z6002,Z1076,Z1076⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z6704 u116 116),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u121 Z2962 121),(R Z7823 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5019,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1121,(R Z6044 u80 80),Z1121,Z1121⟩,⟨Z2154,(R (R Z6846 u28 28) u116 116),Z2154,Z2154⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z336 7),(R (R Z5173 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1386,Z6212,Z1386,Z1386⟩,⟨Z2332,(R Z7027 u104 104),Z2332,Z2332⟩,Z3372⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5590,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u1 Z1672 1),Z6368,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2516 57),(R Z7358 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3596⟩,⟨⟨(R u65 Z840 65),Z5761,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1839,(R Z6554 u28 28),Z1839,Z1839⟩,⟨(R (R u53 Z2744 53) u61 61),(R Z7734 u28 28),(R (R u53 Z2744 53) u61 61),(R (R u53 Z2744 53) u61 61)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5063 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1148 7),Z6086,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2188,(R Z6881 u116 116),Z2188,Z2188⟩,(R u62 Z3191 62)⟩,⟨⟨(R u1 Z396 1),(R (R Z5247 u38 38) u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z6246,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨(R u126 Z2377 126),(R Z7073 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3424⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z5615,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨(R Z1738 u38 38),(R Z6410 u28 28),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R Z2581 u58 58),(R Z7458 u80 80),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3649⟩,⟨⟨Z909,Z5831,Z909,Z909⟩,⟨(R (R (R Z1921 u69 69) u102 102) u117 117),Z6620,(R (R (R Z1921 u69 69) u102 102) u117 117),(R (R (R Z1921 u69 69) u102 102) u117 117)⟩,⟨(R u120 Z2857 120),(R (R Z7757 u28 28) u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3875⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5115 u20 20) u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1206 u56 56),Z6124,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u43 Z2243 43),Z6898,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u26 Z459 26),Z5312,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1584,Z6292,Z1584,Z1584⟩,⟨Z2430,(R Z7183 u104 104),Z2430,Z2430⟩,Z3488⟩,⟨⟨(R Z701 u80 80),(R (R Z5662 u38 38) u102 102),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u43 Z1773 43),(R Z6454 u28 28),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2634,(R Z7527 u28 28),Z2634,Z2634⟩,Z3713⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5976,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u71 Z2019 71),(R Z6668 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2950 121),(R Z7792 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4911 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R (R (R Z5140 u20 20) u38 38) u84 84) u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1358,(R Z6174 u80 80),Z1358,Z1358⟩,⟨Z2285,(R Z6937 u80 80),Z2285,Z2285⟩,Z3323⟩,⟨⟨(R u76 Z520 76),Z5466,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z6332 u80 80) u104 104),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2463,(R Z7288 u116 116),Z2463,Z2463⟩,Z3548⟩,⟨⟨(R u71 Z746 71),(R (R Z5716 u38 38) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1823,Z6500,Z1823,Z1823⟩,⟨Z2668,(R Z7596 u28 28),Z2668,Z2668⟩,Z3776⟩,⟨⟨Z1088,(R Z6012 u104 104),Z1088,Z1088⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6716 u80 80),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7838 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5035,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1126,Z6052,Z1126,Z1126⟩,⟨(R Z2162 u58 58),Z6856,(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3071⟩,⟨⟨(R u7 Z340 7),(R (R Z5181 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1390,Z6220,Z1390,Z1390⟩,⟨Z2344,(R Z7048 u104 104),Z2344,Z2344⟩,Z3378⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5596,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u65 Z1692 65),Z6378,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),(R Z7375 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3615⟩,⟨⟨(R u65 Z849 65),Z5772,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1853,Z6572,Z1853,Z1853⟩,⟨(R u62 Z2790 62),(R Z7738 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5068 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1163 71),Z6098,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2198 43),(R Z6886 u80 80),(R u43 Z2198 43),(R u43 Z2198 43)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u65 Z418 65),(R (R Z5261 u38 38) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z6256 u28 28),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u126 Z2390 126),(R Z7078 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3430⟩,⟨⟨Z653,Z5631,Z653,Z653⟩,⟨Z1752,Z6422,Z1752,Z1752⟩,⟨Z2605,(R (R Z7479 u80 80) u104 104),Z2605,Z2605⟩,Z3661⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5852,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R Z6636 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2868,(R (R Z7766 u28 28) u116 116),Z2868,Z2868⟩,Z3879⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5122 u20 20) u84 84),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1222,Z6136,Z1222,Z1222⟩,⟨(R u43 Z2248 43),(R Z6912 u104 104),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3257⟩,⟨⟨(R u76 Z470 76),Z5436,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1589,(R Z6300 u80 80),Z1589,Z1589⟩,⟨Z2441,(R Z7217 u28 28),Z2441,Z2441⟩,Z3498⟩,⟨⟨(R u7 Z707 7),Z5680,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1797,Z6464,Z1797,Z1797⟩,⟨Z2652,(R Z7547 u104 104),Z2652,Z2652⟩,Z3719⟩,⟨⟨Z1023,Z5984,Z1023,Z1023⟩,⟨(R Z2024 u104 104),(R Z6680 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2954 121),(R Z7808 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4919 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R (R (R Z5146 u20 20) u38 38) u84 84) u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1368,Z6184,Z1368,Z1368⟩,⟨(R Z2289 u107 107),(R Z6942 u80 80),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3327⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z5481,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1637,(R Z6340 u80 80),Z1637,Z1637⟩,⟨(R Z2475 u64 64),(R Z7298 u80 80),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3564⟩,⟨⟨(R Z754 u80 80),(R (R Z5730 u38 38) u102 102),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1827,Z6520,Z1827,Z1827⟩,⟨(R Z2687 u56 56),(R Z7648 u28 28),(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3795⟩,⟨⟨(R Z1102 u30 30),Z6020,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2117 121),(R Z6764 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),(R Z7849 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4991 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36460 ok36460)
