import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s36717 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457387) (lf 90117) (lf 90117)) (node (lf 106113677893777) (lf 14227767336) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111478853827) (lf 1103473177297993736) (lf 117111478853827) (lf 117111478853827)) (node (lf 15638257893) (lf 972867688593031176) (lf 15638257893) (lf 15638257893))) (node (node (lf 1155211) (lf 94564040146955) (lf 1155211) (lf 1155211)) (node (lf 129205167038635) (lf 8633913996089433210934) (lf 129205167038635) (lf 129205167038635)) (node (lf 12175256455500754599946) (lf 1130525562193559572) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007251) (lf 12349243412) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 1035951068658057312) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 128655343566906) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 1130534359092019232) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 11141414950) (lf 3547567) (lf 3547567))) (node (node (lf 837756402512576650) (lf 8486457122796149047324) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12685107373) (lf 8486529211176512684116) (lf 12685107373) (lf 12685107373)) (node (lf 7181492323) (lf 2056376) (lf 7181492323) (lf 7181492323)) (node (lf 3359031) (lf 15570763880) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 16643981352) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 1130525561388253192) (lf 1630279) (lf 1630279)) (node (lf 61030076801099) (lf 107761266884616) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 253969) (lf 102260353220619) (lf 253969) (lf 253969)) (node (lf 103915728511147) (lf 8265096208204882935862) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989323) (lf 1103489670912180246) (lf 6375989323) (lf 6375989323)) (node (lf 2023543) (lf 7305631311597431685142) (lf 2023543) (lf 2023543))) (node (node (lf 10256777044238822162438) (lf 819740897712603164) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638307680295) (lf 12885606464) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885013) (lf 134705073913950) (lf 16711885013) (lf 16711885013)) (node (lf 3293455) (lf 14496858200) (lf 3293455) (lf 3293455))) (node (node (lf 88521223348365) (lf 10469720092) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405471) (lf 1035951066443415638) (lf 106115691405471) (lf 106115691405471)) (node (lf 59930430971973) (lf 1130534361105285182) (lf 59930430971973) (lf 59930430971973)) (node (lf 3506497) (lf 7969885260326791331908) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074084997) (lf 102263909990407) (lf 11074084997) (lf 11074084997)) (node (lf 30239724199971) (lf 900814489514475564) (lf 30239724199971) (lf 30239724199971)) (node (lf 1035941177416278150) (lf 1130507969470382092) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1957999) (lf 84671790792716) (lf 1957999) (lf 1957999))) (node (node (lf 1433759) (lf 13422362635) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 9150593966940080570422) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 1130494776270176282) (lf 6107619411) (lf 6107619411)) (node (lf 136905775456441) (lf 127553416003606) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10805747849) (lf 8633850931400998748188) (lf 10805747849) (lf 10805747849)) (node (lf 135802102669463) (lf 116561655005256) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241869909) (lf 1103503965637296166) (lf 6241869909) (lf 6241869909)) (node (lf 3178785) (lf 118758396592166) (lf 3178785) (lf 3178785))) (node (node (lf 6375596059) (lf 1053936877918584872) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421873) (lf 15301640282) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029808136231) (lf 1130525565817438282) (lf 61029808136231) (lf 61029808136231)) (lf 3490133))) (node (node (node (lf 1630343) (lf 109960223064104) (lf 1630343) (lf 1630343)) (node (lf 57727649128457) (lf 9150593961442522431532) (lf 57727649128457) (lf 57727649128457)) (node (lf 110514274869385) (lf 1130494775867523092) (lf 110514274869385) (lf 110514274869385)) (node (lf 15973810352) (lf 127552744914956) (lf 15973810352) (lf 15973810352))) (node (node (lf 11879587985) (lf 125351037157387) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 8634031091878768312378) (lf 12819226791) (lf 12819226791)) (node (lf 119311307415701) (lf 1130496975696117792) (lf 119311307415701) (lf 119311307415701)) (node (lf 208915397443676) (lf 11007164448) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 1269787) (lf 9150422815860589019164) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 126457259802696) (lf 1531963) (lf 1531963)) (node (lf 14966964382) (lf 1130512369932877872) (lf 14966964382) (lf 14966964382)) (node (lf 3375405) (lf 882809992917844030) (lf 3375405) (lf 3375405))) (node (node (lf 53330676293663) (lf 12482723880) (lf 53330676293663) (lf 53330676293663)) (node (lf 13356277955) (lf 9150639028225121796196) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394278) (lf 1130534363923857512) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490145)))) (node (node (node (node (lf 286727) (lf 3285391) (lf 286727) (lf 286727)) (node (lf 15101075617) (lf 136347495612456) (lf 15101075617) (lf 15101075617)) (node (lf 125908377182403) (lf 134702523547656) (lf 125908377182403) (lf 125908377182403)) (node (lf 15638257865) (lf 828755799051681800) (lf 15638257865) (lf 15638257865))) (node (node (lf 1155085) (lf 837769590141796363) (lf 1155085) (lf 1155085)) (node (lf 8633859947400709554314) (lf 8265006136212335362102) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893198019) (lf 1130488178931875862) (lf 13893198019) (lf 13893198019)) (node (lf 2023635) (lf 108861583835156) (lf 2023635) (lf 2023635))) (node (node (lf 10182981046450943836164) (lf 1117018059967332363) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 417811) (lf 8265042170506912530496) (lf 417811) (lf 417811)) (node (lf 53332287348809) (lf 138000521789488) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227913) (lf 891809494249029680) (lf 3227913) (lf 3227913))) (node (node (lf 15944730714125) (lf 85767947468828) (lf 15944730714125) (lf 15944730714125)) (node (lf 12684992669) (lf 9150621005030519259220) (lf 12684992669) (lf 12684992669)) (node (lf 15772459235) (lf 138003608961118) (lf 15772459235) (lf 15772459235)) (node (lf 3359035) (lf 1044957171689521246) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 819749695953223724) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630151028807) (lf 1130484879725854732) (lf 56630151028807) (lf 56630151028807)) (node (lf 109412288176133265261609034) (lf 111059801817096) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 81605370723245044590002182) (lf 1116994970222805003) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460059277) (lf 9150539923744552026166) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449862223) (lf 1130514567211335702) (lf 7449862223) (lf 7449862223)) (node (lf 7986798679) (lf 8560036930209727168534) (lf 7986798679) (lf 7986798679))) (node (node (lf 12282224791) (lf 85767947091996) (lf 12282224791) (lf 12282224791)) (node (lf 65425170161703) (lf 12885639232) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711885001) (lf 138004682539118) (lf 16711885001) (lf 16711885001)) (node (lf 3211543) (lf 1044953871812460632) (lf 3211543) (lf 3211543))) (node (node (lf 720662262378037388) (lf 123155772080156) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7084410014100092207262) (lf 1035953265466703958) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1603340847750594628) (lf 1130522266879852612) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3211591) (lf 118760544075846) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 774704906874748956) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952419553286) (lf 8412670155297269645356) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 57729259987013) (lf 16442818572) (lf 57729259987013) (lf 57729259987013)) (node (lf 1648378493358686254) (lf 765702106002046988) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1187857) (lf 116557561380948) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 125356540198966) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 1130507970409906202) (lf 1744981) (lf 1744981)) (node (lf 1121531563521933496) (lf 828750302701420570) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14563844233) (lf 7379517370382741323804) (lf 14563844233) (lf 14563844233)) (node (lf 135801968320663) (lf 13422477384) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820701) (lf 1130500274902138922) (lf 6241820701) (lf 6241820701)) (node (lf 3359011) (lf 108863060230186) (lf 3359011) (lf 3359011))) (node (node (lf 10805829787) (lf 100061329932328) (lf 10805829787) (lf 10805829787)) (node (lf 106115691323553) (lf 16643981402) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608643271) (lf 16846094424) (lf 128108608643271) (lf 128108608643271)) (lf 3424599))) (node (node (node (lf 9740061023700435124228) (lf 9328836648) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1400875) (lf 126455380754476) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 134702523645972) (lf 119310502109321) (lf 119310502109321)) (node (lf 974931) (lf 828747003763834900) (lf 974931) (lf 974931))) (node (node (lf 1812111379) (lf 136348502523990) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605737) (lf 1026922976333447226) (lf 35737416605737) (lf 35737416605737)) (node (lf 1098995421161226388) (lf 1130507970812559392) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3162371) (lf 855785095008075808) (lf 3162371) (lf 3162371))) (node (node (lf 50031738707987) (lf 8412580074508629049372) (lf 50031738707987) (lf 50031738707987)) (node (lf 11585104751532957909018) (lf 1008922871206690900) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12986944728738600517664) (lf 1103500667773452336) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3506477) (lf 999903583229689918) (lf 3506477) (lf 3506477))) (node (node (lf 10625756950164884652048) (lf 12885426216) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13624729795) (lf 136354877866086) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 81372987424776) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391845)))) (node (node (node (node (lf 548899) (lf 3359091) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 1117015860944044072) (lf 2886000675) (lf 2886000675)) (node (lf 125908377215173) (lf 1103490769484300296) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835899593) (lf 882806691161735176) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9731940485) (lf 100064618528822) (lf 9731940485) (lf 9731940485)) (node (lf 1417261) (lf 7822320307239519846454) (lf 1417261) (lf 1417261)) (node (lf 13624713357) (lf 137999716368406) (lf 13624713357) (lf 13624713357)) (node (lf 2056371) (lf 122055723565076) (lf 2056371) (lf 2056371))) (node (node (lf 10537312389) (lf 15435874315) (lf 10537312389) (lf 10537312389)) (node (lf 12282388627) (lf 954868680159297600) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769429) (lf 138001461313598) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195149) (lf 108864000524358) (lf 3195149) (lf 3195149))) (node (node (lf 10478164982626875818004) (lf 1053928081825906716) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 35738356211759) (lf 136353669906516) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504007363) (lf 1130511271360757822) (lf 15504007363) (lf 15504007363)) (node (lf 3522875) (lf 8191246185913173721150) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 1026915284114751620) (lf 8633895976193365557292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821735768226848774) (lf 134701181403148) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411765419) (lf 8191327221019652587528) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433745) (lf 12886007872) (lf 1433745) (lf 1433745)) (node (lf 103915460010125) (lf 1026920777310191670) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972615) (lf 1103503964563554326) (lf 14966972615) (lf 14966972615)) (node (lf 16712130743) (lf 999900282413105174) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416376981) (lf 1116978477548240924) (lf 12416376981) (lf 12416376981)) (node (lf 11437512780695877238806) (lf 125357211287616) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909905995) (lf 138001058676774) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195163) (lf 972878685722574886) (lf 3195163) (lf 3195163))) (node (node (lf 846764701413179532) (lf 125354795368476) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 864796144030826654) (lf 1117021358502264918) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 128108474179749) (lf 16845946950) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408201) (lf 8560262136579375169606) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1105927) (lf 85767678558219) (lf 1105927) (lf 1105927)) (node (lf 819750800901554310) (lf 94564040491052) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259986953) (lf 1130534357749841932) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911055) (lf 1071946880663797772) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731785) (lf 1035944471588290644) (lf 2214731785) (lf 2214731785)) (node (lf 7449600047) (lf 7379562422871689527354) (lf 7449600047) (lf 7449600047)) (node (lf 51132995510293) (lf 16845586458) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056315) (lf 6494019610548032061466) (lf 2056315) (lf 2056315))) (node (node (lf 14564139169) (lf 8264961085922410414108) (lf 14564139169) (lf 14564139169)) (node (lf 9076626847213796245654) (lf 8486511190180933402696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909938767) (lf 1130511270018580522) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309863) (lf 12349472816) (lf 3309863) (lf 3309863))) (node (node (lf 10671579287) (lf 1053942375476805672) (lf 10671579287) (lf 10671579287)) (node (lf 869299194305118384) (lf 125359358771296) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 135805324288199) (lf 16846274670) (lf 135805324288199) (lf 135805324288199)) (lf 3440987))) (node (node (node (lf 13490004101) (lf 126452897726504) (lf 13490004101) (lf 13490004101)) (node (lf 90068884478223274941366282) (lf 7084387493895012302902) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 972888033719779464) (lf 1130511268542185492) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1007667) (lf 87970862596116) (lf 1007667) (lf 1007667))) (node (node (lf 10403094675) (lf 125351037190155) (lf 10403094675) (lf 10403094675)) (node (lf 11215908654132681310224) (lf 12482986042) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 48934106488855) (lf 1130514567882424352) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 107762877497376) (lf 3227907) (lf 3227907))) (node (node (lf 85232590957989897410068490) (lf 7822320292945868685340) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911211163) (lf 14227783764) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101313240) (lf 1130531061630828592) (lf 15101313240) (lf 15101313240)) (node (lf 3260721) (lf 1044942878038360132) (lf 3260721) (lf 3260721))) (node (node (lf 106113677910173) (lf 1117002666804314152) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235375299) (lf 1130484879457419272) (lf 15235375299) (lf 15235375299)) (node (lf 57731273498665) (lf 8191029983444245594120) (lf 57731273498665) (lf 57731273498665)) (lf 3539301)))) (node (node (node (node (lf 1204357) (lf 3539315) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 15301640232) (lf 12013838499) (lf 12013838499)) (node (lf 14295801989) (lf 16845438984) (lf 14295801989) (lf 14295801989)) (node (lf 61030211084363) (lf 999900281473581064) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 10537246853) (lf 12214919222) (lf 10537246853) (lf 10537246853)) (node (lf 1351139265060642858) (lf 9150485880549023481910) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 13557596300) (lf 1130500273559961622) (lf 13557596300) (lf 13557596300)) (node (lf 9224480056518695862450) (lf 8560289130689348747284) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 954848892909928580) (lf 15704342539) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 20669939732) (lf 116561118134336) (lf 20669939732) (lf 20669939732)) (node (lf 136904298930389) (lf 138002266619978) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162383) (lf 130854233079918) (lf 3162383) (lf 3162383))) (node (node (lf 88521223397525) (lf 1026906483659063324) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732417495893667069982) (lf 128649974726742) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1876069) (lf 1103500668712976446) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 127556100358206) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (node (lf 30239321546787) (lf 837764094731173932) (lf 30239321546787) (lf 30239321546787)) (node (lf 127007486189767) (lf 1130496974353940492) (lf 127007486189767) (lf 127007486189767)) (node (lf 1126029114627145898) (lf 82472767504396) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 1695883) (lf 109960223178824) (lf 1695883) (lf 1695883)) (node (lf 846771849111306380) (lf 1026920777310224438) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5839167571) (lf 1130534358420930582) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988264484952) (lf 107762206408726) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14563942551) (lf 7822194192156302082076) (lf 14563942551) (lf 14563942551)) (node (lf 105015777091735) (lf 954873077937373256) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608357357961242) (lf 1130514568285077542) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3391773) (lf 8560145025396877279270) (lf 3391773) (lf 3391773))) (node (node (lf 4228128799) (lf 128653330300956) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028272) (lf 1053965465221333082) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099005867796758692) (lf 1130531063107223622) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3375445) (lf 127558247841886) (lf 3375445) (lf 3375445)))) (node (node (node (lf 581639) (lf 1116978477548142603) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 1008900880974168108) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745161) (lf 1130491477332590612) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040927409) (lf 12349177868) (lf 16040927409) (lf 16040927409))) (node (node (lf 10805715085) (lf 9060434006) (lf 10805715085) (lf 10805715085)) (node (lf 16040468655) (lf 8486403096093294919738) (lf 16040468655) (lf 16040468655)) (node (lf 12544200348022960848916) (lf 1130534358689366042) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2056427) (lf 972878684917268506) (lf 2056427) (lf 2056427))) (node (node (lf 972878685320429716) (lf 9150404801462079504412) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 136902151184567) (lf 8486529204579442917448) (lf 136902151184567) (lf 136902151184567)) (node (lf 123160269275294) (lf 1130525563669954602) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162411) (lf 108863462883376) (lf 3162411) (lf 3162411))) (node (node (lf 14966579351) (lf 102260353220648) (lf 14966579351) (lf 14966579351)) (node (lf 869298094524989600) (lf 128657893703776) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 135805726941383) (lf 1130531064315183192) (lf 135805726941383) (lf 135805726941383)) (lf 3318163))) (node (node (node (lf 106507) (lf 1138728) (lf 106507) (lf 106507)) (node (lf 102816082665643) (lf 837769592289312822) (lf 102816082665643) (lf 102816082665643)) (node (lf 1044953874296242312) (lf 16442884116) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 13651140118577370775602) (lf 8560036929110215540756) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 12013723795) (lf 737291) (lf 12013723795) (lf 12013723795)) (node (lf 12953460909) (lf 125356808634426) (lf 12953460909) (lf 12953460909)) (node (lf 65427317907479) (lf 1130522264463933472) (lf 65427317907479) (lf 65427317907479)) (node (lf 3318163) (lf 118757993938976) (lf 3318163) (lf 3318163))) (node (node (lf 6862900449933387776138) (lf 9150485866255372320796) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9224227824150619963546) (lf 8412724220483030745172) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101264032) (lf 134703463465030) (lf 15101264032) (lf 15101264032)) (node (lf 3424565) (lf 1044943977549987910) (lf 3424565) (lf 3424565))) (node (node (lf 123708011454623) (lf 1008922871206674472) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042054213) (lf 1103469878763061256) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500738633) (lf 7305631303900850290696) (lf 66527500738633) (lf 66527500738633)) (lf 3539303))))) (node (node (node (node (node (lf 155653) (lf 3506539) (lf 155653) (lf 155653)) (node (lf 123705863938193) (lf 6040502312) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907571876035) (lf 1130494775062216712) (lf 125907571876035) (lf 125907571876035)) (node (lf 136904835916005) (lf 1044925282631090184) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1269899) (lf 1008900880973791243) (lf 1269899) (lf 1269899)) (node (lf 129205167055019) (lf 9150422830154240180278) (lf 129205167055019) (lf 129205167055019)) (node (lf 12175328513094792527882) (lf 1103509461987557396) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007219) (lf 972878684514615316) (lf 2007219) (lf 2007219))) (node (node (lf 5704425491) (lf 1117015861950873696) (lf 5704425491) (lf 5704425491)) (node (lf 450611) (lf 136351925076026) (lf 450611) (lf 450611)) (node (lf 53332287348821) (lf 137999850700838) (lf 53332287348821) (lf 53332287348821)) (node (lf 3383707) (lf 972868789983707174) (lf 3383707) (lf 3383707))) (node (node (lf 1286173) (lf 8634031075386093895708) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 8634103163766457532500) (lf 12685107357) (lf 12685107357)) (node (lf 7181459523) (lf 134704671424600) (lf 7181459523) (lf 7181459523)) (node (lf 3408183) (lf 15973417070) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 12013887651) (lf 6863008545114027376684) (lf 12013887651) (lf 12013887651)) (node (lf 43435608825923) (lf 1103509461182251016) (lf 43435608825923) (lf 43435608825923)) (node (lf 61030076801067) (lf 108860778528776) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 647185) (lf 102260621656075) (lf 647185) (lf 647185)) (node (lf 97318390292621) (lf 8412670160794827784246) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 1130511268676403222) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 87970996813846) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256777044239291965446) (lf 837755296490520604) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638307680279) (lf 1026926274868363328) (lf 34638307680279) (lf 34638307680279)) (node (lf 136904298930377) (lf 138003608797278) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195157) (lf 14899511390) (lf 3195157) (lf 3195157))) (node (node (lf 103914654638229) (lf 8412724189696705167388) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691372703) (lf 1053965465221333078) (lf 106115691372703) (lf 106115691372703)) (node (lf 13134568226422340206660) (lf 16443277380) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3522881) (lf 118760409858116) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221568645) (lf 105562176487435) (lf 13221568645) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 8486403088396713525292) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035941177349128326) (lf 1130511268005314572) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076833871) (lf 738678309214486540) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1695903) (lf 13422911560) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 123157516910646) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 1130496975293464602) (lf 14295916739) (lf 14295916739)) (node (lf 136905775325369) (lf 8560289131788860375062) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12416458901) (lf 9150359765465805717532) (lf 12416458901) (lf 12416458901)) (node (lf 105015642841239) (lf 1008916274136924232) (lf 105015642841239) (lf 105015642841239)) (node (lf 6241869853) (lf 1130525563401519142) (lf 6241869853) (lf 6241869853)) (node (lf 3211553) (lf 127554489745446) (lf 3211553) (lf 3211553))) (node (node (lf 4228112407) (lf 11543085096) (lf 4228112407) (lf 4228112407)) (node (lf 106115691421857) (lf 1053968763756265562) (lf 106115691421857) (lf 106115691421857)) (node (lf 108203214782563847118798918) (lf 1130531063375659082) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539285))) (node (node (node (lf 1122313) (lf 116557292929064) (lf 1122313) (lf 1122313)) (node (lf 1333122667527872550) (lf 123156845821996) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 119310502125705) (lf 1130496974890811412) (lf 119310502125705) (lf 119310502125705)) (node (lf 1900720) (lf 8191327223218675843084) (lf 1900720) (lf 1900720))) (node (node (lf 792721505079361672) (lf 125353654517846) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16040452263) (lf 9150539925943575281722) (lf 16040452263) (lf 16040452263)) (node (lf 1098997070630109380) (lf 1130500274231050272) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2056381) (lf 1044925284241702944) (lf 2056381) (lf 2056381))) (node (node (lf 32437539397651) (lf 102265050841116) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638576115739) (lf 128656283091016) (lf 34638576115739) (lf 34638576115739)) (node (lf 1843297) (lf 1130514568956166192) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 891817192172601406) (lf 3391789) (lf 3391789))) (node (node (lf 53330676293661) (lf 105558888153128) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624713411) (lf 128658162139236) (lf 13624713411) (lf 13624713411)) (node (lf 8781695141208057757862) (lf 6272523563778688778248) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3514795)))) (node (node (node (node (lf 286731) (lf 3309935) (lf 286731) (lf 286731)) (node (lf 123708011454609) (lf 704552) (lf 123708011454609) (lf 123708011454609)) (node (lf 14295834821) (lf 138001058430984) (lf 14295834821) (lf 14295834821)) (node (lf 136904835915977) (lf 93467615510536) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 80999653353768227677749252) (lf 864791188308672523) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633913991695816810634) (lf 8412580088802280210486) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 15772278987) (lf 1103469879702585366) (lf 15772278987) (lf 15772278987)) (node (lf 2023603) (lf 8191246162823429537812) (lf 2023603) (lf 2023603))) (node (node (lf 10537312403) (lf 15301927012) (lf 10537312403) (lf 10537312403)) (node (lf 3959873587) (lf 9150485886046581620800) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 16443179172) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260681) (lf 11812503600) (lf 3260681) (lf 3260681))) (node (node (lf 18143888187405) (lf 1008892084881113116) (lf 18143888187405) (lf 18143888187405)) (node (lf 864795044787617948) (lf 126458065109076) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15369789635) (lf 138004280049768) (lf 15369789635) (lf 15369789635)) (node (lf 3391803) (lf 107764890763326) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 8264961094718503436332) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687899719) (lf 1130485979237498892) (lf 56630687899719) (lf 56630687899719)) (node (lf 109412288176133265261609002) (lf 118756383326216) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1187979) (lf 12482723851) (lf 1187979) (lf 1187979)) (node (lf 103915728511141) (lf 116560447045686) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198023) (lf 16442900502) (lf 13893198023) (lf 13893198023)) (node (lf 7986798647) (lf 96767089967126) (lf 7986798647) (lf 7986798647))) (node (node (lf 819742003734659206) (lf 1008892084880736284) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 65425170161687) (lf 8412724209487914467392) (lf 65425170161687) (lf 65425170161687)) (node (lf 1117015867454554312) (lf 1130496976098770982) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3227927) (lf 1044957170347343966) (lf 3227927) (lf 3227927))) (node (node (lf 846764701413228692) (lf 8486529180390187106332) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 864796144299327662) (lf 1117018059967332438) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1603340847951945796) (lf 1130525565414785092) (lf 1603340847951945796) (lf 1603340847951945796)) (node (lf 3227975) (lf 122059079008326) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 774704900767711243) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 8634031084182186917932) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 16845471756) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943847) (lf 855774098549620748) (lf 16040943847) (lf 16040943847))) (node (node (lf 1140957193) (lf 116554273030155) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 126456051843126) (lf 7449468971) (lf 7449468971)) (node (lf 46734814781461) (lf 1130511268944838682) (lf 46734814781461) (lf 46734814781461)) (node (lf 1121531563521802424) (lf 87971265249306) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14564139157) (lf 7822239228152575868956) (lf 14564139157) (lf 14564139157)) (node (lf 7010591510958326464662) (lf 1008916274136957000) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 134702523826218) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 8560199070791429079082) (lf 3162407) (lf 3162407))) (node (node (lf 10805829783) (lf 1008906378532012072) (lf 10805829783) (lf 10805829783)) (node (lf 106115557171377) (lf 8486529217773582450784) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108608643239) (lf 16443490398) (lf 128108608643239) (lf 128108608643239)) (lf 3490135))) (node (node (node (lf 9740205138888510980100) (lf 6040125451) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 58827026571307) (lf 9150638997438796218412) (lf 58827026571307) (lf 58827026571307)) (node (lf 128106595131529) (lf 138001058529300) (lf 128106595131529) (lf 128106595131529)) (node (lf 974899) (lf 84672327663636) (lf 974899) (lf 974899))) (node (node (lf 1812127763) (lf 1106006) (lf 1812127763) (lf 1812127763)) (node (lf 91880723694654925561987088) (lf 1116994970223034426) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1098997070629994644) (lf 1130511269347491872) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3187075) (lf 12349341728) (lf 3187075) (lf 3187075))) (node (node (lf 85231410240267290920763402) (lf 8633941003393546321948) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11585104749883086422042) (lf 1026937269984608340) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1585320401457348640) (lf 1130522265537675312) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3522861) (lf 1044939579503476798) (lf 3522861) (lf 3522861))) (node (node (lf 87046201075363972919820304) (lf 1008916274136809512) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161600707) (lf 136355146301546) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 8191020976244990836744) (lf 1908841) (lf 1908841)) (lf 3424613)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10699552943005631823907) (lf 15033172008) (lf 10699552943005631823907) (lf 10699552943005631823907)) (node (lf 117111478853765) (lf 1130512367248523272) (lf 117111478853765) (lf 117111478853765)) (node (lf 16712016073) (lf 891813890416492552) (lf 16712016073) (lf 16712016073))) (node (node (lf 10537279629) (lf 1008906381149601846) (lf 10537279629) (lf 10537279629)) (node (lf 26941055131661) (lf 900819986804178998) (lf 26941055131661) (lf 26941055131661)) (node (lf 1654980) (lf 1103473178237517846) (lf 1654980) (lf 1654980)) (node (lf 1859795) (lf 127553281785876) (lf 1859795) (lf 1859795))) (node (node (lf 14295474325) (lf 1117021358502264843) (lf 14295474325) (lf 14295474325)) (node (lf 12550824099) (lf 8265096213702441074752) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865737) (lf 138001863966788) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244301) (lf 1507492) (lf 3244301) (lf 3244301))) (node (node (lf 10478164982626875817996) (lf 1116978477548617756) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 34638576148527) (lf 123151745499222) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504007331) (lf 1130512370872401982) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 8560181067388035842110) (lf 3244351) (lf 3244351)))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 125355399856260) (lf 100067101294636) (lf 125355399856260) (lf 125355399856260)) (node (lf 98531217821735768159698950) (lf 137999716286476) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1126030764498763978) (lf 738671712144621580) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 1695889) (lf 12885426187) (lf 1695889) (lf 1695889)) (node (lf 846773498580123812) (lf 1116992771199778870) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040714439) (lf 1130525562327777302) (lf 16040714439) (lf 16040714439)) (node (lf 16577781943) (lf 7305766419586253045782) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563860629) (lf 10469310492) (lf 14563860629) (lf 14563860629)) (node (lf 101717107957927) (lf 126456722931776) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909905947) (lf 1130507971215212582) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244315) (lf 999900283486847014) (lf 3244315) (lf 3244315))) (node (node (lf 1302559) (lf 8634112140179386712092) (lf 1302559) (lf 1302559)) (node (lf 860289795624386718) (lf 15704342614) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1099005867797004484) (lf 1103500669249847366) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3457353) (lf 122060286967896) (lf 3457353) (lf 3457353)))) (node (node (node (lf 73735) (lf 85771235803164) (lf 73735) (lf 73735)) (node (lf 1035923583015338118) (lf 1035922479141011500) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745221) (lf 1130485979774369812) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911023) (lf 91268860657676) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473609) (lf 1117009263874179083) (lf 3288473609) (lf 3288473609)) (node (lf 11879702699) (lf 864793389076840506) (lf 11879702699) (lf 11879702699)) (node (lf 12544200349672429731908) (lf 1130522264061280282) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1007723) (lf 828755800259641370) (lf 1007723) (lf 1007723))) (node (node (lf 14564139145) (lf 8412535038512355262492) (lf 14564139145) (lf 14564139145)) (node (lf 9076653869361651826838) (lf 8634085142770878251080) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12913153249393756454942) (lf 1130512369530224682) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3408169) (lf 972878686393663536) (lf 3408169) (lf 3408169))) (node (node (lf 12819095707) (lf 1116992771199516712) (lf 12819095707) (lf 12819095707)) (node (lf 869299194305118368) (lf 9150621011627589025888) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 128108608413863) (lf 1130525566756962392) (lf 128108608413863) (lf 128108608413863)) (lf 3490139))) (node (node (node (lf 13490069641) (lf 126450682626059) (lf 13490069641) (lf 13490069641)) (node (lf 90068884532267570048622602) (lf 7379535399074901999670) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1044945627757707400) (lf 1103490770289606676) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 811091) (lf 101166076821524) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 136347495645195) (lf 12013707411) (lf 12013707411)) (node (lf 11879702701) (lf 9150593969139103825978) (lf 11879702701) (lf 11879702701)) (node (lf 52232641470487) (lf 16442982432) (lf 52232641470487) (lf 52232641470487)) (node (lf 3252619) (lf 108862389141536) (lf 3252619) (lf 3252619))) (node (node (lf 87421711769747) (lf 900805693153017884) (lf 87421711769747) (lf 87421711769747)) (node (lf 102816351084699) (lf 1026937269984641108) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709958062240) (lf 1130534360165761072) (lf 123709958062240) (lf 123709958062240)) (node (lf 3309873) (lf 13289062470) (lf 3309873) (lf 3309873))) (node (node (lf 123705863954589) (lf 13422362664) (lf 123705863954589) (lf 123705863954589)) (node (lf 8338874188302428700867) (lf 1103464381204840456) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500755017) (lf 6272586614173472079880) (lf 66527500755017) (lf 66527500755017)) (lf 3359079)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 1117019159478976552) (lf 15235063971) (lf 15235063971)) (node (lf 15369543813) (lf 1103500665089097736) (lf 15369543813) (lf 15369543813)) (node (lf 61030211084331) (lf 104462731952136) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 11610988677) (lf 12214255627) (lf 11610988677) (lf 11610988677)) (node (lf 1351139264859291660) (lf 109963377180726) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1605772) (lf 134702523662358) (lf 1605772) (lf 1605772)) (node (lf 2040053) (lf 6272586621870053474326) (lf 2040053) (lf 2040053))) (node (node (lf 1237015) (lf 15704612970) (lf 1237015) (lf 1237015)) (node (lf 20669939732) (lf 105559156768832) (lf 20669939732) (lf 20669939732)) (node (lf 15101272277) (lf 2007204) (lf 15101272277) (lf 15101272277)) (node (lf 3211535) (lf 999903581887512638) (lf 3211535) (lf 3211535))) (node (node (lf 88521223397517) (lf 1035913683048022044) (lf 88521223397517) (lf 88521223397517)) (node (lf 11732412989545260630046) (lf 136347495645270) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 59930430972003) (lf 1130525565012131902) (lf 59930430972003) (lf 59930430972003)) (node (lf 3375425) (lf 8191327250706466537534) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 30239724216359) (lf 8633913990591875072044) (lf 30239724216359) (lf 30239724216359)) (node (lf 927851487757353094) (lf 1130500272888872972) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315742821) (lf 738675010679554060) (lf 7315742821) (lf 7315742821))) (node (node (lf 1302663) (lf 1008916276754251848) (lf 1302663) (lf 1302663)) (node (lf 846773498580074636) (lf 12214550582) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6107603027) (lf 1130491477735243802) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161192) (lf 108861718052886) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12416376969) (lf 774704903854850076) (lf 12416376969) (lf 12416376969)) (node (lf 135802505339063) (lf 8265096218100487585864) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584816600607743361050) (lf 16845684774) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3440925) (lf 107763280150566) (lf 3440925) (lf 3440925))) (node (node (lf 6375612447) (lf 136349911810076) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028256) (lf 1117015860944044122) (lf 175926223028256) (lf 175926223028256)) (node (lf 1892455) (lf 1130534361642156102) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 8560289168072744091736) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122439) (lf 10469212167) (lf 1122439) (lf 1122439)) (node (lf 26940786663433) (lf 11543461932) (lf 26940786663433) (lf 26940786663433)) (node (lf 12101532535098123534404) (lf 134701181468692) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1949928) (lf 107761535320076) (lf 1949928) (lf 1949928))) (node (node (lf 11879456909) (lf 123154362794070) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 8633977048683239768122) (lf 11745452199) (lf 11745452199)) (node (lf 12544200349672429617172) (lf 134701181567008) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2056379) (lf 7969849208440028119066) (lf 2056379) (lf 2056379))) (node (node (lf 972878684649324680) (lf 100066027552796) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 16711622839) (lf 9150611991234194735176) (lf 16711622839) (lf 16711622839)) (node (lf 15034212510) (lf 1130531061228175402) (lf 15034212510) (lf 15034212510)) (node (lf 3195179) (lf 8191246178216592326704) (lf 3195179) (lf 3195179))) (node (node (lf 14966841503) (lf 102260621656104) (lf 14966841503) (lf 14966841503)) (node (lf 1597507) (lf 136354475212896) (lf 1597507) (lf 1597507)) (node (lf 135805726941351) (lf 1103509466953613406) (lf 135805726941351) (lf 135805726941351)) (lf 3375457))) (node (node (node (lf 221195) (lf 837764092583575563) (lf 221195) (lf 221195)) (node (lf 129204361732267) (lf 8264979114614571089974) (lf 129204361732267) (lf 129204361732267)) (node (lf 1663051) (lf 9933119508) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 96766955749396) (lf 2023669) (lf 2023669))) (node (node (lf 14161207443) (lf 1138778) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 8634112156672061128762) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038939215151174) (lf 1103503965234642976) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3416479) (lf 127554087092256) (lf 3416479) (lf 3416479))) (node (node (lf 711654513434574986) (lf 109961632350236) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 9224218816401005428890) (lf 8634085149367948017748) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1859683) (lf 138001998348358) (lf 1859683) (lf 1859683)) (node (lf 3473717) (lf 13557497930) (lf 3473717) (lf 3473717))) (node (node (lf 10805813393) (lf 1035944469373550632) (lf 10805813393) (lf 10805813393)) (node (lf 55531042021381) (lf 1130491476527284232) (lf 55531042021381) (lf 55531042021381)) (node (lf 66527500738601) (lf 87970057289736) (lf 66527500738601) (lf 66527500738601)) (lf 3359083))))) (node (node (node (node (node (lf 286725) (lf 3539307) (lf 286725) (lf 286725)) (node (lf 123708011454621) (lf 123151745466408) (lf 123708011454621) (lf 123708011454621)) (node (lf 14295802051) (lf 1130496974085505032) (lf 14295802051) (lf 14295802051)) (node (lf 128108608659657) (lf 91268592222216) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1400971) (lf 1116987273641295883) (lf 1400971) (lf 1400971)) (node (lf 129205167022243) (lf 102266795671606) (lf 129205167022243) (lf 129205167022243)) (node (lf 12175328519692063694858) (lf 1130531059751780372) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2056439) (lf 104463537258516) (lf 2056439) (lf 2056439))) (node (node (lf 5704491029) (lf 15033491552) (lf 5704491029) (lf 5704491029)) (node (lf 483379) (lf 7822320312737077985344) (lf 483379) (lf 483379)) (node (lf 48934106603593) (lf 134701584252970) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178761) (lf 101166479605802) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236565) (lf 9150539909450900865052) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559213) (lf 9150611997831264501844) (lf 12953559213) (lf 12953559213)) (node (lf 7181459491) (lf 138003206307928) (lf 7181459491) (lf 7181459491)) (node (lf 3424567) (lf 999917876880851032) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204363) (lf 3473785) (lf 1204363) (lf 1204363)) (node (lf 15235113123) (lf 7084369473998944649260) (lf 15235113123) (lf 15235113123)) (node (lf 47833655337027) (lf 1130531058946473992) (lf 47833655337027) (lf 47833655337027)) (node (lf 61030076604459) (lf 7969885227341442498568) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385055) (lf 1026922976333217803) (lf 385055) (lf 385055)) (node (lf 103915460059301) (lf 8486457137089800208438) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989319) (lf 1103490770423824406) (lf 6375989319) (lf 6375989319)) (node (lf 8121147479) (lf 11007082518) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546408279781031942) (lf 954848888546983964) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 30239992635415) (lf 1053947873035239488) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272265) (lf 134705745002600) (lf 15101272265) (lf 15101272265)) (node (lf 3227925) (lf 15570600040) (lf 3227925) (lf 3227925))) (node (node (lf 103914654638221) (lf 8486511165991677591580) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015911309487) (lf 1117015860944044118) (lf 105015911309487) (lf 105015911309487)) (node (lf 1603340847951945826) (lf 16845930564) (lf 1603340847951945826) (lf 1603340847951945826)) (node (lf 3547567) (lf 122058944790596) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 9060401163) (lf 10000375941) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 109962706092076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 1130512367516958732) (lf 1646665) (lf 1646665)) (node (lf 13503516619794991923246) (lf 828750301761896460) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695919) (lf 116557292945492) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 8486529194683838267446) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 1130500273828397082) (lf 14295916691) (lf 14295916691)) (node (lf 136904835801273) (lf 738678310154010650) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14563942549) (lf 94568469331996) (lf 14563942549) (lf 14563942549)) (node (lf 100617327796375) (lf 1053952271081717832) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321749) (lf 1130531060959739942) (lf 6510321749) (lf 6510321749)) (node (lf 3244321) (lf 882806693443436586) (lf 3244321) (lf 3244321))) (node (node (lf 6375596055) (lf 837769590141796392) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389105) (lf 15435874394) (lf 106115691389105) (lf 106115691389105)) (node (lf 108203214782563847118798886) (lf 1130534361910591562) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359063))) (node (node (node (lf 40134925950981) (lf 116553870016523) (lf 40134925950981) (lf 40134925950981)) (node (lf 1333122667058085896) (lf 9150611975841031946284) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 128106595147913) (lf 1103478675661520916) (lf 128106595147913) (lf 128106595147913)) (node (lf 1007735) (lf 82473304375316) (lf 1007735) (lf 1007735))) (node (node (lf 1204243) (lf 126452897726550) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 116560715481146) (lf 16040583343) (lf 16040583343)) (node (lf 1098997070630109332) (lf 134702523744288) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2007229) (lf 91270202834976) (lf 2007229) (lf 2007229))) (node (node (lf 50029725442067) (lf 7379562406379015110684) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638576050203) (lf 136352864600136) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018337) (lf 16443113520) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440941) (lf 12752191550) (lf 3440941) (lf 3440941))) (node (node (lf 53330676293649) (lf 105559156588584) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161584323) (lf 136354743648356) (lf 14161584323) (lf 14161584323)) (node (lf 9076843046387410583718) (lf 76974940848136) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539297)))) (node (node (node (node (lf 286739) (lf 3342703) (lf 286739) (lf 286739)) (node (lf 8265006124671624773776) (lf 737320) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15369576645) (lf 1130507969201946632) (lf 15369576645) (lf 15369576645)) (node (lf 16712016101) (lf 96766150443016) (lf 16712016101) (lf 16712016101))) (node (node (lf 9887580933094851559428) (lf 900819990092513334) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8633913990596238000266) (lf 9150449851752004452406) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15772246211) (lf 1130491477466808342) (lf 15772246211) (lf 15772246211)) (node (lf 2056419) (lf 111060607123476) (lf 2056419) (lf 2056419))) (node (node (lf 14295408787) (lf 15301640203) (lf 14295408787) (lf 14295408787)) (node (lf 12550856883) (lf 109964048269376) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882121) (lf 12349374587) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293449) (lf 972874287541846064) (lf 3293449) (lf 3293449))) (node (node (lf 51129505521685) (lf 1026906483659030556) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564735) (lf 9150639019429028773972) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 138004682702958) (lf 15369789603) (lf 15369789603)) (node (lf 3473723) (lf 108864402407486) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 94569074278532) (lf 8412535047308448284716) (lf 94569074278532) (lf 94569074278532)) (node (lf 98530627489893313900199942) (lf 1130488178260787212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 109412288167125515646877738) (lf 122054918258696) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1187975) (lf 105562176667712) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 100061598629942) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 16845553686) (lf 14966972619) (lf 14966972619)) (node (lf 7986667575) (lf 12349259798) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805764245) (lf 1026906483658653724) (lf 10805764245) (lf 10805764245)) (node (lf 11437512784544503578662) (lf 9150593972437638709312) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52233044189259) (lf 1130500274633703462) (lf 52233044189259) (lf 52233044189259)) (node (lf 3277079) (lf 855785095410728998) (lf 3277079) (lf 3277079))) (node (node (lf 846764701413228684) (lf 8634103132980131954716) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 864796144299327646) (lf 15301640278) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 128108474425541) (lf 1130514570432561222) (lf 128108474425541) (lf 128108474425541)) (node (lf 3260743) (lf 127556637229126) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221666949) (lf 954848888546885643) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298467) (lf 9150539918246993887276) (lf 127005875298467) (lf 127005875298467)) (node (lf 57730333745223) (lf 1130525561656688652) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943823) (lf 909817294078165004) (lf 16040943823) (lf 16040943823))) (node (node (lf 2214731789) (lf 1008922873824018516) (lf 2214731789) (lf 2214731789)) (node (lf 4228243495) (lf 128655075131446) (lf 4228243495) (lf 4228243495)) (node (lf 51133264076821) (lf 1130512368456482842) (lf 51133264076821) (lf 51133264076821)) (node (lf 9187586568371679461560) (lf 909817295017689114) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12416458889) (lf 819740899860201500) (lf 12416458889) (lf 12416458889)) (node (lf 9076653869361651925158) (lf 13422510152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034775) (lf 138001058709546) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227943) (lf 855785096081817648) (lf 3227943) (lf 3227943))) (node (node (lf 12819112095) (lf 1026920777309929512) (lf 12819112095) (lf 12819112095)) (node (lf 106115557105825) (lf 8634103170363527299168) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407277777095) (lf 16846143582) (lf 131407277777095) (lf 131407277777095)) (lf 3359067))) (node (node (node (lf 79791760605864921497911300) (lf 123154362794024) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831877675) (lf 128654404042796) (lf 58827831877675) (lf 58827831877675)) (node (lf 128107668906121) (lf 1130507970007253012) (lf 128107668906121) (lf 128107668906121)) (node (lf 1007715) (lf 738678309751357460) (lf 1007715) (lf 1007715))) (node (node (lf 3422740499) (lf 704523) (lf 3422740499) (lf 3422740499)) (node (lf 11215841098488869093392) (lf 12482953274) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232775721031) (lf 1103490771094913056) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195139) (lf 972878685319921696) (lf 3195139) (lf 3195139))) (node (node (lf 85232590831888008332066826) (lf 9150449837458353291292) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105016045559963) (lf 1053958868151484500) (lf 105016045559963) (lf 105016045559963)) (node (lf 1585320401323098144) (lf 1130525564072607792) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3178801) (lf 891820490707484740) (lf 3178801) (lf 3178801))) (node (node (lf 10625756967207516225552) (lf 1026930672914726952) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235342531) (lf 1130480481410842632) (lf 15235342531) (lf 15235342531)) (node (lf 66527500755045) (lf 7305586267904576503816) (lf 66527500755045) (lf 66527500755045)) (lf 3457381)))) (node (node (node (node (lf 1106053) (lf 3473779) (lf 1106053) (lf 1106053)) (node (lf 11208532131) (lf 1035953265466703912) (lf 11208532131) (lf 11208532131)) (node (lf 125907571875973) (lf 1130514566271811592) (lf 125907571875973) (lf 125907571875973)) (node (lf 1117020816129425608) (lf 12349145096) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11611021453) (lf 1026920777309929483) (lf 11611021453) (lf 11611021453)) (node (lf 59926672416781) (lf 8265042165009354391606) (lf 59926672416781) (lf 59926672416781)) (node (lf 13557596300) (lf 1130494776001740822) (lf 13557596300) (lf 13557596300)) (node (lf 1859763) (lf 130851816718356) (lf 1859763) (lf 1859763))) (node (node (lf 14295408773) (lf 15704342535) (lf 14295408773) (lf 14295408773)) (node (lf 12550824083) (lf 8634031095177303195712) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769417) (lf 134703463301190) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260685) (lf 118759605174360) (lf 3260685) (lf 3260685))) (node (node (lf 10478164980977407000588) (lf 10469687324) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 96111964126363120197550110) (lf 125351037190230) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15772442819) (lf 1130514569895690302) (lf 15772442819) (lf 15772442819)) (node (lf 3277119) (lf 118760007204926) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409359877) (lf 3441021) (lf 1409359877) (lf 1409359877)) (node (lf 125355869642884) (lf 7084387488397454164012) (lf 125355869642884) (lf 125355869642884)) (node (lf 113812943986883) (lf 1103473177566429196) (lf 113812943986883) (lf 113812943986883)) (node (lf 1126030764498763946) (lf 828743704692031500) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 1302667) (lf 954873081225707592) (lf 1302667) (lf 1302667)) (node (lf 792728653582860428) (lf 12214517814) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040845519) (lf 1103509462121775126) (lf 16040845519) (lf 16040845519)) (node (lf 136356019617974) (lf 7969849206241004863510) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 10805764233) (lf 6715389547731715719196) (lf 10805764233) (lf 10805764233)) (node (lf 101717107957911) (lf 128655746220096) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909840411) (lf 1103490771497566246) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293467) (lf 7969849215037097885734) (lf 3293467) (lf 3293467))) (node (node (lf 2214846491) (lf 126454307012636) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 16643981398) (lf 1581121) (lf 1581121)) (node (lf 1099005867797004452) (lf 1103503967784779846) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3195211) (lf 127557845188696) (lf 3195211) (lf 3195211)))) (node (node (node (lf 188423) (lf 85767946993675) (lf 188423) (lf 188423)) (node (lf 1035927981061849222) (lf 1116987273641639980) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166948361) (lf 1130488178797658132) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411994831) (lf 96766418878476) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3288604689) (lf 14228185172) (lf 3288604689) (lf 3288604689)) (node (lf 11879702695) (lf 8633941019886220738618) (lf 11879702695) (lf 11879702695)) (node (lf 12544200349672429731860) (lf 1130525562596212762) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1007707) (lf 7453250302382673575962) (lf 1007707) (lf 1007707))) (node (node (lf 828750302433935496) (lf 8486322014807327686684) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9076653868811560468630) (lf 9150593976835685220424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913148743045081579550) (lf 1130514568553513002) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3457321) (lf 7969849220534656024624) (lf 3457321) (lf 3457321))) (node (node (lf 14966579355) (lf 12214255656) (lf 14966579355) (lf 14966579355)) (node (lf 869299194305052832) (lf 126458870415456) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 131407143526599) (lf 1103509466550960216) (lf 131407143526599) (lf 131407143526599)) (lf 3539291))) (node (node (node (lf 900799099506311300) (lf 1105960) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90068884532267569981440010) (lf 7822257256844736544822) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8560262138234951729288) (lf 1130512368053829652) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 811059) (lf 11007066132) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 737287) (lf 14161191059) (lf 14161191059)) (node (lf 12953460911) (lf 123157785346106) (lf 12953460911) (lf 12953460911)) (node (lf 47834326425623) (lf 16845635616) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260675) (lf 8191246169420499304480) (lf 3260675) (lf 3260675))) (node (node (lf 102815008792731) (lf 8265042150715703230492) (lf 102815008792731) (lf 102815008792731)) (node (lf 9224227824150620029098) (lf 1117009263874228308) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101313184) (lf 134702926594110) (lf 15101313184) (lf 15101313184)) (node (lf 3375413) (lf 972886383511928902) (lf 3375413) (lf 3375413))) (node (node (lf 12953329823) (lf 116554004594728) (lf 12953329823) (lf 12953329823)) (node (lf 1613893) (lf 1130485978969063432) (lf 1613893) (lf 1613893)) (node (lf 66527500754985) (lf 84671522357256) (lf 66527500754985) (lf 66527500754985)) (lf 3408231)))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 15435874344) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182341) (lf 1130522262853320712) (lf 125908377182341) (lf 125908377182341)) (node (lf 59930565173323) (lf 7969849198544423469064) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 11611119757) (lf 900822184887795723) (lf 11611119757) (lf 11611119757)) (node (lf 1351139265060642828) (lf 954863182332723254) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 1695823) (lf 138001058545686) (lf 1695823) (lf 1695823)) (node (lf 2007269) (lf 7010456384819777716246) (lf 2007269) (lf 2007269))) (node (node (lf 10256632915856606773254) (lf 16644104312) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2523156) (lf 1008911876090413120) (lf 2523156) (lf 2523156)) (node (lf 136903762026697) (lf 2056356) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244303) (lf 13288898630) (lf 3244303) (lf 3244303))) (node (node (lf 86322065875085) (lf 1053928081825939484) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691405495) (lf 737366) (lf 106115691405495) (lf 106115691405495)) (node (lf 57731139264581) (lf 1103509464806129726) (lf 57731139264581) (lf 57731139264581)) (node (lf 3408193) (lf 8560289153779092930622) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 56628003282983) (lf 102266124582956) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486430125394151096454) (lf 134702523580428) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742765) (lf 6272586616372495335436) (lf 7315742765) (lf 7315742765))) (node (node (lf 1433735) (lf 1035937874518523976) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 8412724203990356328502) (lf 1433647) (lf 1433647)) (node (lf 5704933443) (lf 134701181517850) (lf 5704933443) (lf 5704933443)) (node (lf 206716307161176) (lf 8191246163922941165590) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14563860617) (lf 8264916049926136627228) (lf 14563860617) (lf 14563860617)) (node (lf 101717107859607) (lf 8486457146985404858440) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825607806998102042) (lf 1103500667102363686) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3490077) (lf 108862791794726) (lf 3490077) (lf 3490077))) (node (node (lf 2080595991) (lf 819749693805658152) (lf 2080595991) (lf 2080595991)) (node (lf 1441187619047604256) (lf 15033172058) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029942616135) (lf 16845979722) (lf 61029942616135) (lf 61029942616135)) (lf 3424597))) (node (node (node (lf 1237127) (lf 10470088732) (lf 1237127) (lf 1237127)) (node (lf 57727649128487) (lf 8412724198492798189612) (lf 57727649128487) (lf 57727649128487)) (node (lf 119310502125765) (lf 137999716352020) (lf 119310502125765) (lf 119310502125765)) (node (lf 15973810352) (lf 108861046964236) (lf 15973810352) (lf 15973810352))) (node (node (lf 10805715081) (lf 123154631229526) (lf 10805715081) (lf 10805715081)) (node (lf 12819226795) (lf 109963645616186) (lf 12819226795) (lf 12819226795)) (node (lf 119311307530389) (lf 137999716450336) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007725) (lf 108861986488346) (lf 1007725) (lf 1007725))) (node (node (lf 972878685320429704) (lf 837755298638151708) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 16711688377) (lf 125357748158536) (lf 16711688377) (lf 16711688377)) (node (lf 123160269275294) (lf 1130534359763107882) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260715) (lf 118759067680816) (lf 3260715) (lf 3260715))) (node (node (lf 8191210140627843104918) (lf 1053944574500093992) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4765294659) (lf 9150621013826612281444) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 1130531064717836382) (lf 131407143297191) (lf 131407143297191)) (lf 3408225))) (node (node (node (lf 352267) (lf 900814492534374444) (lf 352267) (lf 352267)) (node (lf 102815948431523) (lf 8412553067204515938358) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829979639883) (lf 16845537300) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056437) (lf 882806691967041556) (lf 2056437) (lf 2056437))) (node (node (lf 14161240211) (lf 1026943869403299936) (lf 14161240211) (lf 14161240211)) (node (lf 12953460881) (lf 126456320278586) (lf 12953460881) (lf 12953460881)) (node (lf 103367511432038939215151126) (lf 1130525562998865952) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3449251) (lf 8191327234213792120864) (lf 3449251) (lf 3449251))) (node (node (lf 837756402579759242) (lf 954848888681562140) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 9224227823600260169882) (lf 9150593983432754987092) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6913040483) (lf 138002266783818) (lf 6913040483) (lf 6913040483)) (node (lf 3506485) (lf 14497022040) (lf 3506485) (lf 3506485))) (node (node (lf 12953329821) (lf 1053958868151468072) (lf 12953329821) (lf 12953329821)) (node (lf 11953940559313576148996) (lf 134701181370376) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731139051561) (lf 891802895300214792) (lf 57731139051561) (lf 57731139051561)) (lf 3391851))))) (node (node (node (node (node (lf 548869) (lf 3211631) (lf 548869) (lf 548869)) (node (lf 15100813457) (lf 125351037157416) (lf 15100813457) (lf 15100813457)) (node (lf 15369543875) (lf 1130500272620437512) (lf 15369543875) (lf 15369543875)) (node (lf 16712016103) (lf 8560036922513145774088) (lf 16712016103) (lf 16712016103))) (node (node (lf 1663115) (lf 11543085067) (lf 1663115) (lf 1663115)) (node (lf 6862972516324592599178) (lf 7379562420672666271798) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99740291233317385788735498) (lf 1130534358286712852) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023651) (lf 107762072190996) (lf 2023651) (lf 2023651))) (node (node (lf 5704425477) (lf 15033171979) (lf 5704425477) (lf 5704425477)) (node (lf 417827) (lf 900825484630753344) (lf 417827) (lf 417827)) (node (lf 66526426882133) (lf 138000119136298) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211529) (lf 909820594223661098) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236557) (lf 116558702215196) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559197) (lf 125358553464916) (lf 12953559197) (lf 12953559197)) (node (lf 15504023779) (lf 134705074077790) (lf 15504023779) (lf 15504023779)) (node (lf 3522871) (lf 1071975470918910040) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335435) (lf 3506553) (lf 1335435) (lf 1335435)) (node (lf 8338730055520019054755) (lf 7822239236948668891180) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47834058006599) (lf 1130534357481406472) (lf 47834058006599) (lf 47834058006599)) (node (lf 58830516477995) (lf 8191246156226359771144) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 647215) (lf 1053944574500093959) (lf 647215) (lf 647215)) (node (lf 95119232770189) (lf 8634031089679745056822) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 1130512368188047382) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 8191102048734865047574) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 85767678656540) (lf 12282159251) (lf 12282159251)) (node (lf 34638307581975) (lf 1116998268757950528) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950553) (lf 138004279885928) (lf 16711950553) (lf 16711950553)) (node (lf 3162391) (lf 999917875538673752) (lf 3162391) (lf 3162391))) (node (node (lf 103914386137229) (lf 9150593952646429409308) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015911309471) (lf 15033172054) (lf 105015911309471) (lf 105015911309471)) (node (lf 1603338648727339076) (lf 1103500669115629636) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3178821) (lf 127556503011396) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074117765) (lf 85770966990876) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 954857685043019820) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166964805) (lf 1130514566540247052) (lf 48933166964805) (lf 48933166964805)) (node (lf 1648378493627121710) (lf 87970325725196) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 7600842271574581133446) (lf 116554004594699) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 8634103147273783115830) (lf 3154468903) (lf 3154468903)) (node (lf 116562394103954) (lf 138001058578458) (lf 116562394103954) (lf 116562394103954)) (node (lf 1121531563521933528) (lf 6272613645666841002010) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12416360585) (lf 6863008536317934354460) (lf 12416360585) (lf 12416360585)) (node (lf 105015642742935) (lf 1117002666804428872) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321693) (lf 1130534359494672422) (lf 6510321693) (lf 6510321693)) (node (lf 3277089) (lf 891813892698193962) (lf 3277089) (lf 3277089))) (node (node (lf 6375858207) (lf 954863182198259752) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389089) (lf 15704342618) (lf 106115691389089) (lf 106115691389089)) (node (lf 108203214755541699262988326) (lf 16443441240) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3408215))) (node (node (node (lf 40134926016521) (lf 9060401192) (lf 40134926016521) (lf 40134926016521)) (node (lf 1333122667527872520) (lf 125355869110316) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 128107668906181) (lf 1130500273425743892) (lf 128107668906181) (lf 128107668906181)) (node (lf 974947) (lf 738675011216424980) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 126450683002891) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 102260621885498) (lf 1450033) (lf 1450033)) (node (lf 9002984002601856041108) (lf 138001058627616) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16779215036) (lf 8560036935707285307424) (lf 16779215036) (lf 16779215036))) (node (node (lf 50031738724379) (lf 864776896402423836) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104751532957909034) (lf 116554273046612) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1585320401457348696) (lf 16845766704) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457325) (lf 972881985465417790) (lf 3457325) (lf 3457325))) (node (node (lf 10625612834976808796176) (lf 1116998268757737512) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235326147) (lf 128658296356966) (lf 15235326147) (lf 15235326147)) (node (lf 9076870068535266164902) (lf 828743704423596040) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375461)))) (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 1026943867054456872) (lf 1335331) (lf 1335331)) (node (lf 13490495621) (lf 1103489669972656136) (lf 13490495621) (lf 13490495621)) (node (lf 15638241481) (lf 855785093397463048) (lf 15638241481) (lf 15638241481))) (node (node (lf 9887652990688889487364) (lf 954863185621057590) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8633913991695749628042) (lf 105565330604086) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1053955576127045770) (lf 134701181485078) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2056403) (lf 118757188632596) (lf 2056403) (lf 2056403))) (node (node (lf 117108525670547) (lf 15436144742) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388643) (lf 954868679890862144) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332425) (lf 16845832356) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178765) (lf 107764488896580) (lf 3178765) (lf 3178765))) (node (node (lf 51129505521677) (lf 1035913683047989276) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738356244535) (lf 128657088397396) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772475619) (lf 1103489673596534846) (lf 15772475619) (lf 15772475619)) (node (lf 3506491) (lf 7969885257028256448574) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355869642914) (lf 8486322023603420708908) (lf 125355869642914) (lf 125355869642914)) (node (lf 98531217785703672605851654) (lf 1130491476795719692) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176132714901618730) (lf 127552476479496) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1302673) (lf 1053947873035026439) (lf 1302673) (lf 1302673)) (node (lf 103915728511117) (lf 1008906378532274230) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714443) (lf 1130522263792844822) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 972878684648833046) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659209) (lf 1053928081825529884) (lf 10134659209) (lf 10134659209)) (node (lf 11437512784544503578646) (lf 123158187999296) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52233044189211) (lf 134702523793446) (lf 52233044189211) (lf 52233044189211)) (node (lf 3293463) (lf 12349390886) (lf 3293463) (lf 3293463))) (node (node (lf 846763051944411276) (lf 9150611967044938924060) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 864796144299262110) (lf 15435874390) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 125909316706469) (lf 16443293766) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293511) (lf 8191327255104513048646) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221798021) (lf 85770967367708) (lf 13221798021) (lf 13221798021)) (node (lf 127005875364007) (lf 116559775957036) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964745) (lf 1130531059214909452) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943791) (lf 11007000588) (lf 16040943791) (lf 16040943791))) (node (node (lf 3288473613) (lf 1026937269984591883) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 136351656640566) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 1130514567479771162) (lf 48933972254741) (lf 48933972254741)) (node (lf 1121530463204868280) (lf 6272640667264605274138) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14563942537) (lf 819740900128636956) (lf 14563942537) (lf 14563942537)) (node (lf 9076653869361651925142) (lf 8412724213885960978504) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690001999) (lf 1130507971483648042) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260711) (lf 882806693846089776) (lf 3260711) (lf 3260711))) (node (node (lf 14966595743) (lf 1035927976698888232) (lf 14966595743) (lf 14966595743)) (node (lf 106115288670369) (lf 9150612004428334268512) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407277777063) (lf 16846225512) (lf 131407277777063) (lf 131407277777063)) (lf 3391835))) (node (node (node (lf 9740205152083120300038) (lf 125353386082344) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 90067113590792198824411146) (lf 136350985551916) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1044953874296258756) (lf 1103489670777962516) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1007699) (lf 828750302298767380) (lf 1007699) (lf 1007699))) (node (node (lf 10134659219) (lf 1138774) (lf 10134659219) (lf 10134659219)) (node (lf 11215908654132681342992) (lf 1053944574500356154) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232775720983) (lf 1130512368859136032) (lf 52232775720983) (lf 52232775720983)) (node (lf 3219847) (lf 104464342564896) (lf 3219847) (lf 3219847))) (node (node (lf 85232590957989897477251082) (lf 105563585773596) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 103916399583387) (lf 1117009263874195540) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025179297) (lf 1103509463866605616) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244337) (lf 13154844740) (lf 3244337) (lf 3244337))) (node (node (lf 10805829789) (lf 1035937872303685672) (lf 10805829789) (lf 10805829789)) (node (lf 14161633475) (lf 1103463281693196296) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498697) (lf 82472499068936) (lf 57731273498697) (lf 57731273498697)) (lf 3506533)))) (node (node (node (node (lf 1138821) (lf 3506547) (lf 1138821) (lf 1138821)) (node (lf 11476967587) (lf 1117018059967332392) (lf 11476967587) (lf 11476967587)) (node (lf 15369674949) (lf 16442785800) (lf 15369674949) (lf 15369674949)) (node (lf 1925227) (lf 972878683709308936) (lf 1925227) (lf 1925227))) (node (node (lf 95118293049477) (lf 1035927978913873974) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351106279510458380) (lf 8486403093894271664182) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1654924) (lf 1130496975025029142) (lf 1654924) (lf 1654924)) (node (lf 1728691) (lf 8191327227616722354196) (lf 1728691) (lf 1728691))) (node (node (lf 117108525670533) (lf 15704580202) (lf 117108525670533) (lf 117108525670533)) (node (lf 2523186) (lf 9150539929242110165056) (lf 2523186) (lf 2523186)) (node (lf 123709622493385) (lf 138001998184518) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293453) (lf 127555698196584) (lf 3293453) (lf 3293453))) (node (node (lf 10478164982626875768844) (lf 1008892084881145884) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 11732417495893935505438) (lf 126450683035734) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15772442787) (lf 16845881406) (lf 15772442787) (lf 15772442787)) (node (lf 3326271) (lf 122058542137406) (lf 3326271) (lf 3326271)))) (node (node (node (lf 4630585349) (lf 3473789) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 7822257251347178405932) (lf 1368103) (lf 1368103)) (node (lf 127007083520195) (lf 1130494775330652172) (lf 127007083520195) (lf 127007083520195)) (node (lf 1126030764498567338) (lf 81373255860236) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1433739) (lf 954873077803057163) (lf 1433739) (lf 1433739)) (node (lf 846773498580123788) (lf 1008906378532306998) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1728595) (lf 1130531059885998102) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 8191210135125922136086) (lf 2039929) (lf 2039929))) (node (node (lf 12416458903) (lf 6862963500321660567580) (lf 12416458903) (lf 12416458903)) (node (lf 105015777091751) (lf 136352327729216) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608357357961290) (lf 1130512369261789222) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3375389) (lf 8191210143922015158310) (lf 3375389) (lf 3375389))) (node (node (lf 2214846487) (lf 9150638988642703196188) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 1026943867054456922) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099004218327990436) (lf 1130525565549002822) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3293515) (lf 130856380121176) (lf 3293515) (lf 3293515)))) (node (node (node (lf 319495) (lf 1026906483658555403) (lf 319495) (lf 319495)) (node (lf 1035927981531652230) (lf 11543429164) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259970569) (lf 1103469879568367636) (lf 57729259970569) (lf 57729259970569)) (node (lf 1076488969238724782) (lf 855785093665898508) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 9731940489) (lf 14227767307) (lf 9731940489) (lf 9731940489)) (node (lf 12819243183) (lf 105565599039546) (lf 12819243183) (lf 12819243183)) (node (lf 12544182333624451366932) (lf 1130531060154433562) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1007675) (lf 855785094605422618) (lf 1007675) (lf 1007675))) (node (node (lf 972865490509791368) (lf 8633895967397272535068) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12953526455) (lf 123158724870216) (lf 12953526455) (lf 12953526455)) (node (lf 15034212558) (lf 16845717546) (lf 15034212558) (lf 15034212558)) (node (lf 3522857) (lf 107763951239216) (lf 3522857) (lf 3522857))) (node (node (lf 12819095703) (lf 954865381221548072) (lf 12819095703) (lf 12819095703)) (node (lf 869299194036617376) (lf 9150639026026098540640) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 131407143526567) (lf 1044953869060997208) (lf 131407143526567) (lf 131407143526567)) (lf 3277151))) (node (node (node (lf 1138699) (lf 327691) (lf 1138699) (lf 1138699)) (node (lf 96218878664867) (lf 837769592020877366) (lf 96218878664867) (lf 96218878664867)) (node (lf 1044953874296258696) (lf 1130514567077117972) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 679987) (lf 91269397528596) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 1106010) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 8486529196882861523002) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641372183) (lf 1103500666699710496) (lf 52232641372183) (lf 52232641372183)) (node (lf 3285391) (lf 8560181050895361425440) (lf 3285391) (lf 3285391))) (node (node (lf 102814874558611) (lf 8486403079600620503068) (lf 102814874558611) (lf 102814874558611)) (node (lf 9224227824150620029082) (lf 14227816532) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709958062240) (lf 138001461477438) (lf 123709958062240) (lf 123709958062240)) (node (lf 3391797) (lf 999907981276201030) (lf 3391797) (lf 3391797))) (node (node (lf 15100813471) (lf 116554273030184) (lf 15100813471) (lf 15100813471)) (node (lf 46734143692867) (lf 1130488177992351752) (lf 46734143692867) (lf 46734143692867)) (node (lf 57731273269289) (lf 6125039683181291503624) (lf 57731273269289) (lf 57731273269289)) (lf 3457383)))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 15704342568) (lf 12013854883) (lf 12013854883)) (node (lf 8412670170696942895236) (lf 1103503963624030216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 59930564976683) (lf 8191210127429340741640) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 6346382602072256233604) (lf 954865381221548043) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 954863182601158710) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 1130507970141470742) (lf 5302214727) (lf 5302214727)) (node (lf 2007253) (lf 828750302432985110) (lf 2007253) (lf 2007253))) (node (node (lf 10256777031044682629126) (lf 16643981323) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1499191) (lf 1116998268757917760) (lf 1499191) (lf 1499191)) (node (lf 14564368585) (lf 134704671260760) (lf 14564368585) (lf 14564368585)) (node (lf 3260687) (lf 1044943976207810630) (lf 3260687) (lf 3260687))) (node (node (lf 103914386186381) (lf 1116978477548650524) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691405487) (lf 1026943867054456918) (lf 106115691405487) (lf 106115691405487)) (node (lf 59930162520133) (lf 1130531062570352702) (lf 59930162520133) (lf 59930162520133)) (node (lf 3440961) (lf 108864805060676) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000343173) (lf 9060024331) (lf 10000343173) (lf 10000343173)) (node (lf 56628540153895) (lf 105564659515436) (lf 56628540153895) (lf 56628540153895)) (node (lf 1035937878814244998) (lf 138001058463756) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693613) (lf 828747003226963980) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695879) (lf 13422878792) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 8486511180285328752694) (lf 3288719403) (lf 3288719403)) (node (lf 5704933395) (lf 137999716401178) (lf 5704933395) (lf 5704933395)) (node (lf 206716307046488) (lf 118757322850326) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 14564139159) (lf 8412490002516081475612) (lf 14564139159) (lf 14564139159)) (node (lf 135802102669479) (lf 9150539933640156676168) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321755) (lf 1130522264866586662) (lf 6510321755) (lf 6510321755)) (node (lf 3522845) (lf 8560181054193896308774) (lf 3522845) (lf 3522845))) (node (node (lf 4228112411) (lf 1026915279751708712) (lf 4228112411) (lf 4228112411)) (node (lf 175926222913568) (lf 1117018059967332442) (lf 175926222913568) (lf 175926222913568)) (node (lf 57731273252903) (lf 1130522267282505802) (lf 57731273252903) (lf 57731273252903)) (lf 3473749))) (node (node (node (lf 1368199) (lf 10469212171) (lf 1368199) (lf 1368199)) (node (lf 57727112241161) (lf 8486511174787770613804) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 1103473178103300116) (lf 128106595147973) (lf 128106595147973)) (node (lf 1949872) (lf 118756651761676) (lf 1949872) (lf 1949872))) (node (node (lf 11879456905) (lf 125353386082390) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 8486457139288823463994) (lf 16040452267) (lf 16040452267)) (node (lf 117112149942421) (lf 1130494776672829472) (lf 117112149942421) (lf 117112149942421)) (node (lf 893021) (lf 8191327230915257237530) (lf 893021) (lf 893021))) (node (node (lf 972878685320413320) (lf 8633913981795782049820) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 136352328261814) (lf 9150620998433449492552) (lf 136352328261814) (lf 136352328261814)) (node (lf 123160269275294) (lf 1130507971886301232) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309867) (lf 127555160834096) (lf 3309867) (lf 3309867))) (node (node (lf 1318945) (lf 1116994970222805032) (lf 1318945) (lf 1318945)) (node (lf 5033746499) (lf 126459138850916) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266394310) (lf 1130534363252768862) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440993))) (node (node (node (lf 614411) (lf 954857684640038923) (lf 614411) (lf 614411)) (node (lf 129204227498147) (lf 8486340043499488362550) (lf 129204227498147) (lf 129204227498147)) (node (lf 58829979607107) (lf 1103500665894404116) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007267) (lf 891813891221798932) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 1026943867054456843) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864788446912544912) (lf 9150639005135377612858) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511405016791359471638) (lf 1130531060557086752) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3514795) (lf 891803996690890790) (lf 3514795) (lf 3514795))) (node (node (lf 837755303000948874) (lf 8412670146501176623132) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12953559227) (lf 123159530176596) (lf 12953559227) (lf 12953559227)) (node (lf 7181475939) (lf 2007224) (lf 7181475939) (lf 7181475939)) (node (lf 3522869) (lf 14899675230) (lf 3522869) (lf 3522869))) (node (node (lf 15100813469) (lf 1117009263874179112) (lf 15100813469) (lf 15100813469)) (node (lf 13490495683) (lf 137999716253704) (lf 13490495683) (lf 13490495683)) (node (lf 66527500509225) (lf 11006967816) (lf 66527500509225) (lf 66527500509225)) (lf 3441003))))))
set_option maxRecDepth 524288 in
private def p36717 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x455640d874ca2a7047464b515184b62ffa8a7c2931a0d45363a2914b90361c22896c05704b644b28a1c0d52286337a8a4c31f07560ed417851479a72407469b514580aa02a43b98124a287034c0a68c02a28313dc2b08d42a27f20f43c4513d87c6126a89dc0c3076544e636c9137a03a36c289ac0d501a62fea899c317226341a435d512f836e06f465d512d806a01a2895c6db0d221a140e690b706a20eca894cd390b8236b2893c82d0e21428685082eca24b1b646608ccf0b8240746664fdd8cf21b847ee8810a24736c41d68dcca243011c04f511f840a0f6280ccd39182a442c0699018a23b1c64415870ea237020401e809ea2331b8c09a9117825e06aa88ac6e3007a00fc0d751138946129c6d651118e3a02a2175c0a90e321c7437586f30e0a1eac175806c8df31be4176510f80ae016469b510d841e0a3a885c211048944261ef84f70865441e014828ea20b0b741475103a1b2338a880c6d90946129c6b1901d1ac143fe31283df0a6a121a852c0832149002603e8293019e002287ed01d1b6d43ee666901d199d43e607586f6a1ef01a4001811ca1eb1dcc05446f78dee02a2879c81b0e551dce395881b0e391bde37b871e85df02a439082ef0df31be43b947598eb233540e28c888eb306f40e08cb285d7001c2174009858a1b6417590a30eda002402a80590dd6325c6538759203a09c4878c625195143be03d807d198543b60698c18834302040d0909aa1d720ac39346ef80aa1bba874c0690152427e84f8704a1cf0b8402f833704a1344e6898bff0896345a872c5bb0865438e1da81e6a1c31b6c1e283370755437e18f83b521ad1bde37b872d0239437616080570db602a4851871d076a1bcc1d5874d063e090a86dc3b5063e0eaa86cc19b2181435e175901704851d2e415874aa1ab20b439850d38dc61b6c36c82b70576021416e90cea1a30aec867c217051d43362568560a19720b438d50c9839a1b6c16b83c9075d421e37186db210d431e36d83af018e0ed424e90c583ce430e054909f0e81430636d90bf810605f284ed09d030e020462850bd87660b5c1ec50958d221a1402e805f06a2425285dc0af05fd42e6375870500d142de36d81cd078e0eba859c21121651bbe07580a90e321c6c38e86eb0dde1bcc3a087310e5607a40b6854d023d42d60e9907ea167015c12d811d04861cb4858c8090e9d42be08e80690e4e20ac3824723905a1c8a855c6db0db202148555001810e40023fec8330ff942b63a880a90df21c82852c6db214942ae16e828a845f08bc00d8234a153084412150a78ac2377a852c0f70301428e17590a181521db484fc82b0e3142760c18185030e321c628909b808a027a84cc6d9094a128484bcdbb203a371284ac6db017602f41d95093a11a34a2848c0af01620eca847c05f05c2423610a8250a113016c844508b80be0b8410a8252a1131b8c36d807502a6053c05790878162037c1ec83aea10b01841f0843ea1070074840c02d045920be41786e0a0ff1b6c83ec08303010eb6258856087570eb406083aaa0f71b6c36c82e50cae030c1d747878d3e102c27147018e021e1a381c3690f121c0c83cc775062d413682687888443087c1108698a0ef148483ac69b06ba1b2a37fc6ff104d41ce1c390718d3e1b9a837c093093541b61fa849aa0d71a8c2f986b8a0d3207c3bbc8330eed1bf641086fd0f3e0ee2833c2e7077141963549063885613ea829c69b06b61b2a2b5c6e10ad6414c41850618d621a6c1ac86caa07f1a6c81f505fa00a00ba3cdc7030f360eea82ec3bb065e1e6c3c0c83d0f01415e1c19056a0b714a481d505987061a6c82bc6db0dcd4156309865aa0a720cc3ee505183c60eea827c77907761bf43cf504d907a1dd2825c319200f1b848038778a0930c0c11f832ca08f1cec3dec8230f791f363e6883d0e6d1e3e3e987e30f1d41163dc9043907a1f32820c7cd107a207281fc6070d8d40f607082fea0771a6c30986c68f8b20f43e250398db60ddc1bc8313051140de39d903590461de2819c2fd05ea031a818c6590d8d40be346867f1fc140b616e8286a0570b6c1445029882e124a813c82110461f7a812c69d0b65408e28290218972134a80fc377202a021410b82dd0511407604384ab07d2123a80dce2b1c5e1134711501985da405e3a5882b0ed90dee36d838106f5405636d837aa0270e14373501180c210ea807c11f201b1eb42e8c8090e59172621e85c90ba21a62805c0b9017e00ba804c6e10fd6401e4118834a00b086410d8698a0070184255843aa00312b42474fff80c21b1c35784429ffb196c33182d91ff712d40634ff981ea131a7fbc1cf0ab13fd605680bb04191b3e34d86ce9fe703041064ff18db21b6c5804fef80b6037c03a4fed80b63fae23580748ab7305429a8c208aaf156c06185569fd31b841dc883110661e7237dc8350dfa1de441886fb103e3f1a7f3c68f0d023f961c486e69fc71a3c3408fe1870e1b9a7efc5370dc21f347eec83d105d3f6e16f828a9fb308741434fd78d763f562d28fd3903e1fa641987e89fa314fc29c4fcf81fa05ea7e6c5ff0a2a1afa7e5c6a70d793f2626184c5005d3f1e35e8fc58cd60c5a7e1c6d706160e3c1b34fc1843a0b6c12c4fbf8a7e1b542a684c10a6d2a4e7df8a930a2a2aba7dfc50b0a1a2a527dec23f04c5) (ReplayFast.packedGroup 6 0x1b6436d82bb05720b4c14743938db21b6c1c947798db21b6c5808305062e46b4368918b03d6334403191ab0db21b6c5808357166a0d6c5f58305214a1b8c3bf87750ef21e9441e882310521e243cf836b077e09a4173826105d21afc8c08501056e45b40ab51ad8da2462c0f58cd100c646ac36c86db16020d5c59a835b17d6456c85286910d0a46b41aa8237060a245c5e380830cfa1a341db83170efe1dec3d2880f0f861d5413185eb0bfe17d42fd8b6317ce2f8c12685b50b660fd4027841108062e3c01784bb0a8203c4269850102ad46b6368838d22b546ae85286910d0a055485b834e8f1720cc3c551a980a603440db81e7023a43cc3a247178ebe1f6438b51a5997e468e06d82ad05fd464e2bc8556a307020406d82ad2241246e8648cc48e0708242bc455190421e7a1c9c21d05b60a3a0f5c6e31236077c2a881eb03561b644dc8bc718aa19f43478105171e139428d8bd90aae0e4c2a68cd4846b158c2ab41eba3161c0c7f8855112361b6456690a50dc645ec8c1838d03be0f548d281eb046a32548ce8c90846b42940f591a301061b8c8bd9183071a077c1ea86d90db608fc5f391a902fe06c464890a50dc645ec8c1838d03be0f541e9867d0d1a1b6402382ad06ba464c11a86010b66103465b85ff16c546a605790a518a6020c36c801902e632444dc818b18560ab404f51a3a14a07ac371917b23060e340ef83d5232e32420f5c6e322f6460c1c681df07aa469419381eb20fe00a48d191a785aa09428d1c1df232e340a8c7c6bb122b1b8440f8833106107ae193808303be469437186d90db603040f581b1137205fc014825118c2062c61b41eb83aa02bc0608327214a020c371917b23060e340ef83d5234a1b6c0f5817f00520064128809f055a340a0f5c3270db2245448c86e322f6460c1c681df07a606e40c1918f18c2469c6a180e702a6300c06881e703d61d14879811ea31f0c9c18586e322f6460c1c681df07aa0b9c1e991a50cfa1a3436c919d062e1dec1ae9193101e1d5413185eb0bf616d45f151798ef6430e407875492371c0c8d2917b23060e34371917912360f5465d90a5191a0c9c66f919d19b9246e2a88703234a45ec8c186e31236315485281c920fe4364629802918520c9c6358c61079e094416d8c672346318a48dc6d90e06246c8bd91830db6463c86151a3856e0a4c8c050c38e0615448bd9183198e19f436c868f03fa26e40a884e5020a2e3a84fc0a9213e01aa6e9c019007a06c40bf45518e061b6c8d1808301e205fc83f819903aa374a1c9c6d9176507ae36c8393178e15342a890c303d5374e371917b23060e341e986d902260d740a58573178e2e3c5f58bb317b2141c2a68dd2a34f15cc36c8c9519be350c69f84ef0aca2e8a8d1c70322f6460c1c686e323460f440a183d4a3471c0c1c6917b2306467c64491a3234b1b6448b51a38db22b3438183271982467465f51a18dc605040a383d2a33f1b8c098812d07a51bfe37f87c0a33b0b548465027a04e15a2381c7031fe1465637180c1015e07248ca82fea3371b6c1e283aaa333073486490b521b200a400c90d30459465e04186db030205f43718029003203c41169195855a06c23e7c8330f9d1c0e368917906161c0a8c9c6d917d5464635386bb065a09741dc479b8f361e228c7c1c903fa05f2410c8231041463666490a5193d462e36c8a1ea313429466347bb90661eea8c3c305063146161478d4ea2f70ed48bd8ff0a3071b6436d917b15a9460636c8a6ca2ff015c36c86db2152090c8868cc2a2fb0f14663517b8db245e41c78b34a2f31b645665177860a0c5a8bacd95094636828b8c0830db21b6c8b8517383a60eca8b8c28d051600a4060907e8df71bec37050a583a242928b6c0830db645b28b7c0830db600cc01a8c4118da45b6078819d02fd068606c81a0a2d70c141b48789107a207435d5169998618946675087815e0374843516785ce197a2adc55b17ed313e6278d80a2cb173c3315163857e0b046955147894a12848a3513381ae446a85bc0f12169313e17391330cbe0b9485b86e30db2457c06181d30cae313c0d581111386051c173865f22c60b9436c915f0186195c8b28d031a8a180411a516585ca1b648af80c30cae02ec19b85cf04a20854693516384c2300c5ff82150459313e4a280c3015e02d48b181472136313c8b2818719be2fec2e789c304c233fa8b2ccc117ee173c4e1826119ad313e61b8bed0b9e270c1308c4ea13702bc05a909aa2c71b646169161813e0074024848f092530b68b091631852061461651638316061c62a516198b232ec0c48c2ea2671b8c89982e5216e45840a3915f03a606ac8b18944a2bf1b6c8af5163871a1b4436d8a3d14b6059c8ad51619386096c60c515f87660d5c1d7515d99e206dc654515b860a1c0a897d12f191206d46465159836633840da81b71986429464b5157823a03ac0738c54a29f09c405490cb0eb544ce6e8838d0db6270c51e825d229e28cc1d5830b06ba29bc3539132a29f1b6453686db147a0b9c368835b14de0c1418b877f0eea19743d2883d0fe220a43c486bb06ce199c351861b14d216943008a66a293453c61946f38db2355480e8d528dd7015c16280a90e3a1bcc3a687190dd61db48a450dd810a0b7436d86d905160a3c148820f21b9452636d91492151)) (q (ReplayFast.packedGroup 6 0x3b48fa921303d22aec1a7835b17920c648348fcca3eb30bc8b68c58a3d30724905426b8306472c0b08755039206cc0298089019646f4148826b01521c64415874123d208543bc822ca37b032c846888b23de074c0d980c30176014c04591bd0e261c44222881b105a1cac38d8123015213dc16482cb1b2636842ee8440a11b07546e6488b9116075418f908d1a8647d4691521f8186030436c849f094636dc6ef921d8bba195a846d08d2437222c69d51f9806600d461b916d18c1451e36c9146a11b030c06086d9211a426625484a52132195c2ee8db0a1270b446ae508da11a1eac40d871d063e07240e981b300a647d48fc8d1119ba01f416480d10151423618f91ef018202ec849908d240f030c05a805300c61b6468c901d091e345c1ed83e309ee344c21651f9a39647e2872c0c3018202ec05a86d91b2a40742478d93005a0f6c27b90e504b147fe27b8aeca127472c18f81610eaa424c31291f99a0e47d606080bb2119424e18f91ef018202ec02991f50b76442484985dd211a345a849c31f018202ec84951f58186030405d86d904b2195c10a8d28a3e7112c21751f18b76094a8f7d0a51959438e06180c10db2173c32b488b82c21d540e481d503a642940d980c1016a014c34886850db608dc1aa91f923de323464f8cb301a20b348f8888b23e6438c0548c2b0e3200cc415870f1922471464b91f502fe060c045826d1509222e85281d323de327c16681c9191a03448fc86910d0a08dc1aa80530dc60f5464c825b076e222c8ff51ef8392018c8f79207242f034489a8ce2a40f47bc8fc90a503a61a44342823706aa05843aa81c903aa06cc06180c100a6485c12d8d6d19c6342490391e6a42f47e40d99217059a42ba886c0c1016a1b6436d90a9048643de8868ce0a15f014c38687d90ea2090c0068005215d1c36029870d0e5e43da90cc4a9213147be8f791f9214a074c3488685046e0d544ea5217a3f242940e986910d0a08dc1aa81c903aa014c8b78ce91b360344034870b240f20249098abaa3df05843aa81d304be47bc9038d112406367a903c0c123de072412f920b23f242940e986910d0a08dc1aa81610eaa07540d980c300a6482403e821123ce202455d92070c4a486490b91a31a45481e0e481d519fe484c6ef86591bb933fe9038cfea433014c0e4920b02c21d5406080c3036607548fc920923ce2024108807d016a1b6431292172402370290bc2cd23f242940e986910d0a08dc1aa81c90366014c36c84a901522aec38e881b0e9a092c2e09213242b33c480e8ceea4271d1c39681b3016a014c36d811d024603942a6817f030607a2904d2131a3947be0e4920b076a47bc90492131a0e0be48b85213a38a355a908c0a907321c7c907c8090f29483667091c519b9482e0688cf4a4130b348fc81610eaa07540d980c30182014c8f388090f2a0e62903c6591a0147be8fc81610eaa07240ea81d30366030c06080b500a61b6c6748d1101a247146a791e710121cb43a3811d03ce03948f751f983a647e4902c3271b2d480e8e28d4f0186030405a86d9234619646d086251b2a480689e848ea3f307240e990a500a61b8c6468c9f01a20b348fc83d5232a096c1db88b323ff42940e48c8d03a6327c1db81d5196647c40d991fd815247ee38c882b0eda0bc28fcd0a521c630ac01981d5196647c40e98c9f059a072464680d10366014c06091f301521c6441587410e1e02bc05a86db23ea05fc0c181e7011647de1da829105fd47d685281c9191a03c4629818b0119438e85281d5196647c40e98c9f059a072464680d10366014c06091f301521c64415874122da32448719182a3e701f403c8c9723ae30aa8f8c6d909421294654901d194d47be0c1817ea3db128405451eb8942129489c8d94a32b357c1938c98a1c7060c0e490a50366324464690e3232947a60d980af01821b8c15c8cdd21c60bfa8f3c2c7042201f436c871f0e9e02a412585bb0c86195c84c8ddea3cb1b6c16b9172a3c703ac0de807d06ca0c9c0b591b921e61cca867d17b15a9432e00980a921961bb2684c6d90db634246a48085219d478619c919aa3bf0b6432b51c5842e47128eec48f1ac5476e117823323b3085c15b51d781021b6436d82a30515447688e80a8a3ab011c15391d3842e08b28e8c71b0151473e16c865aa2af1b6c8ab811d010603940bf51cd9a920d946af51cb810a0e4a8e4c551077d471e06d82fea38b1b6436d8085053e0a328e1c18303cd45368a681e6a3830be415b50e7842a439a8dfc36502d546f602980cb237930a6019803518ba30a48c18c66a37b022c03591bba2961c4a8dcc0eb023946de1b2826ea36b14fc260854d0a7146ce2a68bd0a31703848c551af8db646ba8d8c05f233946be0e982d7075d462e0e4907f003e00a485280830d221a14864835505aa094c8c080c682fb020c37186db05aa0bfc05780db02fa456e83f80f103612cd617483be8ef3020c37186db0032012c023817f030207240d8475599a21de40e4907f0052436436c89170db62c048528083231607ac59a8a6d060a1b8c34886850da2456c18b838d0ef60d54407823707261d5415b82e701c20b5413180c704a646b62f591818ca2196a59ac1c920fe006401490d9214a1a44342829122e208b48a48d09219203841a7835506ae0b5417f47898dc6) (q (ReplayFast.packedGroup 6 0x337c0e78d43228e030408d912b1a6603b4660807b0366030c05a80530db21b6c0378d2b051e0a2c0168291091e34e429a8b2905f234b406982c305dd01be0008cdf0182046c8958d3301da330436d836515ae030408d800119be44ac69982c9039e350c8a381f100de34b41e78d3080df03b4660807b036602bc05a805301a60bbc1488293186e448468140018e2a1ccc69d81db01a203b40d980c3016a014c36c8247187e1c9c3a287471036202437887090e561d3438f8771000201a412d823b047233146b6807b01d602a400984a107b64772000c0d10366014c0008003023e01bc12d823b1ada02a427b84a118ab44e46b1406f81a2030c06080bb00a601bc2228c551a1235b4163910b09ee16ec2208d6098ab03448464727987e034462a872710561db46698d67211b0b041784cd384b6359a62ac1b301a2079c0f686db048e0c7c1d586e303be30fc1ec81db01da315412d8cc51ada06142b28c67029635aa62ac1b301a207b436d8247063e0eac37181df187e0f640ed80ed00a63154075811f211a373262accd50aca4234669811f01ce052c62a51018522426a846c54d141930fe123831f23363602123c1db01a203b40d980c30182014c6938c3f0eaa331465f91c51986479c4048747198e079c1e28183048d30fe0d98d2701a2014c03d80eb237246a43968183030e2024123871f0e9e42341e28c3f2306343a38acd970366440438a873303be030405a80530dc61b6436d82cd23c60a2c8f480eb237246a43958183030e206c123879307aa0e541b28c3923df460c68351e981da33428f1c71503664404693873303be03b437191e3198a32fc15681ad05f2091a8f1c1df0dc603ac8d48183048e318617c83d48e2b44040ef811b01da077439981b300a6330469980eb23721c548d4872b186e060c0c2881b18c21e4c84d91a51a560b248e6c365072944060ef811b01da07743999205198234cc38a8c372202060c0c28c61213646948e691831a0547360768cc11a6634ac1b286e307aa46f636d8ad6a34b0a9c6815185a2961dba880c0ed198203440d980c1016a1b6436d888b06ca34ac84cc28f042e340a38ac0ed198201ec39980d10366030405a86d90db6061c0f3888b0e8e0d944048d2b0e2a0a2c14880330115222e075807b1a2605aa399c6db076a222c18f83ab240a1cca840c0c1016a1b6436d820f04224612689c731105a1d0c11ac23503d11cce1da86db11160c7c1d580d103be03b40d980530dc63304699807b01d60e3c6988d13030606ac0b5811302961ccc3988ae51a7e206c416872b0e86047c28181e89a2703b466081df0db6258c0c281e318c22bd40a5857891170ed444582471a75335e01991a4848f034407681b3018602d436c8d131a4e091c6628755197e471466182c7215e097c66b865919b248048b442478366349c068805300f646e439688090e3e1d3c123908c9a4f034412d82c1215d091e02981b323721cb4404874f0e4e20ac382870f1a26034406180c10db2420469390af00d20b3c0029099048e16ec32b4d2781a202bc060805304be0bfc14891bd22020b3c84c86591ab6471469351bd80f6030405a86d90db6083c002828f187246960c3808aa2031c7c03d81b301521d3c06180c10db21b6c12585bb0cae42643218bc71602059c4dc50999aba4714694508180a606cc8dc872d10121d743a7871f00f6034406180af01821b6410882c70152092c2dd82ff0cae0a44138826f23ce190c1b281db1b41344e06881b3015e03040298d1300f646e4393872d10562024382871f0e9e1d74840825b04be42348eb82ff23460a446838d2704220b1c32c82710152092c3218d28a11b06cc06180c10db2342410882c70152092c88085bb0cae35ca445c3b503be03b437181ad1a76344c03d86e303be03b40d680530366344c8dc872710561c1439688090e9e420412d872b10361ccc07581830182222c0b6816b0a6a42346848d6d04d2076c8e6508d8182475c8d18d231a0e076c8f18d10a10303440d980c30182014c36c90af00d20b0416382cf000a342412391d70b76195c6ae4d1381a203b40d980c11a2642bc16082c7198a475c6614d1381da030412d90809117060c06880ed0366014c36c888b10121cb43a391b9024607a46678563203a155c66684f719a9222e0ef80d10e16344c4455081a34a3312689c74f0dc6077c07681ad006e344c2488da49a2700140608d192102096c689508181a206cc06180c100a61b648578247059e16ec32b8dd091171b8c07681ad03560304029806300d201ac12d888b1a32344e8d18d629117011406180b50db2407424784911a26027484040eda436030c06086d923964234445909901d9222e03e8d5681db03b4135d1cb1aad03b68f4888b23de074c0d9805301da000c8b7811d059243d2076d1e9211a222c8f781d30366030c06080bb016a014c36c86db01da05fc014802b01ca123c08e872d10121c7c3d680a905920b2c1298d951b4216ec2ee91091b2503b60e4806304d6485c0e9826b23ea060c846888b02c21d540d9805301521c7c0768809237a1e54149826d0736357a8fac2c9057e357a135c183211a074c0d9805304d647a407680a90592365a076c88b23de07240e990a50366014c34886850e321c7438f882b1036202438287410e5601a4035811d01ce) (ReplayFast.packedGroup 6 0x1bc0eb800901da1b641218d431b3633541948d5906ca1c9c25184a70f5f43f46e047278652356410880ed19aa01ec0d980c3016a014c36c80a90e361c74416881b0eb61eac13a86251b8240742478db707b60f8c2e091f31b550ca606080b50db21b6c14782171a45090e38a806f0396075c0d980530dc612a43d783d50652279403d80a90e3a206c3d587270486337c6998d39164a34b2121c0c119ae090c12d8d0899af1b8c0eb81cb07aa030405a86d90db6083c840828f1a1233846aa8b25876e14d45944243895206cc029807b01521c7440d874d0dc6075c0e583d5024a090c2e0831f19fe2c9466b8cf10a6a091a67fc5bb0186030405d80b50db21b6c6c98d4f051e00b42214b2599ae0edc592824699af01ec2548b2919fe2c9629a8d6293cb1b8c03781d703960f5425480ed036633046648cbb198a096c1db88b319fd0ca603781d703961ebc25480ed036601f41948cc1199232ec662825b076e33fa3d7c4a90e2a03b40d980c3016a014c36c87af0eaa27948778cc322d202a4312901d091e1c748928ccd07b60f8c40d8ccb0f5647ca4f2c0ed238a32fa3d7c06f03960ca490684a90e2a06cc029807b01521c7440d87ab06521c9c38c882b0e1e030405a86d90db61ebc29a8d550516475c1488cd7188d1ebe03781cb1aae03b406086e323ae47140d689a1030e30ca393c0c3018202d402986d90db611ec247802d07b60f8c1478d511a561ccc379432989521c540d9805300f602a438f88090f2a1c6c41687b500de075c34686850db20ca480e85e90e4d1cce2e091f28e4f01bc0eb84a90366014c03d80a90e3620b43da871f10121e5419486db1b2e0d9457e91390a5f170469d432980f612a40d983291b2a14d4242c62509090ca636886d90db60d94578839b160214d4299852f0c46186c69c832906423f72384c6d90db61c24674471580de072c905470999e20d94312853515dd0496856824480df000465640098002076465640018366030402986910d0a046c000806f0e2a00241c682cd064e0d5409287270f5e27940658709039e1ccc8868c2f0e9a475c40d8ce10f264732384c38d023603b40ee8327059a030405a80530db21b6c38483650732090c107828f1a12341c61c918303e22a3a1ccc1b3073127960d98327059a049485748138db2128c25392148f5f0004037871500120c9c08d86910d0a0e341aa81250e4e0b3402982e701a61ebc409873313ca377a399c327024a1c9c1c686e3039e0f5439949e580f60b3436d89e51ab20d944e249e58366030c06080b50db21b6c147828b005a0a4424790a309463702409c053059a0c9c09280d30f5e1c9c03d81b31ba212a490847af8186030436c86570b761d3e3b782488e4f0b3407681b3018202d48bf83998e9a206c3c98398824b03b4668825b064e1b6c0928ce3241a10ce1b28a84824b096c19380c10e120d946848125079e2a3a092cd4d238a343a004c06f0002046c07680c119a61c9c0928ce9199201ec004825b04be35dc6af83cf10250026076812519920004674806f2102046c0608cd30e4e1c54029874f1aee00242198da10f5e465406987708f5f030c36c80c10cae1a34342865913ca1792219c0ed199201ec840811b0366030402986d9059e12a467f91951a0609143a887d90e421ebc054843301963654620853523ae2c943128d4e9a071b642e08d9313cb40746ca853513c933fe167805301a647f2004c0ed199201ec84081b3015e030405a80530db21b6c0f883cf232a034c16087711b4212a485182910516353c0048c41224234423b8c2c10186030436c86570b7609143b7d01705e10496060811b0002334c393871500de03b48958cbb0ee204943b782c1058e338c6708c3f85f242aa3b7c0ed197601ec0d980c3018202d402986d90db6339c1e28ce301a630fc68086570b760bc43b7881b0e9a091488590f6987f338c25490dd0dd633823b8c0ed197601ec0d9805304b6097c6738ce3241a30fc8cd47158002046c07680c10e2a334c3b88cc9225632ea669c1cf03b633a23b8c07b0e2a0ed40378001023606cc06080530db61c9c3b8825b04be204c89583ab19c6483461fc31f24160b1c67f84a921f1204e0d980af0182014c8408d5f1a22367c17f91c52346196490182911a9e31046d082c7019612a48a747718182046c00087150e4e0ed40928d968867030c05a86d9203a123c6c983db09ee1294219475d9066204c33c474fa10206cc029875d0e9e090a3aec0c3018202d436c86db05820b1c6af8d4f051e475c016848f092d0496075806f0002046c06080530db644ac1d5831f024a1d7416082c719c633848eb84968ebb014c0d9910d0e9f1d443ec872f237104960d980c3018202d436c86db203a123c677802d09ee0a3c0928ce10e5a0b1c85890a88e4f366c8958cfc8e2b0ed40378001023603b43488685071a0d5438a87271b9a1cce03d8327059a06cc05780c100a6073c8dc872d10121d3c3ae910d04b6338c90682ff04220d94148826e8e4f33540e78cba8e2b0c9c8f4838d023603b42a581dd15761c240b3895b03e62b0c2a68ab48e131b6c542406f8002046c07680c3018202d434886850db21b6c6608cdf2256073c1aa8d331a8601bc12385351a7240742478d37005a13dc1478d2b06ca2bb2123c6db15760e3c578406f8002)))) (q (q (ReplayFast.packedGroup 6 0x206c3d5871b105a1d6c398806f0176059c66e8c431a0e43e487290fd0522427c64850fd818602bc05a86d922c1439636d90e523fe30aa87cd1cb211a467418f839a9a0f1b6c044818921ca47fc6294c438176030405781b3000203b48e590ef00de204c218908d00a602a461684f50396073c66e90f90e3a206c3d5871b105a1d6c1c680c3016a1b646388d071922427c148909b1886448424b509f81da00048e590ef04e634a46918625240d341e000843101da472c87788130366014c84680a9185a13d40198d07089e05146e44d0781da00048e590ef102606cc0298431211a427a66ec6db192e47fc6ac4c718d221a148ce8143069d30b64098431000203b406180c1017602d436c90e3091e405c1f18cca89eb30a427a80ed0002472c87788130366014c218908d01521c6c416875b0e620d940b5800f001a03ac137829121fa113c6e48cad026603a463e44f581da00048e590ef102606cc0298431211a02a438d882d0eb61cc403780af018202ec05a818309ea33746168ceb06ca43e40b8800d01d209bc63882910092027a675cce1030a318a66ec4f5030603b400091cb21de204c0d9805308624234054871b105a1d6c398806f015e02d46148365222605c466e800d229e09bc148809f189530a6135800089eb060c0768001239643bc40981b300a610c484680a90e3620b43ad806f05ce059c8898cdd09ea00146148d071866440413744f599d615d40ec85630002472c07690ef0862423440981b300a602a4037871d1036444c2a181650e5632448bf84f519ea03b400091cb21de204c0d9805308624234054871d10361cac38c882b0e821b448dc81ed063e45ec6e88d5723bb186c311832299d7155c675517f836632448b4c053023d33760c38cdc99d710c440980ed0002472c87781b300a64234054816702ca060c38d882d0eb61bb41c680c3017602d433e86d90d1e07746758185030e31f4077914f026645a42718405091e00bc24b820f2136004c14883df04de35528b4c0ef0231453e00091cb08624234409806f01da43bc0d980af018202ec0268045187243e46214ceb8002472c218908d071a204c03780ed21de06cc06180af018202ec05a86d91a02338467e90f90e1233ac890c3e3091d444e0c18001084203b406080bb0d1a1a1410a918304a630b42ef804b221b180411950fd81da00048e590ef102606cc0298431211a02a438f88090f2a1c7440d87ab00de02bc06080bb085e16ec87dc25705fe0c7c1da8394a1f3014c054871f10121e5438e881b0f561c6c416875b08960f7421785bb04a6095c107831f04de47dc1ca50f7876a0bfa872ccb319023134075818902d5438e00091cb01da42c63aa916919b1121e3128486a15b03b400091cb198606cc02990aca12700048e58ce101da330c0d980530dc630e40d6818721263564856c1d9192e46e4445838f03cd424e29a89a0a11b0b2484950178e3a206c3d583db005a014c22591f1085d403618f8250902710c42538dd0886301bc00091cb01da06cc06180b50db210c4252849f1b9a355c6688dbd039e076c0ec848f19ea365c65683e306ca126c445818323063472218c00121c6373c40980c30db2030432b85bb01da00048e580b500a611448069017211a10c421784f707b60f7c2478ca9039633c2846d0ef03661eac40d871d01520b246ab5017a02e42060e78dcca02f33d4806d00d102601bc0768001239606cc6e68d5719a207641b28cad111634740c181872306312a806c1df000203b4409838d00de02ec2a581dd1a3a360419e919c902701bc00080ed102633248708cc6902700048718dcf1026365c037800121c207346734dab99a6366c0e68cfc9027204c0ed8d96902701bc00088131b3643846c4481388a2030c36c80c10cae16ec0d98d9703ae36ac07588129b57077c037800101da07746cfd0e11939204e02984f7023e403421847af8c4a120a310c6d9243900461648365001e00440b8847f04e91866016825089f3098422882eb80a60baa279c36515ad0cae25186d9102612a43d7432386560c8c7ee436381d614d4310861902e205b42a9855506c6151c27c84f31fb91ebe25381cf0f5d35c680e8dc09a1306cc8f580a90e3a206c3d586d91b2a439480e831f1b26340e27b914480df01bc32f4b25a22636ec24f8dc4946b366c0ec8c9e80df01bc00047158e3202a2121c3b706ca28d2037d0e30cc500268fa82c31a9d000669d80091b9a1c5406180c10db2090c32b85bb00de072c07681b3016a014c36d8b25000232ec06889e519fe0a3c016820f091e049403f8cce99ff43bc66182110249279636c84a1094a43ea000c06f039633d403d8b250e2a030c06086d90486195c2dd81b3016a014c34686850db6034400085eb0bca108480e89e5041e0014108828f0de6128487449e5824a12846de400181a201ec59280010e2a090c0d980530e4e33fc4f280a9076e47ea67fc0c301821b6432b80b50db612842528cd7076e1dc41078211051e1bca66bcd710b9a3582592c25b04be27961218d670e4f19646e740018e2a030c06086d90486195c2dd806f0396075c00480010366014c8c68ce92102366c03d80d123d6049412d825f1abe19646cf471580de075c69d82cd1b2d090e03781d704860ca619482cf05a234ca194cd47059a3682121cdd10e2a) (ReplayFast.packedGroup 6 0x364c80e84851b29154e36d832386ca2bc2006cd011b4242741b2829102e20034137423599c233ac6ac855303c6467c594413382c603b400091cb21de06cc06180c1017602d402986d90266072c0e681cf086209d40b48a3506ca02a438d871f105a2024398875b0f6a1e542aa8235203a0c8c195861901d605aa30cc3650da2150c30d8dc10a663fc48ee839a865732cc29a8ca88647377c29a8812846b472c0b483650db236dc29a8dad0736123c18f86188267058c00081b30186030436c813303b607641918275046a30b43d7901d0c4245d41b28c4311160caa621ccb9094632a23d7c1d903b6058c0768001239643bc0d98cef1a261eba616d1cb1aa61884377427584ea0b241658d930c42368213ad1cb1a9e354c310908c846b0c8c09981d903b6058c0768001239643bc0d980c30182014c36c80a90e3620b4398875b0f5e40743108c2b046a05ac00680eb04ea43c465c423582660c8c615871910561d040ed81b306ca08d46744c2b8e3a206c395871910561d040ed80012396353c8568ce08f5f329c6a98d9301d646fa191c3230aaa1ebc195c32b1a011ebe0b1818300de061c6e884a32272311c8c18d188ddf1bcc2518d5c864704cc0ed800123961bbc1918623a11a405a191c13303b61bbc0c1816300de03b400091cb21de06cc02986d901521c6438d871d105620b440d87410e621d6c3da872b0e120e5c80e83231a02334c678861b80221eba191c1650a86060c0ec81db02c601bc0d980530da2061c61591692372130418f85570ac607b46168c430c36188c31283231b29310e8bd8d96985b0c7c3688da1102645ec313861f064530ae615918319210e5e0c183968e1303b400091cb21de06cc02980a90e3a206c395871910561d040b1806f1a9e1bcc8f790928ddf060c0b1806f0002030c0608621072f33bc0c38c452306345a099c16301da00048e590ef0366014c36d8169146a04cc0ee83971ba20b2c05487190e3a20ac40d87410e561c243778cb31a1233f2377c7090002472c0b1816901da04cc1cb8dd1059628d487781b30db214d4616901d19e21bbc6544c2d82c603b400091cb21de06cc67786ef194d1c260768001239643bc0b18a350366014c0b48133072e374416580a90e3620b43ad86d90306059c61687091b6d30b60b3818301da00048e590ef00de058c51a81b300a605a409983971ba20b2c054871d10361cac3d5871b105a1d6c36c8535185a40746788ca9030a061c63b8c472306426c148909e985b05940b381b30db6329c8b4854d0aea2bd21cbc06f000203b40ee90e102c6030c06086211af504ce0008163146a472c0b480ed21de06cc02981d708620d9416480a902661c6c41687310eb605ac006826f052203b400091cb21de06cc02980a90e3e20243ca806f015e030487b8396946b030c06086d909ea48646db921f1ae104ce0c180012396058c0b481d708620b241b280ed21de06cc02986d901521c6c38f882d10121d6c3ca8555026636dc6ef870999fa40740c281871b823204626862521360a44139413388620b241b286d90a6a204c1cb813319de407438441338db606140f18af50ae604fc0998c6a90271b6484b455582c6000406180c109eb18846d844318db2364c6cd901d0a6a36520b4c6f30a6a35620b1c0ed0002472c87781b300a610c4409816319b2330c61682cb0151058e0b481630db62bc40b48163146a13d40d985551886076c669888b193d310e51a8813086203b400091cb21de06cc0298dd1188602a41658d5101d6325a621c55502d2328a2aac169146a204c21881650aaa076c6a88c4282d328d427a84310002472c36c81df039a36ac6a78da11a0e327c27b8d950c4a14d45cc416382c628d427a8813086203b400091cb21de06cc029816919ce02a486d8cdd1ba1339e51a84f500de03b400091cb21de06cc38d882d0e6205b40758d9f193d05a60b18a3509ea204c21880ed0002472c87781b300a605a467380a91aa2436e0ed90179a9e0b2c6d04d518002472c0d980c3016a014c36c8dd10596325c6ac84f70a6a45a46aa872d091e20241ed83e30f5a10b42258d5099cf13d40d9871910561d04651823519a5328e38e881b0e561c644158741146a01bc00080ed0366014c36d81dd21c2339c6518d0983ce436c8dc4ca3946a204c00080c3018202ec05a86d9196614d4654848f202e0f8c6514a3589ea204c21880ed0002472c87781b300a6046c0eb8a351a9e368416580a90e3620b43da8d0721fe3652683c0ed0002472c87788130366014c27a84311b42353c16580a90186030405d80b50db2123c80b83e31b21058e27a843101da00048e590ef00a61b640b381631a0e077c0e581cd1b56327c6a78da109ee0b2c5cc86251a11341e2aa81db086215546e881d70002472c6218cdd8596325c6ac8c7189ee2e72621c55503ae01bc00090e1102603b48e590ef0366014c054871d10361cac64e916909ee36222aac18309ea01bc67481871882460c68844f5902610c403780ed0002472c87781b30176014c1c6908d01521c6c38f882d10121cc43eb8c2d09ea072c0e78555188633740b580e901d6314c6388c9099bb00048e583651aad155636d8af106ca325c6ac84f70aa9310e0c180ed0002472c87788130366014c218908d015230b427a81cf03961c7c40487950e3a)) (q (ReplayFast.packedGroup 6 0x222e171888a8edf021c36c84ad091e0f8c1ed80010ede30a2615c44f089636a2614c07b00a634ec6b38da50422096c01b844b00da1c1441586e9002603a40758c7d195a04c46c04165800e00048668164890f123c1f1802305aa121c0634165800e00040b2849d0ac11886171862095ab0edc56a476f8d1a1a1436c82d90cae0eb43b747af8f5e158251ac0530b76049412d825f19ad1ebe25884b51b7505960b282c900f606fc02980a90e3620b4398875b0f6a1ebc6de861b837e01ec30d488ba2ca195a409c2d90cae1dbe32c85e48dd712d46e84165800e059400090cc82cb001c00086eb0ede09ac0b247d7800215820b2c7af05a206fc0038d5702ca1f5c00381bf00f6204c00083ad1a6d204e168805301520004445808500021b6436d828b05220eb438c882b0eda0b446b0825b05d91f5e16881bf00f600043eb8813111703142b04813810a1b6436d90988faf021402980010db21b6c2e08561018a0a3c6b3820f04690596042807b00a602a400380010db21b6c16991c504ea0a2c1478291041e05941d6871910561c3c03d84f91889059603d805301521c6c41686ed0e3220ac387807b00a6346461983df0066059404547af800e1bac6e8476f875a2c92399c327215d1c866d8849f1b791c2616182cd1a591bbe36c82df0cae173433146eb8002186625a8560800f001c6e6452f8bd210c62e08afa84eb0b4c8eb416582ca004a003c0070cbe001c13a8133086214bc6cb90e11b0114be0e0807b06ca0d8c29780cb1896034467a86d9203a018c36d89e100ce2b74248847102a23602297c2c92432014c05487210fb2202c38f88090f2a017c6e8839b063e19242dd8256886309d409980070c3214bc21880d31b2e0b5c6b34431800e04cc13a86190a5e021c36c80c5091e0f8c1ed82bd2432070403d805301521c7440d87ab08620b5c32f4431800e374402984311a661ccc6c8452f8db21a1480e868d0bd21b6c1b291391ba214bc57e46198c321bac06880d31b2e359c8648cf48dd7001c90c807b038209d430c8dd10596014c054871d10361d3436c8133203a36c4165800100a61b6c69d8d97042217041d9831f0495186600386850db204cc80e868d0bd209d436d83651ba21bac57e448781b6126a13ac00700021b6c2438275239605a46a782e107660ebc32f831f068e0ed48648c9719c203ac27b91a90aab059c5764275800e121c6e88133010e48640e0807b0db2355c2aa80c5057a0b74169848f086234cc6af83e30b82034c12d82751b2115566ab80071ba204cc00086db0c32155419482c5059e0ebc69683c51a61155636c80870db60a2c1489219038201ec02980a90e3220ac38785548dd734ec2e08db0890f121c6ab82d3000e197a243c61904d6121a30cc0d30196355c6b391d71895121e003838d06521b6409980872432070403d80530db602a438c882b0e1e3744243828b0522155632f91d7189613e6019808e890f001c90c807b03820e34194805301521c843ec880b02d234ac2e08648890b096c375436385aa197a191c0d3093e13e2003c0071b990bae12d876f215103b606980cb1875001e07682e305b20af406280b70a6a070403d80530db236f480e848f07c634ec6b38db11b4a096c06984a5006e112c00380a884eb112c1754243842208d612d812482e3000436d83b3063e198c6b185cf057e42cc69c40ed80021b640998087095e123c32b802d004600741f180ed018d05b662382b702c70a4c12140ed81da126a099c5351b7903b604a80db0cc618041188d1c80df1b6c04286d905be0a3c01684af091d001e38e914b00d900060768cd100021b6c5788007039a12146144001800244e46de80070a6a4202006cddf09ee32e2000c007039e072c0e680012396355c6568d9706ca373436d91fe800f482c00080ed0186030436c8163000e333480e862121c5001e0b180ed0002472c87781b3018603040298133000e072c0e681cf04ea28d4054871b0e3e20b440487310eb61ed43eb800f0c421b64007901d00de08d465c800d1b4101be36886d91a9e1bcc64b8d591aba0d8c5e3400f994e354c6c9800d81d60d940b840078266058c0768001239643bc0d980c30182014c36c86db000e076c0ec82750aaa00343d7901d001e01bc398882d0e360c8c054406f82da05bc0758365193d003e06080c30002058c0ed827501da472c87781b300a61bbc61580a8801b155400381db0266058c36c86db0306003c006806f203a0c8e191917480df44e4592400d8306003c2aa80c1018600040b1800703b609d40ec813300de03b48e590ef036602bc02986d901521c6c41687310eb61ed40068397203a08d611a80eb02e212161b28d96846b327c6548011090d003e2aa80c1018600040b1800703b609d48e586ef0e11001e00091cb000e155406080c302c609d46e882cb00de43846a640078aaa00040378163146a04cc07691cb21de06cc02980a9001e43846e88485046a1b6480e80ed0002472c87781b300a602a438d882d0f6a1c6441587050266001c2438d7c800f030c05d805307b6001c21d844500d512160b18d7a846b00048e58d4c801f1c7c40487d70e3620b43da875b0e6243bc0d986d903ba08d40b7816d001e12141b28d931b4240742438d94890b1c6c41687b509021bca11ac1b3015e1b6411a800d0aa6) (q (ReplayFast.packedGroup 6 0x1c00086d90db60f6c6228087203a123c666802b030131161ed847f06521c8400086910d0a31148528d9106aa158416986db214a001c3aa8d0318a235743798d3919520c9c542826d05e628ca6aec6db010600040c080e5214a001c3aa805300fe128c3128d2b192e0c9c08e872d10121c7c05480d10196338486c8c3898a3001c68186db010600040c080e5214a014c6ae8ddf1b3e01f490c872d10121c7c62880a8988b001c0008ccd1a0e018462243db8e4200042b083da9bbb18946ab43db8d0a11fc34684210bd20ca439080070002014c36c8d031bba11ec043848f00560f6c1f1907f19963364892844b094e10bc48887ab10361c742de80a89bbb1a1423f868d084217a41948721000e1d540008691164a42048528d9106aa0b4c638807d1fe218948948dc11bba32a27f8c6db010600040c080e5214a001c6818cb9001a351c193914518a303440658c509b231b8c36d8d909a0f001c858472188fe001c3aa86d9202e340c7f891cb211a425c6838d570c4a1c8284bc0bf2396420485286db017200040c0802901ca405c24e91a7063e16f46e68cad1aae13dc03e9144a127325c8d48ce0a103001c6684ff1800e405c68180c5017211fc00086d90db60ca47f88cd1214a060401480e5051e44dc2de8dc8a02f031405c80070eaa000436c86db0dd612b46688dbd03021894014828f1aad3fc6342847f0d1a10842f480071ba2334469d8dcd0b8242946568ddd89ee2eba638c6850d1a10842f48da118e1372624e80070eaa014c3b9807d01521c7440d872b1b3e189469c8d011951367e0298cb91a02351a3b9c49d018a02e40298d9f1a56325c03f832701521dcc8a94da9838632e46548da58c4a325a680c3270239314668090d918a136866ae85c11a5531c66958c97064e2b2a23fcd9705b2001c00086e30db636a423f80071b42334467590a518e232b26d0c007096a340c259849d017e02e42de82d90002014c36d8da5199a01f416490a5030202a465380e50e3a206c395811d1b420c9c69b4dab859a34aa23fcd970b7a0b6400380010dc61b6c23f8da999a2364604190c10302007c0788d91018d1c9e04084968b7b001c00080d1019633d462590d919a111fe00384b51a0612cc24e80bf017216f4164807d0002014c36d80a90e3a206c395847f1b42334467590a503021c9c6564da1800e000402986db199a42940c08ca70052039408e831f234d1c9e0728cb688ff16f403e82c9000e12d4681849d00a602a438d882d0dda12cc25780b908fe34ec3938dbc88ff01f400387550002014c36d8ccd1a6e36b40c0821108fe03940788013006a31d22dec26b0b79364606d80e1036130ce00380010db21b6c6648d4f010636422dec2d9000216f421680611866355a2dec5bd05b2001c05c84af096a12cc6d08da51b3e340c16687268b7b032c2de472780fe1274003805301521c7440d87ab19a233ac39390a5221232b26d2c00700021b6436d8ccd1b22354a6d0c00700021b6436d8cc11b2234aa6cfc00700021b6436d8ccf1aaa364688381809a07070c0e38cb3214a3352003c00701a636425e1cd331ba21a3434286d90bd2364c2e08bc293bb1e943d183be800f2774003865e99df358c2508d6c8edf0edc56942bf8ac2366a003c007057e000436c876f1b6240746de84a122451dbe4ee82bf093a222c24f84a51b7a1dbc6e64c81848e2ca2390cdb1203a36f2037c49d00de1bbc39042bf93ba0afc32f4393a03a17a215fcc811b22277400086db05ca0ecc1c982bf1b3e0c7c03d8d3b068e222c6568cef19d603ac0de8d029b3f36441c982bf0002320436d82eb85ca0ecc18f83af076a014c175439399020b946c880010db60ecc18f83af076a014c36c8d57010a0e4c855828f1a760a44107825b0582435a640cd971902001e1358d3b1b22001c12d8a0c9b2327746b34d7b86ca0c9c53c488b8db2222a6b8cd6d09ee32620b2c1651ba135468b182c71a59344e6ab8d098aa6365a683cdd119df12cc6d84ceb896a3732673c0c719bb0204043849699a71b6c5784cb789ee047a651c3df09013206003855293bb320436d82d700022772648c2c7215132066cb80070db62bc41b292088e4f16fc3934c6b810a0b4c0634c4585a630ce36c86db010a0a2c616c2fb018d30ae2e08bc4985309d424b4aff95fe16fc6a184f719292bfe6ee84f7196d1d3e0548773023d04b600080530db21b6c17283af0766195c1da831f0cc616ec2f585cd19ae34dc12d874e800f001c000812d0ac12b6e36c8ad9810e123a096c007096a197c00080c50db604b46cb89dd875e0f146c042c58c4a2c020b2c2c5059e34b2096c007000204b40b247a9864e15763128a8082cb152c891412d800e059406880cb189602040698d670b7a0d94064800100c61a3434286db084204b42ae8813085a1ea46e885e919ea34ec248856f0b8230ac2388ad89027017c16a80c6825b001c256812c8f531084216852f9b7a3744312852e8b7b312c13a8d56885b1a3434286d9102504b60b280cb01a60344051800700a619f436c86db0d1e1bac6de8d6719ea312c1ef82751aae0d94312861b105a1ea44ee842f085a2b6c2de8dcf0aae184c2b78aff1b9213c42838cad15c204b427249dd8db21b6c03389dc8c371cc43ad87b50c3514be210868d0d0a1b6436d852f1a75) (ReplayFast.packedGroup 6 0x8d46ca901d091e364c062849d095e12b4619828f0c46366c03e81c5087602a211ac007001a463466486db010600040c080e5003e00a41ed80ed0eaa01fc11a8d332396353c00486251ba20b8c2438531038a366c313c4b5111514c602982bf0151121e24e849f0c42364a15fc0530e3a206c395900d023908d603f8007001a463466486db010600040c080f118da43040c183db01da45bc6af912d0e0e20b43888235036e33a486c808d188108d61ed800d1abe001c66486db010600040c080f118da03b4896870510561c64160807f00a602a424e84a1057d00361ed800d046a0c86190865e8877014c38e881b0e5632b465b8dcc864312bc4454235801a001c0008235219a340a11ac3db0e121b64006901d08f6001c11a8c55199a34dc06990a50a6108d600686d9010e000434886850db64204852818106aa00ac24784ad195a34ec6e68327024b13dc55a4031800e00042578adb005641fc668400d800e1d5409280312396341c8528da9024a00c48e58d070db6020c000818101e20394015802907b603b4852908d001a014c11a8dad195231dc6aa803500fa0c84054849d243215846e0432180be014c38c871d1056206c382872b00d60474222831f064108d609280312396341c36d80830002060407880e5005600a41ed80ed214a001c3aa8243211a0034029807f046a02a424e84a10946429a11ac0070eaa472c02f80530e321c74415881b0e0a1cac11a86251aa6318c8a98035063e01ac222832184a2031421d42358e3220ac382805f00a6321c6dd803500d201ac13084451bc2174c21f4031801a04941ed800700020ca401890a5046a070c68183ad194d08d61ed8125001a0ca401880ed214a08d46298c54846b049419483db001a00c404190a501da1b6c0008181005203941908235090e187e2518dd0890f45c4148807f0db6020c000818101ca43040c180ed214a014c05487190e3a20ac40d870f0e56187c24391f90116469461b448780fe121a30fc0531932340469642359aba1f5c6284031800e000466c8d07198a333c6668cc100fe128c01883ad1a0500c6069805301521c6441587050eda096c06980850db21b6c0188029051a0a44176403180c20214003805300d232fc0188037042e00bc1f08cca801b04941ed80070eaa08d48e58d07214a03b46d4908d001a000480b856086470edc0f3400d9a0e1b6c0418001030203948528421164a001c3aa8053064601fc054871d10361cac296861f0c4a003408f461f80a632dc6ac452d9b4a32e2191c0531aaa32a46e0807d09ee1d3a121cd631a9218946b94235800e08d468190170ee508d61ed81250652090c36d8083000206040728029214a03b41908561024a0ca41ed82430106429407686db0002060401480e50642108459280530a5a02a438e881b0e561c8409283db0652090c852852d0db6020c000818101ca1a44342835501da10845928235064645c4243c291090d14b634284210d1a17a403f8dc51952370489484f711cd121e12d805321410c8e6b19195193235c403f9144846b090c04190a501da1b6c0008181005203941908421164a014c2438c7118a2358c03e8211225208d2190c6d90db603141478dc884871084342868d0bd2001c66c8cc10b82001c662825b143904961ed832311160c8c3b98323000215841ed83230486049404190a5000203b436d8181003e187c16f802b0e12014c1908d2d1a5634dc8fc8d4300fa110c8a385cd0152351438c826121710c861ed83230486049404190a5000203b436d8181003e187c16f802b0e120c8412d852d0dde110c313873319511bbe3998ca68c4f084403e80530b7628d488584a10ea232cc3ec83270e190c861ed8d631ac201fc19084428c3f1c2436c86570cc617ac2e68cd71a6e1dcc298cc45194d14b63998c968643352467782111469049638480070002333c6608561000e33343778cc304221d5430f862700fe331412d80d300a61b4436d8d0319aa279409280a90e3a206c3a690a1215209b4355832115e214c42968fdc84870c8c1ed888b06464204852877307b603b434886850e120d5412182df090e358c629cd391952311612d87328ee7001c00085611a0503b600080d101a6440c076448787be127c03f87090db6020c000818101ca429402980a90e321c6c38e882b105a206c38286ed0e561d3423f84870e4332548a0811e890f1b6c0418001030203c407290a500a60844009803518ce314c12d8327215111fe36d8083000206040788d4918c644b469542438db6020c0008181003e00a485286d90cae031c14785bb0192158438480071a06090c6b18d391952370412d84f7064e2722121c05300fe127c6ab8d3b0486359a191c3db000e000402986d90db602e405f80c5093a12d425985bd1a064204852818100520394078828f00120c8c6b08dad194e31d403f80a90e321c74415881b0e0a1cac896811d201a34da191c3db0db6031436c80b9000242040c08029051e002400384b51a0602fc23f82530b76173c1914009a3ea00246a443239b9e355c6de8d6700fa0c8a23fc6db018a1b6405c800107b642040c08029051e03c407290a5000e12d468185bd093a014c384877300fa02a438c882b0e0a16f469d8c7d225a359a1edcd9708fe000436c872107b6472c16a8d911a0e021c24343db8e42))))) (q (q (q (ReplayFast.packedGroup 6 0x34420b4c6851a66030c2168dd11b2617040008c0d0d1a17a437186d90db62f0c57d853502ce366c4d98d77039e04b60a381aa824b36f405280c3085a1a1434685e90d2204b41aa849704ea37440928d3b064e05a41b28c96824b1b6436d812506ca15720b2c46b092504b605280c3085a1b8c348868503960764096813b069a0f4c64085351b9904ce2328074825b1a1434685e90002300c6138c130ab630aa052cc29014903b688e808e814b03b40528cd1026604b46cb86910d0a0d5436d836502ca34e46548327150905961b284210d221a141aa86d90db60594121823515de14b431283271a8d08d621081650ac208d2121c4b10aa608d629a832b064e350a0b2c3650db21b6c53c8a810a6a18943d78dde825b04cc0528cd1000204b46068d951ba218945e185351b3635dc0a9814d232504b634280a50d1a17a40998cd10d2203b41aa86db06ca04b469c8ca91b8a44a41938a7e825b04cc0528cd10d221a140768355025a05942b041698db21b6c1938ca7197214b4218416586ca05940b48d3b064e32b20b4c0b3017e1a1434685e90db21b6c5408a7f0c4a351c6dd85bf092e124c6f0803d1fd5059600086d90db6300c5fa87a9184d04ce0528cd10d221a1407683551a9e34ac64b8327024a10841d681691575049634686851aa617a46d08aca814b1a4434280ed06aa000416c80a519922fdc02d80df024a12cc6734125998232241938063199a049466a40a581da04cc052806109660eb416c817101be0592052c6910d0a0d542168063014a36546998d931b36327c27b8535155a280c11f8651172d0296052842c82e31a44342835500021b6c6018bf5181a156c6bd413385b21a443428355000230146a78d551a56325c02d80df064e04cc25981658e4e031a099cc9700c6354c6ac84f70a6a2ab2076c0ed19a104b61b286d90db60b140508dde81db355c076812d026604ec6be41338d0a03b43468d57025a04cc1d685e90a961b6436d81651a66364c6e885c10c4a2f0c57d8167223226ca0b2c3650a5e448a099cdbd1b9a14d4689412d80021a3434286d90db6300c6068c15184e0d943128aef0ab60eb42f48431182503b66688d5701da10b41d6812d0002308409d8d88825b04cc68440ed9aae365c052cdbd19d602861b2853519a500c60008c18801b003416482c71a6500366d58d4e800f14d46c440018db600040068031000e0b841d783b3076a0c7c1a380a101da432489780a5095a3642076c0a10642001a050c00d000e000436d82e107660cdc1d791cb0dc6028407683d921b2434c0968c4f23324522096c007001a03b432f80010142020c170805f21821b6c1d786e307660cdc1ec8201018e12d41a38031193207146b640ed8142003400380010db60b841d98347063e0ebc1da91cb2192364409686eb01490286006800700021b6c17083b3068e472c018912f0eb2341c8648626800f003400086d90db6001c0439081214a0604015848f018a12b41d783b322560ed418f80a4800f003400086d90db6028404181810052441436d80a1010600040c080190052429411a800d000e1d540768dd1048604b486c90d3189e08b48a4412d8062001c3aa91590c4a4572076c00d0002429436d82e5075e0ecc89583b5063e1864052c6db010600040c080e52182060c8528031014a46a40e28cfc814b32340dd8cb2814308d401880a1014a0034003800100a61b6436d8cc1198a096c076808521560b741478291075e0ecc10790de81db001c01880a1014a003400086db1a0e0bac6614063896a10b2018c0630b7a00c4190800d00c616f401880010db60b841d98347063e0ebc1da91cb010e432407690c1030205c46c8818301ca12bc84982cb1ba103b6000800d0b7a04b4018c063010e000436c86db046a00c40c0802b091e031424e84af02ca0f6a018c063046a1b6480e800d000e014c346868519823334662825b058200c46e885e9094e170467f887321b9018e00680ed00021b6c17083b3066e0ebc37190812182018c0fe83d880c71b6c8408001001a0ecc03190c9235505c636d80830002060407280292182060c00682e107660d1c18f83af076a472c02f80532192364484980b3093a01f486380a9057e3232096c6db05c20ecc19b8007198d03b600686910d0a04b40b890a501da0af68d791e5078a0d420b8c0d301a20034003891b197504b600680010d221a1436c86db025a0af41d783b3076a0c7c0b88083214a43040c0912b06a2060c01480e5078a0a3c6a8909282e31b6c0068001057a0ebc0038cc1058245f4662412d801a000436c86db2102020c0c08029220a10ec11a80070eaa014c03186db025a374412184a7094634ec32186f304b627841369018825b10ec24e86db2102020c000818101ca43040c1800d214a08d436c82e50cae0ebc1d9912b076a0c7c849812d093e05c4654443ba10200341ed82dd087601f403f8d548877001c3aa8235001a42041ed82dd05ca090c6e8805301521c64415870508fe18942428d3887b71b6c04180010302039401490c10306429400680530db20ebc1d9912b051e0ed418f909300fa02a438c871d1056206c3a0872b03ce04746464235801a001c00086910d0a1b6c16b83af07660f148c48350801b001c00080530db21b6c1ed800d1992463404190a5030203b4014802b01ca) (ReplayFast.packedGroup 6 0x188c00881690d221a1437182eb02da0ae401e813501c205341a791a7041e0b5412b8075010207d4409849d0872003a0b6c0e105aa017c348868505fe0cac1e7801b0492469a0b4c365239643bc0008c1502da073c1d68c1307be000461386250946038416a816905fe0a44139875f0fb21edc24142eb829a0baa195c3cf01c20b5402f86910d0a04d41a781f5234e095c01384332302204a0b7c005000205bc037865904de001407082d500be1a443428321002200c424b8081026a05341a791a704ae083c0078c812302031c0e78006801f00140a682c9037e01bc8e590ef041207f42ab911b052246dc3af87d90e6a1edc0038ca3001d0bae02f86910d0a4674124c135069d05a600083cf1815004603780050002472c602814d1a9900160088d9500de472c87780050cbe121c67481b51abe03548e5800904de364c02c80a90e3620b43da83df111612d46cd853509010046371800507aa01bc8e586db0022358c6788d55076e13ca0b1c215046504b609380fe80230014008865e814302bc0598560802301bc00286e307aa00448e5805f111602cc25a8163007a02843314011a3960004603832b0c4e05a2002c01100de00140008c0d01be017c24b80a38cb600f4050c16500e900466de8005014201bc018801104d6028c06f91cb0c460b5402f865b1ba2189430d882d100e19142dd8253003601d42369192802301bc8e590ef0142001401880df037e188c02f826b06ca196c008812d096204cc23285d3003a10f2096c6d90db62c940548059114e18946dd401186ca037c16a805f0e361c7c41688090eb61e5400882ff052209cc8db820f04a610cc02086251a5100461b280df037e0b5402f83b505f2473487d831f0866006c8d340059b2e36f403782d5014209bc8e590ef0062037c00882ff04d60d94096800519ea0334124400585920a4419081bf01521c6c416875b236e001407682499a3a0ab4625412d84de12d436d805500b2210465381d910250046037826f0642472c87786d905aa028425a86570b7600c437183b507a60be4124826b05d60044096839799ea0334625412d81be1b8c0964321893e36c2008c01119e90bae02c8d1680230b2406f81bf00be02a438c871b0e3a1c7c415882d103620243a087310eb61eac3ca8011239a0c7c8d3801b00ea11140f3842f072d02866cb8dbd00de472c050426f89661882124c05f06ae4672037c06f19a1091e0428fda848700040a68c0c80df01bc6cb412d825a446a11ac2df0cad072e02d804100e905c636c86db06ca090a0b6c001180a156c2a940a5810a1b8c36c86db21a20a2a037c0a500de197a0b4c0010db21b6c6138c0517f618941b28ad480df00040b6816900de05be21d8c1482d31b8c05286d902d2021416f86db05160a3c10b82bb02da036410780210e121a4434280c30396195c1aa85bb02de12140e781cb0002300c2ad915117ea015c1238245064e0e62037c6e3014a1b640b4808505be1b6c145828f042e0aec0b680d900421c240df807b00de031c25a84b3221e0bac19086db05be1b64042828f042e0a2c1488001180643b48a890a082db05a436d82df0db2021414782171a32029436c8169010a0b7c36d828f042e083c010801b02da02bc061865702de11fc0008c0317f644d48a88057076e1dc20b7c0210036000423f8c0682db1b8c36c808505be1b6c145828f042e0aec01082910e1206fc03d800100de05bc25a80c701ae05b4603416f8e1206fc03d8d6702da1b8c1ea86910d0a05bc1aa8c810a6a348a0b7cd230a6a04ec137416d8002300c5fd913522a2015c1db90a282d30294348868502de05a469c8d5502da072c1aa8235195105b66aa821100ae358c0008c150db2030c0608657015e02ec37183d519e20edc06a816d0ee214bc12e8dc282d31b640b780c30182195c05780bb014a1a4434281690396073c1aa8497049212140b84249839e072c2dd80af01761c240008c051a9234ac6ac8c970a5e015c29a83271ab6091c1cc825d049105a636c816f0186030432b80af0176029437186910d0a0f5424781d906aa125c0b48365090a000436d8c03180e2fec5fa83b7064e29c2297c03d0865123e37180a507aa0cac0b18485807a11fe33184338c1201d20b7c0a5000205bc60a8433087705346be44339aaa0d946b186e307aa33c41db91bc82db35546b186e30db605b2218c6e3029a0f42175c001180e0bac6b643db8e3e02a20b1c6e30db60adc0d683db06ca10c4219853519fa058c62644338db62b4c51c83b7052630ba218c6db19c630ec6b681870a6a25721edcd49187233846ac8187076e14d44b3432b80021b6c6028c0717f6156c1b2876e82df00c40b7832b029a34c2195c16f1a560d940528d2d0dc61b6c1ea8cdf076e2b4c29a86191a8505be052803102de1864190cdcd05d714d40a6826f8dc61a44342834d07a232020b7c0a500621c2424b861901ae015c0df807b1aae0d9410883210e3620b4398875b04de0a4488d82eb030605bc0b580eb06550c866b38cf51b9a03548f642eb81ae1b8c162d117223502960528cd0857f089c01742438c4a433a050cd570142373211ac3270db610ca052c0a5092e124c024803108c23fba0b4c1cf015e02ec0008c05007a155c03a81258a4a15e2052c0a5018610b40928d951ba205a43128d4f238a)) (q (ReplayFast.packedGroup 6 0x1c85282bc800f001436d8009075630fc0068cd1000a0b5c004919b0db22f1c00286db0766076c003400d800a00248cd8cc700120014006919b0db60eac6a682f919a609b452d400d800a0b5c36d83b303b6466c0034009800a0b5c34886850db600241a881d7075e30fc0068009092e037c00286850d220d4484a90c90dc60b1400281d705ae037c04080c7007a1a44346868f055a01d41138127005e10d41ff83f2801b003c004cc290db6001416b83c5075e02bc05d80b523c21a44346868f0062125c01e91a300ea051c11380ff005e0ffc2494005800a0044004800f000a028c02d8009214a00340578075092e45b40318158801b0014051805b0012429404186e30db643040c080f10362056406b816c801300240a680308013365c371800d07aa00148528001001230546b18cf11952051c06a83b702a636fc05481d51b8215cc2778565163902a66df90a5195231dc073805519e24574860818303ce1d1440d872b023e13bc8c98dc0801300340b291cb00121b8c1ea80050152051c0a9816900aa070c0b880c103aa05f40728c5919f233f407384ef049103962b981c302de03541db80e482fb128490f40e580aa01fc04186db01ca05fc0c190c482df35ac0b78d6c81cb015402f802901ca094418f81b3023905c6002800d0dc60f548e58009015205a40e1805501061b6c86081810362039406b817d02e2090c124c11f03671cb4404871f0365090e67c84ef232633f20bec05f093a031c171861e82e300148608183001a472c00481690386015403f817101aa0edc8624171801a359a0b4c07f001a472c00486e307aa00148528c8d19320edc0b48171093e310c1378ca682d3472c36c8059115e329c137852c815301fc8528001180e44d45fa8bfb00aa070c1db816917e2039c0be81d51842128405487190e3a20ac40d87410e5607b408e811f063e1534640417d800242945fa805500fe43040c181e70e8e202438f80a9093a12842b08c2082d300046028c070dc645b45f682b7052628fa0b2cd971b7a001400690a50d221a141aa86e307aa32040b081eb08fa05940a38153214a05a4384807f02e2070c0d9871d10361cac12181d50492060c0be80e718f909260e190a502d2020c36d817f22ae0394193811f1a7e13bc6a14243a14a05a404186db218206040c180e502f906ce03f80a91ace035467a417d83861c6438e882b10361d04395811d064e34b466f9143064505c68528c8d193206e406a83b701521c64415874103da079c6578565030632cc0ea90c082cb32040b081eb08fa01fc38490a502d2020c00086db1806301c89a8bf517f60c9c0e183b701521c6438e882b10361d04395806f17e203c48e1817e80df039c08e400d801a0b5402f80050106000436d806f039203840c080290032469c129918b08663062037cd971b020014006805f00de469c014907f03aa42940b081eb0062054c0a381b3018615d40b28cf1195236fc6e0816f8aca13bc5d34165a39605bc85282d5195a373402a84f518fa05c427b80e7201d01be6de800d0062037c00280a300be01d40b2806e82df37746e841658062001400681530af20d5c0a3831f02c2155c6818165001a0b2413541658af242941378557064201fc16a817d02ca05bc0618cad013a01548ab872d10121eb40b8c0550db2195c2dd826f064213d48848dcc82df02748604165a14a1b8c0d88397195a015487a9156801b001400680118392436424b400f8002302a006cd97000a4294348868506aa00c4006832902c207ac04186e30db21b6c008917104ea0b4c1478291005205fc0d891a1028e003c6be4011800a4294348868506aa00c40068329002205943468691044e196c02d80df014601d485280830d1a1a3c099846d08d605641f980f1005d028e01f80a282cb00c406f80410cb63fb424940a381061b8c36d8dd2802300c40a3801101be016c051406f82ca196a008c6e3036243040d9816103d6429404186e30db60e5c0d8817f01ca004469c8cf1195231dc62383270316256a008c16900fe14b430f80a90e3a206c395811d064e34ac3128d46801b30a4006400f80fe01ba006c2d9000a4294348868506aa00c406f805b0dc60034007801107a60bfc15c916d007a05640b6c07500c711a42494011806219f43428153002240c41af4011876a00c43468691044e037c6ab805b214a05840f5867d092e00f403a82f90cb2124c2da846107fe10b4031900b1a06039465680110d1a1a142f28169023a1cac40d8793072a09b45178a29137a28b457f85f11b71003e00290a50d221a141aa803101be0b640068d5700fa05840f586e3001e0f4c17f91a3052235f4037c397190205a423e8c9d038601bc00180ed1895003e01880411fde1a140a9800f20760d7a0b4c05500ae3252037c0a90e3a206c395811d00230c9c69d400f80823fbc33e868d232e030c32c842d08c20be42d9822e800b33440078d77001e090c002400f8022003c002806f0d221a140b4816f029a04d41a7817102da36320b8c2e300be1a44342834f22ca095a0b7c00502d2003c2184169801e197c037800102d208545ff416985c6017c8b28252801f001403791cb0d221a140b78623002205a409a814d069e3634007816d82e235f2007c06f239605bc3118005002205a40a68d7d00de017c002816f2396) (q (ReplayFast.packedGroup 6 0x30de7e986ba8b5315fc2d44c3385ae0ea2617c29300c646ec0454c2d810a0b74063474f80aa1d3a615c04f005d30a63598698984f0bdc1c28c25812a0ada610c0c50166094c00d8074983b074407b812a97ef12ac5fb4123836e43d40914c19a06a1e7a60ac39d061a0dd2609c09d0361303616b83b2981715f42d24c078972140c26a4c058d6218341cc4c03881610d25ffc69320492fee16e83b097ef0fa421e4bf58c6e06525f8c42f0d1e1b9a5f6c6cd0ffd2f0e34d8fe4972f1a343734b258c1a206a58ec7c30606191418b4aff8c4a14d257dc53f0ad11fee31d87fa95df1b643734ad58c1e4092569c41708592ab62088434950303842b881cf1ff929fe29786210c5929c62dc87609473105c21d4a3585020dea501c5010ae1239e28388e709a927962c483de936708141e9495d8b1a00ba48dc6410cb5239e31288af904e1af2453c7bd09a921ce08b842c908316342c5802e9017151c405483d8a2241b4269483b85e630b241cc3810dcd1fde2a087f6906f15441dd4203840607cc06348358a3615c2419c113088520c60828194905b0a04240482b829606aa411c5530cca1af240dc5890905206648a86b8902f0a041ba481585f2197a408c30506d5203e28e903a8ff701fc03e87fa901b245435e480b80f601e4404c1e30325201e24787d11003208435e47fb8afe18b23fbc4bb0a75091616e837122e5002e888800b0489128e03f84a30d211fce04080d9018d1fb600c822c8fd70f8422e90108fc7187c27547e1a27a2b623ecc04b04651f5e01c8055019a1f4c03790eb0e1d1f4e0c5808a8f971a7411947c98b1e0f7a3e0c5250aed1ede06f85d980863fb20ccc0f1039206640bc4271858e084413840b58b2e02d22eac5d50bb21a621f6c3ed07d61a621e6c3cd0dcd1ed615781a722651ece16b80e107920bfa3d7c0a905311eb622f843c8f570f2c37347a98b1240923d2c53f0a591e8e16c82fe8f330b2c8884795855e1b9a3c9c3b10f230c3480a47858742031a3bfc1db0ed91dce2c784408ee31934063476f81de04aa3a1c1e9011a449c3a1476d85ca3fea3b5c4b106511d9e2c484408d8f1b1c389476387c21d7e25890108eb70c141b34759805a08ca3abc3170eee1e741dc47558b9a00322e8c11f002717440094751816202bc1d7474d85621b9a3a4c3e120211d1e18f835e8e7f1a6c373473d83b6156239cc3e100191cce010822c8e6312cc1f0843c8e5b19f42a9472b87c2117c20f4727808e03641588725834a027a390c2e507611c7e80485a88e3b103481790248e3716c420f47198c4e13ca38bc3e1083d09c6045871704e11c562a9867d07750f9e1f383e50d311c4619683538f021dd21a5c34b0d160d4a076c07901d91c36353916a8b9301842e447098d363ffa37ac5eb20351bce36d901e80df06dc037443380b610ca099c06102651bc60db91688ddf06dc69344f980f213e22adc0010ab51bb6025822c80db014c036406980a601a2035c05300d518be369862e8c5b1b4c316462b8da618aa314c6d30c5114f636a853c8a6f1b5429b416b80f605aa047c079011d09c603e8270811701e4045424b80ae092a122c0570489047e02a811e82430154090412380aa048a08ec0550239023603c808c86cf1b5c1b3453b8daa14ea29cc6d50a711bae36a8fd086d71b5c1b543698dae0da2374c8230f911b8641187848d9b208c3f54531906614c2365c8330ec51b26419873889cf206c27346c790361c92348c82b0e29138e41584e28cfb1e943d146798f4a1e42322c7a50efd190e3d2876a8c731e943ab46378f4a1cfa31ac7e30fc118ce3f187d28c4f1f8c3e546258fc61f02311c7e30e79188640788008c3f203c3fb461b901e1eca2dec80f0fd913a641e84e8842720f410945b9907a1fea2dbc83d0fe516d63cc880c8b671f64405455d90121d1a272c82d09c9154e41d86e08a6b20e4370453190621b82297c8370dc114b641a86e089eb206433c44f3902e19e2275c8150cf113a6408867884271d2410940138dea004a273c6f100251396376801289c71ba4009416580a606d4069825b006a06140b244a180ae3242072c1b501c9123e36a91b4890f02148154485810a40b2241c69d0b69094602f825089031b6431a425980be096212ac05f04a9094e02f825284af017c12b428f810a0a3a143c085050d0a26042828885170214145447f810a3f62146c08505190dde36d837688c31a6c36344438d3e1392220c6d90c7110f6030843c82570174095409f8102027a21fc69d0b7110ee34e85b6886b1a7c27544318d3e139a217c69f09c510b634f84e887e71b6431b43df8db218ca03ac05b00e90e6634d86c8872f1a6c36643958d361b2a1bec6db06f90de636d837886eb1b6c1ba436581063f3a0bdc08302f505e6041817882ff020c0bf432b80c210fa194c0610881001e23d800686431abc81f42eb87d2400a164c0411fdd0b1602f8fc0857b0004610427580023072139c001182909be0008c1284d70004603424980023012121c001180506ce0008bfe830300045fd417d80022fd20b8c00117e105be0008bec82db00045fb4169800230920b2d14d00d103a6148822c81cb01ec074818502d502d62ca802e81531dec051c80f0ecd018e069912c80230e14159400d80c2110a004c1cf0ac1001e00286910d0a) (ReplayFast.packedGroup 6 0x116c30d88fd1201186e48b861b0f62016c70a861b0296245a3d8c391088a01843d8814b1a8e35423d8c4450046005448184e10c02107a30dc45b122e354c228844f0f62186c4314d53817e02ec02d8d6b0abe38c247ec42b11b51ec62258fa288b723f448b87b108b6240e030814b1a9923f648b87b100c2016c0a58e128f6302fc05d80611ad6354a22dc1450722240c222845b119a144c2958d568c3700846ae445b828a0e4448183f5082e23f42fc8d6b08b61ec430d8777104a1ae46b6c66b063135ae0a283911206143446d4d6780c2017c79e4d399f5211647d64917922e0184744491790da11447498d3910db016c6f4414580b6158c0a2891710da37aa48bc563122d09963bd90c304c9358e2248e209ac315fc31d85a4922f051448b4d4f8b0e120a48bc39100b6179c48b8e2a8bcf016c0a58e14828b179c6a7814b0289357e35f8d5998b2207a6a7cd59089e112c6a785e700423e8c6aecf210b621f626adc5c11e8135661c889171aa9218e22788629aaf02fc05d80611aa7157c7d74d4f8bce05146a78d53029611646aac0611f51354e1c8891700c2052c7d84d4f889e05142f3814b08a2218e05f88631f75179e6a785e708a221b474c45e7817e02ec030855f1d15178e2f386870bc5353e0308e891a73112c7438d4f082e34e473a4d4f888a112c743871b1ce905167408d4f028a3df41c889169a9f017402d815d088a0e4429584e11a9d35466a8845708963de26a8cf6d08a23dc26a7c0611a9b3dcc6a4c44b1edd1c6e01180150e35351e270852a9a7f16c469c46c783161b1a667c6770cd613ea609c2af05fd245e28a850911d1239604e849a91a30e4429548bd90de207a44bcccf0d7d224e31f85aa8d8f0234363810891230bfc331488f89724192446c38505f20f62438c6b106b20e62430c61308ed1d5e02f8f00872321b41c84429998e0c5a176d18505d90e461c88fb3072223ac3ab888f00c2017c02e88911d4e3af4227835b10e221844468321085121c602e80611d7a017c75387570c263b0c2df825f064221c2448c06111d613c47d5475780c2017402d8e311be213c47134325864a1d5a447c05b10da38641c8886d00ba018402f8f851eee3ac4799844f09e222e481d86af0d622394448823f10cd21b605f88638176157a1c8c391017602fc2af86c51efd0e4628085290a4222f41ae86c306b6052c0a888630722226469f88eb0d5a018402f886d0bca15ec2c7890511aa242c48b854509720c0c44b43918b760e4411f8893111e351c44848bd817602fc2af88bd07321abc47588d10856243a468c529117d22f60308f7690731b6c41c48bb8712027415d48b58712304a456c7770631225e31d86d31fb9211664f91868dc33c94780825f1bfd10a611f88bc8723017c02d8391117a240446888e5112e151425c86ad0ace1f743ef87bb0dd2134c27d84490896381a1c8c06100be017445a88b911b621144628891115a17dc2a286ab06063b9c7548f3f1cf2159c0f281e101ce10a43ef874f0dc20e4419648b59a9222ec45a8d478a8a351c2b34d4980c2017c2fb842b1e7d351e25c87dd0fbe1ddc3749065111a351618183169a7f240446888970a8a0c0c2b387dd10df1ddc18b486d80c2017c69d486380c2017c436886710c2218c2a284b90ace1f743ef87bb0dd2408c83283f910e221bc69dc5870bc934e600a802104651c66354871920c906fe0de81bf20b934de3498697044d34ce14782891a630c34696c38106ed34ae259843c9a5319542c785de9a4f02cc05886569a47027c1c186e69a3b01f403d8e0b06e237d20e3c1c705a20e6a68cc0d90336027a163c3f10d31092e163824a9a2f03ec0954d1381ae01d2688c8370d7d342610585749a0f080c2ba46218a5e18843144c1586fe30523e6c7cd0325340e36d837f0dcd340635186b899ff14743c34cfd87f233e62bf85a2994f19a43358ca699eb19ac35d4c2d839a30b2674c58719d110561c4809d056d100e2018415005d1dce04380850ee533c63f8863904c533be080831a99d714b481a831699af021c0428cd699d318148124ce78d5e0e62671c5270729338610483d899bf13cc66cc62509a5335e343844099ab192c32e4cd3881a4092668ce6f1cd2061c71a4ccf903e1ddc8c34ccd8632191441486bc9997145c2174cc98b4a331e2de877a991b0e146464cc586060c62656c3870102020c6564cc3820206ba660ce6d030e38ca65fd16705312fd65fa85529977401c8bb4cb98d3a1b9a65bc81f19671ddc8bb4caf8afe1692656c205035932a625d84d4994f1354651c319193f19143e14017802e009c1164c9d8102021415c4c998a5e16f42d14c978c4218aa64ac2b91923005c01382329913322435d4c8d810202148e04c7198e23b5a644c701105113e6019806b237613e21a9c6a706160c641a9832e990f07f41e94c818dfe135263ec18b030a390263bc5110976229e453852c98eb2bfc2694c719cae061c7744c6d85b608741294c6785aa3142631c6670ce613ea62cc7770639315631e826d105e0d9e89f83668447088c112869898a73efc285854d0f9e1f742b44c51842a094a3d6c3e10f59313607083cf05fd312e2b28e2c988f03840e680c6988b0384621c1cf018d31062598328987f0b4c14f8217050d30ee1dd879d0f3e1ddc61cc8211f8d)))) (q (q (ReplayFast.packedGroup 6 0x37920f3c7230002139c0a8805b1bf6018c248800100b637940db80010006039c0bc805f00b601440c580cd1ae6449c0378e0505823832084c1b701aa1d3a074c22d0875034605e80bb22be0012031c00100b60344031807900f637944818df480c703440bc80010016016c0318e0d05821c8c2738151120203540db800301ce01440378e2101d20f7401d84e481d3016c7058dff054a1cca068c1790002002c02d80631c1a0b0439184e702a2240406a81b70006039c0288e2107ba00ec06880e9011601bc0f384e50306062c7058de51af637fa074c05b00fa01ec4218e0b1bea0d5c12283d481a3002c16080d5017a02ec02d83b5076e386c0688d1d075d034602d8e2100760f740db800b01ce0144037912709ca382c6ff808d23aa3792037c72900de4742045c7450e8243cc348806f884e047a031c0010e46139c0a880031202236436280630c36016c37283cb182635f41928de480c7016c000861b182e1b9a005c05f00b63812000c17908a2112c001872309ce054402f88d100de00047a18f3b1a7e1d5a000c44508962124028800b00c600040768f0a80c70144005844508962124228800101163d7c1568d7c801706dc06880e700c6096c1608705229643ac3a586f10856109c005408b836e0344222844b1092000407380511a7e03b47ab806304b60b04382914b107e444487584270de101be22584510e1601bc72d8d3f1cc101be228844b00be01bc7a18d3f1e7501be0c5807901a200d42228051002a0084084806900de1ca489380e9011501be0db80d1006a039c03786f1047608e4212842721951c2e2288e4f1e4a1d5c362844508962124000810900c63c2c37383cb1afa0c9614887468213062c03c81b701a20144382870b021243ac2ae82c1059a01bc19281e691a3112c2288ef11df634fc77048af8f76134a424c8631b45211e26386988e4705e4391844f0896318c7d18d3f1e411c8e625817909e223aa383c2750dcd139e02d87071c29090601c807901ce06dc04680cd0e261c3c87984e70d22090408e470782f211440308d4d1f0234fc78944fb838a13dc08f417980c23dcc0bc84fb1aa201843838d3f1e391c1e0308d3882f305440bc44fb82f23544030815109f5189e1fc85051f41153e7cf84571f5913ee7d484551f3d05e60bc80611de504260db80e701a200d402887050e0e1c2c87586910e461574378810903d213242b1854f11a105e60bc806100b609bc6d786e6875312e435284fb0c4e22ba0bccd51000604044248179075202240c581a900be018479e88471952096c39982ab1eb10ea60308e5d0dca018402d826f1ace32a20bcc061120605e472e436d817a02ec1b683a89093000c080805d00b605520bcc0030316354405d8061003e30bc0bc838106de21246c08f48985f017c0308f3d017a02b4010838307120e1c1438f49185e0bfc7ac4c2f8316034401a8c2e920702ec056801f002a067c481809e9b030a4c6c047478e8e1f5a6c0c6e500c2016c13787331afa3c22609c0bd015a304a399c0150e6535f605e80ad0f560bfa046c18b011935ee0568015054e027a272c07d042213926b9c039011b0334046474383161d0a6b3c01500421d3411646c7819a1b1a6abd02510db1a4c21640038006016c70a800310d9240602d8dfa91b3018402d8e231ac638ba436cd5710d9116e02e805b1bdd05c62a580bf0176017402d8023003e05f456d907f09ee156c46c4003800624040308f7302963a220a2c587204900ce41286be8007000c0308d4d1202000c225814b1d0d000e22d89010296359c0a2805d000613dc732400380b605c40a28d67094a116c222886300be017443684511d26399473b81c5006638dc2488e8d01da39ec03f8051000503b605e80ad0f561e5417f403380b605c422288630066032c6b98e7b0f56017c73b80bd015a014417f865905223a5416780ec9ae7032c019805f1cee014400a8021058203b473a82910b6208c26b8c1510361359e0308e8908b6355e0a589009aab1bfc35f4d47870605ea607c6450639116e480845b09c23a0222dc05b088a303c22d8e14981f01847b949178d4a1af2480c1451202303c48b8d47189635442a5805b09da15c446d81431aad3546030805b1c45351e030805d1aa2359c6aa8ebb1eb213bc6a34d5180be01742278f411d7e35447ae4d6b8d76357683483188007034c12d82c10d221d3c382800300d1354627b8d4784b6219a480c901122f01844368e89089e3a3a480c1450a96016c0108901181e15c46a381431aa2245c62584ed11b6355e2b28dfa9aa332a42278f209953018478e4c0f80c2303c7b9844f1ef9318e030805b0bce406a480c44500c2318c43189011b5e112c2278fa298c7186c37345e7889e179a625c05b1c55245e2a5806100ba016c6fc8e25189637b427788da8bcf11447da4145995235442278917028a179c6318f7c9aa718fc18e8cc70b55354648b81450bce01846318f729a8f0aac3764ca98bce051448b8c0f18c7050c2bc4c0f80b63852481c38102f12406030805b183630442238c0e91fb44c466248638046005434f869d083d186e05f805f00b6008c56d8007800e09ca2f3c9170c36179a3d8cc630b851c6e2a08ca88c37245c30d83f51205186e0a28917088a01840a5851b1ede3dcc22dc4511f021c6c7894145828a) (ReplayFast.packedGroup 6 0x1afc5c6440f881e1a74473440f92d62c521b6c65f0db60e0439f8dbb04d211ec106840f133a32e46164325864a0db2616c8e711b630b46e149fd92fe37045b9499d841a0a8c24d86db070232e400c829f0db60e0439f841f133a1ccc5bd89fd162925ae63d896a933b0c5400c86db07021cfc3db8467133a34b45a380f702ad103e151849b1b7609f480e8087005e05ec20d804d081e010c13c86db07021cfc373865b0d0619ec33f86151a5a17a41d88337068e055267ecbbd17b62e9c6b989a8933b0e3439988008e6f2674418873720861fdc5e34c2d97822eb425d8d9e8e672f1c25d8d8c86e71ccc1b94bf583c6331460c83be91cf236c59847339b8a2b621b9c90104fa2b6400e823308f636ec56c80230056007408c83730db60e0439f82bb010e09e404a80c70e660e0436d85750dce30b46de473387020aec04a808904fa09e41348bf503be30b46968d3306021ccc5c78da911b62de45b98c5317091cce6ae873319fa18ec4734d738976364a399c8db0e6626644d78c5313191cce0828733032d2fd61348bf503ba0e341d38c471ae6236c6bd4dc9897626625fac27d04f209a40eb8d3306be311c6ae8dc911b62f445fa89b09b93236c4b481051d010dce56c83731b8b0a8c89e4dc396f225fc5b98b851b83078c6298b6a91cf2edc4d18bcf097604144738bac9b7f17ec7eb4551877e154435d49b78972364a3edd0430fb510ce00e823286e72b64015817b03920744057837106e6007408c8dbb07021b6c32f86630dce08d434d867b0866173c1aa835f02a926764ce89b70fee410435d4dbb870209e417c8db915b2008c015801d1b7636fc15d82f904fa24041194dbf85f236e436d8087012a031c80983a11b7b1a0c6964dbb86e205ec0e483d49b7312bc32f4db185ba341a243c4b911cd0bde243815c83e336c41c482dd05ee074c0f881ac9b63008405e828e85ef0a3c063821705ee0aea396c72d077936b64088daba09a45da6d4c8db16d5369621585c29b4318342414d9f97ca364c4d84d9b842e10ea6cbc1050b9536561fc90229b1b26e40828d8c9a4715c424d83f51a45364e08288e69b23119c20f4d8d97662fac473c6a511cd3606027849a9afb103c24d480196f6260c58a8b8d16da4144352850b10021e7a6bdcb3117ca2f4456489b103c614446a84d739aba2e3a6b3c7c30c8a33126aecbeb17b22b344dc8511060604146ae8fca9ac7078c6a8c8371f95353620d8d3f845610ea69cc60f081a11ca691c50109b6134c08284b9132134760e480c69a27106c24d4cfd8da6236c2968a7f16f2268c81a8675020a0c62091c055024529fe3698a7e99530d5c1a549fd93062e0c4fe8b8d03c617ec771446982b211a40aa4c7b820a318a0c8c10509b6411c0c84c6389b6312e64f831c988f2e3c468c6d311a22e1a617c52b02b1304e16f865c980f087416d828e97eb04140f18e6e968f03c408c49158a1e14442818b4692070d7c0ac49018cbe198c16f86010cad236e36988d18c76234246cc4d50cee0c62466c10518f62332468c57f14fd23360828bf490c7245435f48498d4a2032421c2df0cbd20fe1af8d828fa7142c406476d8db6348a386c6d70e19000e0668002884b1a9421242a581020a923abc4511ac51d2e31d8cfc8e8f0b5c623474380721f4a046c039011916a631d85a88e43076c39045cb8a8a301a099c0df02650af636d817f00561b6485f80c315b2074c00241718176016c030826f017e05c42b082bc81a3172c0684741807a344a23fc2db08fd1cf603d807d10211cce81b83188e4b145c2b84723840a15d2385c21504a11bde186834c8deb1a241ca46f18be218fc60546c785aa095a348c7e90ea5186e014801904650d8e12b82e306c5179e06c872489cf085412a44e58d2a179224fc69706a1121e3b7815e849712d439e42118422092a22dc04b0231109628384b909fd0f2e35985870bbd0c9619286f486db38bc192c5e71a710a9602d80d70ed909062c9802e84770ecc1d8837f202908e62e68d2a83db087424341e79dfe096c78441798b2a12341ef410983ae0ec2076c28105650346343867f0d1a1a4c11080ad85aa094a053c049013d01be03788cd0a162312037c5110a0e236a000c05d00b600040bc8def00ba11440378ec11a7e3a92045c25b058243a2037c05d08b6112c75c40638a8212ec269400b903e150425d88ae800700e43a1400182f2000c27387230002018c053800a80a31bf435f400b81a21114431815100b6008c00a808b083e146c028800b1c5237ec6f280e700b602b424f807f017e02ec02d82c1021213dc2ac8e2c80a300542228023083e1324073805f00b600e402886c71bed014602d805100dd022e0a8805f00b601440458e0500df37ec01c807901ce06dc066806f0119022e068844510c6054402d8dfb1bca022c056c0ed1c19022e22281b700b638a424f807f00be381443180e700a20354160810901161bdc27b831f064e386c056856303d207b40c283b50dce0db46fa40ad8722105c29540a7888a1c8c0318023017e2b6c431800109ce054400180e702f2017c02d80510922079c05682391c0a37ec0db818b019a35cc037c713224e43cc037811f014e109412042398002016c6f240ad8f5602f4056805b00fa01e46f186e705420bfa0f3c0630922000402d81e700f2)) (q (ReplayFast.packedGroup 6 0x4145d14df196fe151c4c3471583c61c526bdccc706352c8e3f787f10c8a1894591831a984b14445d1cca71af52c8e33b84d8962b17ac32d49fd8d4617d447e4533820a14ca466c5870c02120a3c9c5ed0d7519be3be86450c4a154c33784d88bbf181c2ef47379be22f3a399c46f008611da396c4af0cad06467148190877b05ec3c9419183e238cc01183810db6021c23d873f0e6615d42b8883903be2334280868306f60dd40b08ba302f60e34612802b095e149432f865b083e0b9c2f5849b011206445c786d316320ef4396879d0c761b240c9897e83231cdc3698191077a1cb43ce863b0d921f3c41887f71331064636981910fee1f5431986370a6a20c431d896883232c8c4b38b0707f2064239bc9b90e6e041465348cd839207341bc4809861a0e9c1ba47338e660e040f8880903a62332404c38110120dd2399c38103e21ccc466d01510131a0c41c48018976348a399c6db07021cfc0f88e3308f605845d1817b168e0c541ba838d0e6620045bf86d316322e44404863b13f920262a9867d20a2261a399cb1508f607c401487330da6233471a82e704660ae404488091fd20ee431d879d13321f3c3fb48cd8da608cc15c8089166218ec29a88cd0c661fdc4b3480983c6202470583bc9c6b186c1594e3387021b6c17c82b3056e36e43a68ad90d0600ac1bd8e3186ea074c0bd4e298d3a20e2713c5fb1bf1382e364879c9bf31b4c2bf863b1bef40242d24de1860622f2612c83b184a374e172865e8c431b4c2bf863b0c41309641d8c25018d373640f87cf1f7d37260598ad8942b17fc2f98a149ab3356435e4dc18d3e20e26dec6a7156935b606183b09a870a9c24d4c53a08214ea623c02b15b1301e5d68c5317812e8e00c801d02f6030c56c48e787c6239a439c41910e52e361c2873e91cf148421748af8a2a14345d1483d800222fa3e9c51f0f0d1ee620c849a8f131a943e945338da614b453f90351ad912260628ad886db144441e86be83e31224603836d203a09a423d890103e21e246238dc10c02183c2f58dcd171e2ddc5bf8ae514022d045c583051f9a1604691881f0f161ff4408862f0a66350a3c4c7891b7a2e423c4c26908f61e246fb8b8c83e30db404e8489120237240f887b91b82180430785eb115e12ec6e983051a462f545b088e71439374e57a89e115ba239e41e8fcc915f2ef45e286a31bc11ee604e826908f6382c3dc41f19202372423d8dd303e2239c6e08dbd0c1e37343468d4d097602745ed8b650a1e37e40ef88af016201d413a8151001d22be346828f014a085c173843b077e0fd4457879c91cf11ec13489011b92236c3c48be483e307c423d88e68f1302741c480870f11239e1348b371b7a239a6e9c47b04d22f246de87b89b93367c603809d0712407423d8dc9178e12ec5ec8511107a374c35f86a30bd6178c5f34dc99b9236f45f54dc9978e12ec71347898e7e37243098e29018a09dc56c84330f1138a6147801b005a107c4724e2796022f8c5f58bd91b92184c5b183f90a1e45dc64f84d29b6f00a483e4d439b6e17046a141f1813a0e2404382f91b7207c4712c1fd07a937e625d809d071222d40d6810102c2135482287f69bc702741c488b5035a04040b083190cee14ea6e7c40d11c9008e0118dce91a30b9c1df448986da09a46e884891bc623446fc4e19a3921af2709c50b16d5374e25d8dd29c1b141c5cf48d188f6234404e847b1c1712ec46d8e0712022f42703c511107a1af43528bac9bf30e2436d873f08f637ba6fbc8db170937c62818baa9bdf236c5f24de39ba209a46f14ded9bba20526f1c47b0f73236c5e0448986da2f1c5c78ddd1ba202741c4847b0976378c3f0848911ca15c432d83f50a02119c269841f0f72013482181af02c21fda6f1c4bb1bc637ae04e8be317b2144441e86bf1bcb17ec50f4de387121b6c39f8bea9bc3144435e881f107a1ddc33b83169bbf07bc0634ddd895e2b641f188e49ba71af440f87bb0f9e13543fb810102c206ba6e8c3890db632e26e7c0bf15b1373634e8fe4907b207c3dd883c920307fc2ba436d86da2402691c6d30b021a8c3ae8d22920309a423d89011b9e236c5c389011b9e11ec13488db178226c423d826911b6373457c4dcf971e2f1c13489b908f62c046e6c1670fee1e3c4084dc99b3e196a6e2c6250fdd367e25782df1b3d24066e280c505a624026e2cdc10c1e1a74147801b005a2b6405984af00ea197c1508dc380621b9a6e0cdbb051e031456c83f107c640926dec60d1b760a3c1698c129b77089410b84829b530d5c1e84d9f851e00b456c4d938a0e2e8a674c40d19d136361a780f783a203dc0bd4d7b8d7a236640f87770f7623626b9cc9f09a935b633a831a9abb3efc82285ca9a6722f435f4d23903e1aea67ec38d20a13206298852d103e40d46b686ba985b180c2c385de97eb078c0cb41458c06051257fcaff09b12ce641790431f7e2eca2efc6af0bbd0dce81a831c86db0db41b94b1599fa2dfa4cec50b0a2a2ce24b5cbd917d62f1c4dc85110d7e12ec0828c80881f04145fa436d895e122406180b3017e36ec1c086db04d211ec39f865f05ce0a8c24d83f506da15c42ba86e70cb614040ef86830d3a17ac233841f003205ec696838d081e0ef43ce879f0f7620844b588db170e136c26981051b9125ae2b885011a46) (q (ReplayFast.packedGroup 6 0x1a7c41c89969b23114c2268f9e980f1a541ba4997804620d44cb847b1f9a2cc45e881e3180d265e2a18997178135762fd89329a13346462c881f1a121af268cc5870c024092684c6a317a9340617585e299b314345cf4c779e9216a261cc63b0c7a24fa61bc3f50b512ee631e8a668bbf0c341d2837487e312bc33043c98a1626520f8c50b16d9008e0118b8f03e20f247e981f11d4a0f240f88023203a396c56c802d07de0fc45dc8c370c0e1abc2ef85e50ca6094261bc69b20ae1b6c7e78df108f630dc3208621170d30de34d905720aa2ddc5c38b8b130e2d042a185ef1bf10f261e481f097731a6c36d830d0d621a620f8cbb903e21a7468147358e6a0a2237ec6fd0d752ee64cb81f094ff40742c386011cc24094257840715b1246e2f98b4083e32ee40118a7f0ae214042ba847b16ee3b5c0f8854303fe261a0f8c47b0c4207c448d4bb9804629fc5bb847b177214fc5bf4bb98c761b4c5bf85350c663efc5b84b9b8c7630dc67c4a7f80462e1a4eec4c116dd265e7148fcc92d718fc298474b87f21d2c66c87ee8f2312e45cd476d8a923b8a37dcdcd0d7114ce8048cf8832307f40d8402380460644299869b0ed906462998023032224044dc4191804614cc0c886fb0d3a1db682b89b88e6b16346cd459d8b3a3f7237dcbe305971db45e38a6d17d62f6436a863f0a221bea0c8c0230eda0b2c011876d03222f1c39a8bea8edb15042a28bb88e6b12ec6f5416b8a1e0fe42694023804614cc36d87351fa61db40b58fce8edb1a6c82b847b136230944b585eb1236188239ac02307931a6c41c416b8e460f22011c0230d3a38a439a402382d614cc3c885750046031405984af1b72196c2f582e703be1db436f8541178226842bf82050b4a2ca44ee87f08edb17ac3b6896b9bf226c23b6c20505fd008e011808715b21f8400e80d90bce1db468c809f0d0640546d883768c931b343cf41f1870207c40c8809d11ca0ae41f1864891b7013c20f479182d614cc3c88541120226823c8c16b070207c40c8857111ca02741f18ddd0572196c324c04f1b2105ae0b5869d0c921cd66818fcc8c9305ac2998649059615046e889968c93151416545b3897631d2165cdd1032107062fd8a0c82d725ac299847b18723094369816b13762f946f783830c7609a4296882f206a410c6a287f7159e05843c8416b89763094369836114fe18ec31088db1d5214b441782cb0206208482185370fee12a40e0816b0e6a16cc3c9864894ff1b4c4d88a6717a20e0c31e8511105e203482186670d4e1fdc53f8ac902c209a43c84c39984a1b4c5de8bc91782144431d86fa92d714cc4b582f9187215042a28ded132d30e60c881f1082925ae369847b184a06440f8896b082a2f9459b8bc905ce18ec2968531105e40d43ce90431d4e378a612c5410a8a2ef24b5c191013a25ac5e88e27142525ae288896b0c761b4c37d4a03a06a30e24b5cbc10976381a453c507174d14ce0c18533114e280c71a8ad9095e39a47e683c90cb617ac2a4818312d5280e2998549114e04145e38be314da1b5431f8c0e914f15240c181908a6704142a481830322280c1e48533184a38d456c84af0cb639a430786d3179229bc5ed8b65097618f428788a6984b0414369854908f6309431e852d105e1ef42dc8c770c8218843148be50ce6160426a8e7917bd31de369863d0a5a40d432d85eb1bf22f947dd8ec0984b11ec7ea8a668a67060c1e4901d08f631dc71a8ad9095e398432d85eb0c1e04143698549184a18f42968533206a20841348cc5182a2b2c6808a9a984b309453143c986fe021c6848d030aea03140618db90d060f2481c837502f600a41444c77820a1b4c2a48ebd0da6299c52d8a630c7631da501c549030606447e68a030a92060c0c881050db63f6c5f28d5d1f9f1a6c72d8fce9fb715247ecc47b1fab18843208b151bf1357623d8bc117a235745d64a038a9204140c181911d523f345014ea98da63aa2684cad9003a1f84684809e9f9f2b643f086e71f9e15d27e9ce350c1a3f4656c84af0cb53f3e00e85e69a03144c68043bd82f60ef27e6ce351cb62b621dec3bd06f13f0630985290d9d3eee1868c15073a1ac41ac81ed06993d7e21585f30a1a3d7a7d0c54512a13d7e7af86bc9ee316dc40e4f5f904a187c2e14f5986061aac274495d887e120c20d895c9eaf0e348334ed7971e293c5c38b911dae1fc42de8645104a3f1a709ce1316f13d26663831c9e8717ec5004f3da39e198a785d1df0cc5359e6b385ca9e1312e46b9cd7319893c062878503169123462e587c30cc619f44684c0586b630125a1c5070a262d0a74ac6b11d293bfe6f08fca9df73f5435f4ee782020c72771c54513513b5e2bf863b0b5216941fa85eb0936196c33180890c820b9c3148a7105393b0e0828cc514653b066628ac89d7b18f46074ebb8a5a40d475cc10506393aa631d8c0e940704142a48a031c1b04142a48e331c1a2e8a753c1df077d3a9634d8d029d33181c74ac35b0731280e5018ba29d1b148c81d47938d461e4a745c6090cb539e628083209cdf133c2d442c787de0b1a607cc0f0aa539a6306865a9cc3180446685e30cc20f2c8d84e5d8a0e14445cf4e35805a007471a4e5b818a02cc7204e5785ce198a727c37f061a0e741bb4e4185fe36e271ac3f107c603a2719c5111c17) (ReplayFast.packedGroup 6 0xb2c1c186f30a4a347a737cbc70a822e3a305c60b08c12f3e29185789773149c83a4b4f83fe15e24eec625204121260ff8124900f12ec4ee42cb9b9a0b2c4038ed710922de42a08bb690930b2c4038ed71772212482c8bcf173e14348038b4e977321241658ed7100e41645e78e5d16f121261658ed7100e2f343698a5d0c7a41645e78849173d201e76b82cb17c60b2c76b88070a7e2f02403c8070da60b2c76b8bb90f122eb2713d03307b1164671385a48597373416542418b220902375c40b09250b2e1658bd90dd60b2c73746cd8c761b4c29690350d9a40fa737c63b0da62dfc5318c250a5a40d43668e6e9bdb0fd47d2482f8bf6284a2d4c405085910a621485a88597373416548079b9a1baa2d9c50b100d008e41785b32086008a614c63b1bd90b2e37590591046406c6148511059618ec2a9882f0a5e191482185bd1e8612ec2d9802387ea008c249854b08f614da7a1ce6f14b530a680d8b8f1e8637e2375c6eb20b23b5c5f246eba0b22f6c375905914dd1bae375904520b229ac2a28c290aa6190c32281fd1a8a2b3c60a839d06ae09a41eb82e705311bae82c8a6f20b241142a28a6b1852154c32286eb061a351456746eba0b22fac82c904514d630a42a2852f0b7a20bc82185530c860e0c59b8bc90b520fd482981610dd6152c011505394d64054134900f144129ae31f863b14d5411e3419056a08b41645c84e6f8c7e0c74737880c806716f401950418bf6271a81fc5a9099e0c72525c63f0c76292a81cc7c5103940de3578607073140c63568ba6a05b327c26c4fd59faa1dd2815c4d31b8a16a2612cc2516fd407e04c81b0a037151429f8b76a033184c754501786ba321a807c2e905313a663578e98a01b044c29084428c5715fc31545338da614ca657cd45198e32ba805c429195d1a463488266992f14bc2bf8c96a01308fc2e2500788163f3a163c4af058e2b62801cdc50b553ffe812804f0459201e35288069ff711ec1fa84929fab410c29c4ea98a523f525fdd01517f60dda415c151105533d6059855e98531b4c5f547a7842e3f721fec4e30f4e0ff2375c4bb0dd527ee34e85871851208e3698ea8901b208c32283170ce219ac406491b923627ea59eccf5062d27ee59e85ff13f52a9635386a315493fc62c6822c9a2702646894d559582143c54c44d79aaa135a589c3030d4e0cb2582cb0516252d5617483b8960b14545824b3b9542144c54a499d96422c348328b32922b2cec48a899d1fe12d0e18a837496772cec5a18b5496772da45be850d1675342604180271a112d565aa85051749008e01184929fe32dbc2848b3e9fdf1a9c3518aca81d300b400e858b01d13fb60e681aa86f30ddc1bc808506293fae041808506f13e5e7cb85651ddd0c561898315005d3fa60418081035d208e41488229fbb0b4c1444fdb8d4a1a9c5574fd98a423f561ae86ce9fa7142c28a8b489f9f044c28f84348323044c0c84fcd8a0210d27ddc4b70cee33ba7d2c4b7085d3c2e2f285e11dc712cc8084ed78d3a415a677ccef08593b06802822c9d7b058429d4ea98daa2f1a661c52d0a5e40d4051831b0536022466145b38daa16ca6f5c79d077d065e0f18deb032d3a9e3bb87c69cf33f5c40f867510dd389e33584289bdf011404f4b39804620d459c4dc19f4a3eac2258e2c96732ce46e08022967337bc1e4847b178e2f646f686d50a7e2ce2703c113086937be01188ad0d3e20e47e6437386e61cea6f6ca6d0c7e2f8a6f5c73b0c6e40d42a986710631378e6638c0a968b142c28a8b44928326b431f894091cf14642b843c98792008c34f8de315b20fbc4734de39a0620e472d4c379e16196a5ddc6b10a42414a1e4c023106a008c34f90570791188635985930d310f2601183c9177637044cf88ad08f618843208c3709862b6406280b305fe197a61bc47b133e1884320863b0da614b43668c37085a126c32f8bbf808a036c04f4bbb804637045df499f933e2eec2a189a6933f14fc2a3899e977f008c45683c90da611ec7e68bbf179e299429f863d105e410c7df8baa9b9b1a7c82b4db181321ee2684d01506ee0b7414443c9804622b41e44a7f860633324cbcabd0a7e2ae2456c69f1a051226797825b1c290f262448023132e1a7c82b83c88e6b1a945ce43c9804620d439a86d30c7614b441090351f8e0f244d44735935214fc4d04489804620d401189970e6a34244b78dc1166211ec20b8a7f0912126c5948b330d4622b2684c0231b82265c684873500461b4c23d8db117a22f04533863d105e410c7df8bac9b6311ec20b8a7f0912373424d88ad18a71a8c3528bae915b0e0c45684b70d261a5c81290150bd6058462986ba9a13008c34f88391f9a26c239ac0231b8236c439a8b2f0a7e2ca239acd090a7e1cd420b8bc08e6b14fc6f18bc1091338d424487349bc714fc6e64ddd822610b26e6c3831782296c53f849b178a1a8c45686930d2e40941ba85eb071a37345064d099a12105c5e84d099bba34242618ad9018a1cd45e84d099a122f426eec3831bb922b61c1842f085a1404080819d0d7a405440f8301115937765318bd114fe2f543518d090d261a5c81283750bd60e345098dcd85d21bf2684c42f085a14040808d089b633f344cc853f1345265e0118835132e3f642a185471779366e899849a8aa3078c2a849978046)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x130c280843b204a155c1958047045a47542f582151c12120432c8807071a26745ed8b6514de28845f48b3717922ed4174842b0a9a3d6a4cec6bf103a2dd43e2899c900f1404753834d1e8a2cdc4038eea9e8b1afc40f87771ea538262f5832b10463f0c704838d18ab2f6c5818beb14de2f2429f830518a93826023822d042a47543a08ea702ca2d947a28e0908963d1a7e1c5010d7e207c3bb8fc3071a413e5ba82be9f87140435f881f0eee011c11682151d4e0d347a9d17720a93a9e753835e9677144c5a54a91967614545484a99a09e0c5a074ced701d22a64776c501169d2a66074800b0d3a2a6421d868d0b16162437381a50aea40042494a99813a011c116802d15310cd619a8f471c123d142258fc29db30d34753c13f06a92a66074809d001634643a0869d008e08b4014858d043240942f58a99008e1c9c2ba854b0dc608b401484c7200a1a8476c86b917922fa45c88b0316ca2ed425d91771d4e419254cc6e7001e09d454c835e9db3207c40e87770f8a45dc741cafd15ca2b744478aec9cdf0b841294e4185ca195a400c35506bd05964008a6e81d30594074809d0016024c2498ad9018a390270bcb03071e2b3a0cfc0db2141059604e800b1a321a742c4843b204a295c049848b0bd6011c36c8741010208b48ea80210902193c32c86e7018e067c0d3872702ca0e34737891516ea1afc5378a2116062d5460c917696eb207c41487770cfa0ee48bb89e105d228f20b2c2150a56423448a816494af16244f28441042e295a074c09d001603a2403cf51076e3d923c8c8070f222dd254cc685105604fc85a907f06aa030462841659d063b6470b8f531e623bb4836816495232a4454a85111531002e76b800a9cc305d41d381ef02520772287c9f113fe143c508400b813a002c30088cd009208b40498891005a031432990111cc1429e359909d90861a62110ceff1535002e11082910016198c79e91c6857f45dc56b40bd96c217d44f9400b84420a4402487410d3a16b42d8800b01b60bfc2488417080e02f406080c505a60b5400386e7034e179c53680490e82020415f4335871e09b4566400b89220884148909d0cbe012434e87650bce15d425a800b0ece0cd2831c9d513c20e3c4f4400b84420a44024869d0eca179c2bc85010aea152c83d85ad0bd609a48538029005a105c26382230d42002c3e3881f0d722e445da8b6517d212e4831400b8d961eec1fa8089001642cc85750a7851a295c4f2509d882e429a4ced09d133942ce1748296a1630ba41314c25a0363092857ca0100c62832853c52b0b62245479050a19a4e197a400cbeb04da2c0a110c09d0442036c17f82d90cb61d0404e80490442036c24882ff05aa001c1698767018a030405e8407082e1a742f585ad0b621b9c0d385e7100229b62b08574900301243a08081215e00bc113830f100108861108662900328f45378a6d149e296c5348a330616200252bc4410c9e0a1a110c4910441210e18790a08ecb41ec37342218442197a1a4ca4f215212e452b4221813a210c85385b10b5a012434e8a39080e088483d86e70bce15d419fc4b5066b195c0608560844301243a08183066a031406183af000a1b9c0d385e70eca00a42958915098e42c412b8221063e0d2419f8eaf1d0641b470b8eed01ce46a2858c52b044e0c3c1af815e8ecb1d940248741010200bc857c52b02be42b41af433580921d943a080810cae0b8c17280050dce069c2f382bf8a56055c0af835f066a0afc856c12702ad210e853809d10860a2a854ca3d14de29b453483051a45429e2d885ad0bd6027402480810d3a1b644f284410c9a193c14380211472024c37380c7034e179c01680290e82429c2ba85790a96140426382230d4229bc5278a4514ae29a435c84b920724192853c52b122a42347be50a394c6296c2a68a56a1430c44017509f85c6094a83dd07b000942765978b210a9a2ca284cd08d02bd3f0e56e8fc31535425e48288f70a9a23aa84ac8d50a0623aa7e3cfc9005e043c221491b923628845b285f717d1246e48d8fc700c628342fa8bc49f8f1f0c3128645104e3f1a849c1b1035e07bc83e508d86be04a40ab5081860a34ca83ad17715c9355604e8496961735545544b05960a2c2c58b850f16592c1658285130a222c22005cb3716662c3458c8b29001641aa811c7bb204541b67b38f53076e3bb2834c6bf103e1ddc3dd918715ba2bb48118ae481e703cc07a86989bbf14a42304d719ae2110a0fdc1fb1bbd419e1ad834ca0bb0c141818a7aa0ab351454250538d3a3d0e1c48aee9cdf2cdc56b91770c8a20a435d86a316652f4e508823f17a5373662986ba8f0b04040d4439f873e1e12614c6d92025280e7a1849690fb2d8c2868bb28ecb000443e46f3828211c2314c0b1015e0ec2011cdcd00450f262bf862880471bcc0118c291cde2032011c7650792296c31d86d3097615040114765949e0f26379857f0c760f240448efb0bd6198c173829d14061d92823c54b0ae9411616b83b0a07f1acc2f0502b8da62e3a58dc4bb09722c6a379d0470de53e9664f80629d1b1ac474646f3a0b21bca684c52508f11bce5f58bb5172212e45e4854107921bcc5b283f920551bce04982cb123a415c1c18d090de605d40cd85750af215842568ffd08ce124a1e4c49707923d0e25687e08de7) (ReplayFast.packedGroup 6 0x209c31a90970ad214fc47b40bb9172425405f80ba872340ec48e40bf91d602fc080890500be0174089885d072224743528ccd122e0c041818829113219f41ab835519fa22c21c8c001207622fa05fc90500c20174285891d0722050c27784ed0aca3a8205dd09511d622e4482805d00b602ec285891d20ee044c7fa815c817723ac05f80bb0abe3abc419509591d60404482909511aa172c312882711d6245c867483380c201747588f8509e23dda037c501106601ba757c06100ba3dd427b8eaea0370e0c1bb48b99172425c48290cf0d42437c35e88270c6a406c2b350df8d121f4c41e48b99172433a86cc78b21b1437641386350acd436e0b3848e9173241428588b8a1af041466248b9800222e434490d6a1b30c141b450d78a021e1c03750d186160cb2867c91d212e0e42863c44b1f4d43162088ad4a183152426d50bf8dae0c1427450bb8eee1b5c1828fbb09d142e6185838f065942de17c8662a16b0be432e50af80c2016c69c50a9903e1eec81050a18d66179434a8354902f0e0440b486d90da10ea603c82d0502301a6f8c5dd213d126604e8498879318ec1e4462b8c7618aa3b6c76d1be1367e3188d9e99f318ec67c42a583b60a92076c38101d91d0e066874283371b6c0cd4ce38d620d6c67141bf836a06fa84ec1b7057d37ae6078295852a31646f5508d820a461a836c51b088520de41b86baa0d70b5c6e942d985b23112834c1e30a8e15a282ac48108fe17a20f9c5710af207cc7fe50398102021c24c4f4597ee124a19dc33b0d310d4609383509ddb194c3304e838b1610248124e5b976a2d942828b909c2f43240024b0b8d2a1a1c1a745db8bb61a62548c387040a06c22f2c6b30bc905965488b0a8017002c7ff81649c13381c15b4dbb8d663f2484e47af898a41f2383c58d0452120a1f8cdbb051d05960b2838900160fc4466860104521ebc38382b70cc2381e3258653051d3746295815c9203072483e46ed9c2e2cda1f8c00b0936059400583890e0e0adc3d786ed0b62355433083f10c6208d2383c00b0936059400587af0dda0e2434e870703fe05c4373470785920e2429589150e0d1bb61c4869d05761bb417d8cd5083601d42da80290dce05c4007814321251ebe6e8816486f300bc0bb83788ddb0ae415d843b05e616342c4828e8b6b0ae415d82f3051d0d260e68bfa833b0d0434c4165833a3bb40b242998c9e0b4c32f42498c9e1202101c26d053106760b28501122a105c70341658b6a002c34e905702ca3d1424b8e5b0fc1059634e834920ae16d4005819d0936105c480854b040617ac1248a6f17d618f40b24249a1020922101c2030cb5092657e8add1d0640e483542038dda198a0b2cb3714de2884581816505d21ebc8bb416f84d609240b7419d80163ffc2da883d06921a7436c86e70706002c66e849b092e0fd424582030bd638245c88b03033a2f22101c6631e7a1e5c1014e098d7e207c3bb87bb1c11413e2158bb49fff105c24d4203840629b27e1c6d70da62c021a4c00b0936105c1a44fa58daa1b5c5784f5b8812130c2164f53882e34627a3c64b09013d162c488cd0c02192c52b848108fe3402712c083010a40521a4c3490b6a002c59b8a6f17222f6c510854505d23b5c24b8b0308f645dc5e487750efa1ddc25d90430c4a1e743fb84d5077e05840808f449b6f36dc1434c559a4e19823c2c1db06ed0d263c2800b1c4a0d2424b8e3507e22b621a4ce25059617ac35f881f0eee18041a49177062e2c045728af515da19c462a434985960d227a2c1df035138963c286630bd61afc40f87bb0eee002c66a83831c493a9e8bb8af49c4b126c1fa8e09a2ee2bc40318ae49b8715142b64cd58db232e2661c0ab016e0bfa3c2c00b092e16d41498e350f0a2b6262ac5450c7a1e22627c5ff0be6287248dc6e722b606b2149c0c505251e1600585b50b120b4c24d83f5207a1e5c76b8b75184a1e142418647123641f40d48bf18202357a3c2c2d3207a1e5c2f5865909020a1c014907d0f0a41a2169c2d305b212025bac589119a192c61f8480933b0b4c1434807809e40923f6c60119a91e5e06090ba8ddb349c3d1429381660bfa124d0ab189e0a4c12445b5870e002c34e85b51a061b9c37682f921a63892376c1fd070e06b40d8819b0dd9086634a82191ffd1d960e9907c8c8f00a43f645b5870e002c34e8d030dce1a3421d81fd02e305c40d681b10106066c07890b7009a00141f1802e866b3904172913a85bb191c2da8796857f039c08f41d185f20aea005c00b0e821a741c38dc2834b0b74147419d9f4a45da0cdc02d005241f485a80c301d32b6c002400b9dae03a4089819b01d2002c28d8434833703a400581a5033a066c34b8ddc833b1a745cb843a833702748ea8047034a03a40058d190d3a08b4014802d0b1a085481287650336120415f419b8e82066c0ce907d085a10d40e981d10d123a9c0aa42bf8d3a002c0748047045a208c68c81a50b1a409415f838d18aa0e342f58dcd103e1ddc82742bf90460afc5ed816516062fac5378bc9060a18f429f8cc2857f17ac023822d042a00b48ea87410656373440f88290eee1e2c33e82bf16ea2fc4089882b085a06ac25b868903be42a41a68b35066a27823b2c6590eca1b9c6dc8ada834b03a40058d19034e06941c4842d086a12dc34486930d2e)) (q (ReplayFast.packedGroup 6 0x34826b7c1330d0619fc15682a3044e032c7168d0b182e020402d803d0e82054c01783ff08dd04ce09982ad1a1504ce1518659055a032c60b87b71ade00f40994d6f8d3a19fc33d869b0bd218546b78c1708da36ca6b7c147029611c2065c0cb1a36390c6b740cb9c86312414880ca9ccf011408c4e43855a346a6b7c4451ade126a64ac04d023131ae34e86e505f620ec6358081192938b634e861b1a35368e6d1844b1b5d20fe34d883e9b67371c68acdb3191e13c468a4db380d631e2658c4f109da32c2652c4ef00d531ce6528db318e636d40354d9d896600326c7c1531afd1c5e02487169adf1a7434f804f092e35961f1841e920b192c4824d3f86f6074c1ba457783ee15da679c219045d33062a28547124932be5558ae5071e2c62650caed156a0e3c5904c4585a6193c32e4b7d907a196c3268f3d0cc62df42308cd7188a464a611c0df1743010c03a4b7d8a4e155a5b6c01b005a107a5b5ce2d08a23eaa474c6b711d2002a59ec4b90a0e135258fc10521c9263e28b857892e7105c81c48e9810e0204206849491bb149423b47158a8e1c522a7c5eb08a2153a464ccc11ccd23167218ec5031239b227cc4c10a71032e06584f890d30214041830d06f5139634584e490a70d741cc431b810e021422041e9830e07a205bc0b9016e0c8432b426584ca0c6a28ec51d1805213e8c186629027105c43648018c7632ba3cfc6df0e8f17ec2c847058a8e15144bf4681810a021c3b344fb883a34fa266c58d045228e2068cc6d01a212021e7c5470a6107ce34e91008243122c1ef406f82720d3a035c06f00d635fa037c8530d361a04427806f11d101ae87d806b079e0b9c0ef81f30d361a7c0908b6f161e0efc3ce879f0eee208459e4121a1f601ac1e782e703be07cc34e869b099e04842888bab163e0efc3ce845f8fd20afe43786750b4d048642990fb00d603840a689732206140434d8ba5118a237415f81ef10d21d1a035c81300d607cc09084cd057e1a7434d8bab0cfe37e447b8bb0857f133c4b9885303e61a742888e5d19e618245d041218d3a19fc34d869f16de2dac2c8863b11ee2db2035c81321f605344b988c922061a7c60b8035131e01ac38290eb057e117c0908b70857f232401a898f00d61c14875910310a643ec6d78cab01ce13ec7fb8dca824343ec34d84cf0206328409082bf063e20046c7498f81a63592409d0fb029a232488181f30d36308c65a8d6f006a039c069881292e7214c433481380d61c1487582bf0242367418f8801878e0d7a3a3c67b0d061a6c3a383cf10262002464c8530d361a7c222891490cf1a6c34f891490a7140487d81ff109e07cc5be88c9099e144c082886719e625cc42990f5131d232687d81ff16fa1404427820703ee07cc34e867f0d3e2dac46485910c762db42b88299018e12b425a83dea20b1a9c8988d44a20743ec09b8d7e8eb3013c3ac841ea1f743ec082910316fa144c2888973024a2312881c1010d3a22d43fc5101855a08ba87fc5a721fb19d418b50fb8d3e2dc23fcc22f1a351c0638087f8a1f31a740208233042e08bc372874105920ada099c6e508ca04cc3a082b6a1eb18245404ffd8c7e1642679c57d0d461aec40f87e90b4d0236893808c973f025415d49af99e615946e548df8d3a1a6c46f89ae857f070c15f48678d3a219a124c67f049114ce31d853296fb1a6c34f8b6f020a264a41bc6a7106d28264d3810516f91c5e34e869f0e2d238e0618ffc91bf1a7434f897f0a22268a434c65b096611da433c10513190b6616c865a83e717ac280869b21ea237c4338a0910d20414288892703e6281246fc69b11be2ed20f9cb6903e5237e2f585010d3a14442fd8b9f11c6237c540c663150215e287ac69b0d3e43d45b750f7820a24aa87ac69d0d3e2dac2fd89f496d3081c2bc48c58d3e262c0828b68909f1a7c4628105109d36d627884ef1b6943c63598354a1df163c24050098d564022876cba30d8e1972874d17904c543962a4904aa1c71a7c7f243ef87de2b62870c0f3005d437e13e837aa1bb105c21742d9896a0b62868c4b5095a1f223c2c1d50f0942e611f90d0804300b4013802100360e0c5a14f4781d20f8c0024ec98b1e3d1a71fd0b91d9238fa86cc64b0f91433e37281aaa173062c71f4f2d9ec616fc796428f85be0a3a84bc6ab047e42e2722c01d00e938fe72281851c7d3b260c48ec89d830104760500581d6047a3ecd0050fb142561c381aca0ef077c7fa436986160da27fac51b0af138f603e807b1c7935ee6bd88929f2f010481282329d5f3e5c7ca49a592a224ac11f89a485b7161c3018482843b087416d825087d312ac1f4800c9d4312a42b340138662333402a80129cf32e1c28d8bd097470b8c12b45919746199c2c84ba39cf21aea176c1050a922e8a036c0d305da01b257dc54d15f51bfe37f891699fb09341164ccd865a0cc40e1811e98c31b6439f47e38fc6170a482c58f0bc123de6dc864d07bd23ae0fa83a307ad23561ab81fd07ad22e62a18530916315fc2de85a48f1f0e1463042878f1e14e2112c28b050e08941ef43c387861b9a44cc5890901217686c879c817702ec86788eb0a02241400088bf0a3e235484b89170a8a4372419c7771a890e462c7882c817f102c23840bb800202ec45c805d00b622fc0ab81df072223ac482850b122e) (q (ReplayFast.packedGroup 6 0x1c6628484c10a9a1c62096c311025944961c489baa247147c6015121993e1c6a826ccc5209a3b1a3cdc38f0f363b1a154c2a9056210ec2488440a23b055c03a80df1eb9446e3538d6a9abb25d42a18b4a90bb339432f472f8a221c6a37cc0dd03950da635185f50d750d4e4d48511130d06fe6ae89b0823f21741dd40eb8d4e0e3c185835306321dd432287770f0244fc414879d16260da48c883bb07720b040df80eb01aa047c37c872ea0d741ac1d75119820a2dda7eac25318da0b5415a4ed18056007408c401fa00a0c7200ac015003e016c7684ecf82ce3f548c347459d9e1d12143c28706d1251e4a3810514e940164b1810515c91cae02785b10e553b4608c815a9d9f43cc8024e9b9d3625ba07fc0ff04813b1e1c783689d370e3c4ad4df3860a402a377ced11d8e3b3c74d86ef1be5445e4af810515c138365c38e0d136103e607c8bf8a227043408a802e819b06d4066416b8a8a05aa101c63d040505c636d81708047166401148318a9220c2860c51f218134fe33f8d3e872f0d6c1cb51118db22e320b7d0d302dd2f0e36c8bc280230be40084b698a4a2da2475c35711d538f603c8e3c86f30e0c1bc500b8c76402a7afc6a51ebd05c637181709ae3044c6b8510f8c7e0a6a0e8c38503a118861878620a0bf15247194a158bf228526bec0911af907a6025905e819b03340f45005837a40127cfc1f507ad127e344849e92db3e7c4b6844f088e38827cfcfa91f3e11547114d3f8d0e1a543468d3ea217045c087824085c30b8412b51098226002c556c51f15593f9e7f3900c99ff33fc344880ea20f184420690250d0e377a881c5fd0d5a10ac2be823f0b8d42e635590b8a203183443850fb84a6319c2c68482a1eb181c1ae8ce6a04f409c48b50eb85f2476c0e850e58d5e30b469d8d4f05c61c2a3d8c42b0f61321e1c38c86a18304542098430a01309341134d178a32338c3b7cd170ede110a7fbc401085d3eae2be90089e9315f42f785c29e7f17dc11f8f3e908b0e144224ec5820a4302736c41f0092125a721cb19020a25ba147c2bb056a0e041474e418b12002c71fc40d15a90b6616c86629c5b0a141134df19e92302a6cfc6a7231d1d7636b830b0eb91bd680685210de9361e29785530b7a19146c34d8f8c7e1fa43bb8d87a1fa16926c1c50b122d1ebe5b28b570a162d220d4c1b103520e0c3d74d79a066307a6b7c1db0c3113d62be86a909e92e8e2e78ba29a97103421f47b18d521f142db87b0993712b464d43ed87da404263dc54918f5321e1ab8c869a8f0e3c586408b80a6022a336c52d0cda168a380d0b90e02402211ac2351c820dd26a0c0f102f534fe1f6832a9a7b27cc2fd8b5c8ad315a43ed85369a6b110424882b89a5f33b418e4d21805200641184c01a03a30047644d1585020e0415c4b258c1a2c9402787a8872f14a435883968723192c1c847718c9e1dc2685c419085933ee3258e8a99db331c2d34ce5856a0aec1c08d9f092d334624d849719370f8c56c47c1840e1f02649cd4706e9310e04384ad1885323e1bf83d299171a2434b834e97e7427c24049b3870e26ca422c2f907a1017e02f8bf289b71524082884509b531ae14b80a9062d31a6222800a88070a1420187a898af17ec5024c4999d2002a417c82f17a130f61408440986b00bc7e485a898573f8417f4c21a3063f848d14c1f870e0f5260dc48b0f910946058825097e708545f94c118b62126a2e9c4650ba630841944c098b1210ea2edc5d70bb50676175849681f70c4407d819c9803163c31885e097fb174c1294bf983ae04aa1a2c05f068a1a641f380fb1f92131a5f9c3e718552c5e259865a87df12b41f7496d9f46112c71548df813e126a433ce3f19a120fe5998afd071e2b2a3ebcac916620e3c57c4713947e28cc1c78a3c8d2329bc5318511149d04d61c08d3e82672c5c082896c8197032c099813517f21a440a18151026e2fbc60d8bf300d613c42778c11183e01843894691819604d460442718c2a196a09ac1330d360be4138835f19ca04d40a7883e826b0be434d827106be04cc672813519361a44634805b00d613c42778d791b0e1c4e0e7871284e31a4402d81330cf61a0c3eb814d02a604ec62b8cf7191609c403584f109de0d546768cfb03b61c4a3ebc13319ca1f5c0a78d828faf1a44634813319ca016c03581350266339433d868319360d3c27884ef039a35e46c38713896231aa348c133028e0504672413385f21a6c099831f06be35fa099c0cb182e363c09944a18aea14aa099c1df0af212845fe81331b06219c03884631a1512860658c170266077c6e38271828e0be434d835f067a1a6c34f8579122a01c42318d1504e20846259821088c71a740b142119be21774016800c8267032c33d86830d360be414881331802084469e8d2f06be051c09d835518be324c03587d709e213bc61a8d351a821d04152827188ca196a108c1531a5d04ce5fe8133025e04ec63481df02660be4097813d0af204ec06582f31b06077c37282e70522342c8d1829f036230f46a580cd03161d0c01c827111be1c4c8aa84a1042217c43488d6082672ff4099829108c6051c6bf4bfd8196305a231cc4918f21f5c6554133826635bc6bf86830cf61a6c17c835f06aa0bec06582ad00c202045fe8c8f0e82118c0a38d1f18b6196c03584ef0efe) (ReplayFast.packedGroup 6 0x36347274d518a863b3a647c39d191d26de2a489b689ff1acc25b86930d2e17941aa8421023613fa6a3c5490a8226621a8c31106a1301e3698be293df1c142a489a293670e04603479b91763554472804f1ac9063e0c7829c8e070e7c5a1405d95361a9c02e8d47121e2d744bd87031a522d5c2a390550d3e18ec31f8b6318522912381c97b0d4e2d0438189150d7a1e6c40f47af897627ba381cb5d0e062d044bd86a70f36207c81386b88f371ddc86b405d9a8e0c2c02e8a9b15ba1e6c3d789b28f372c344bd8d510a0240fc3cd5055a04e463a3cdc79b02ce2d326a8cb0d20ee354281fc1df0af1017602e8d6392162d0202ecd4700b926ce4bd8b0d1ac62d5a02eca9b121e2b745ae8b4112f6152402e8b488b3b08142ce89b3181a076c2ba50338d1e41c2813c5fb13e53fce48a8efe916318ec4584d479536351c79887af1dfd351e54d8d4716813fb604e81ac9a8f2d242838efe9a5308247fa4d01843a34023e4c205183d0c2e1858a870616351c56844ab8caa34a425587c886172b741c78a9a851b0c2c3e4422384460a327efc0f706a93f3617e865e9f930e148384061a1c601827e3c547231d018634f80608b3f142c2cf45e78bce1b9a5acc5f516b11f363e6853a80c30e0c030462b87ea04047e645b98fce16e43154fbd9032110a7cbc0b11fe530d64398c349f230e2404e90929f0f1a4c34b912c9eb3074c7f64f318a362d3a78cc6a5231d18e6663912a8ba71bc417487f10c72174a000c0011f21020e000808281ff000407f41e9800207a2788c00122250cee000833a9d8b000488542d980020b62201c0010805310e0008c429a0f00046834241800209026bcc0011af11dc60008770986b000461a4ebd8002429a420c0011081238e00088e2968700045a14a8180022a021bcc00106f107ee00081fa873f00041cf4eb780023f1a421c0011085389e0008e26862b000418a495d8002257241dc00110751fce00087f28eff00043bf4eb5800240ca063c001018d00be000802e903300047e4475d87063f9457780228b3f1534813459b8c4a2cf2185c2eb0bd1017635284b90616167c02e859b0b42337a2cfc6a50972206435c881f0f761d742cf90209ccf0ee413482e7082938261c3873e9c0f15f41818f5920f136ee8bb8cc70de1355e2938b4e8e07140438144998712027424c81af08f63af268ecd1d013d179e2b88579140603642f38a6b1a3b00748004c618b1e41525eec38718c129067fe8a4093df1d742cf8062923b17ec2f689ee921f1b545a6490b8a0e2d22480c699016b000405a48dd8daa3f7a45fc0010102399c0178fc90b6b101421742b98002027415c88bb05e60bec45a81af0106355424584ad117e2ce42da48bf805209f44804875849a40fa41ecf751e6217047c3459d870e447a000c001107902ee0828d668003000405d406195de0b2a02dc44b1de50006000801584120492000c00117ba20f2000c875002a00041ad859d123a20f4030805b08e20fd445f8369103e1fa4895890a8b3b167448748bfa15e20f22cec83d00c2016c30488dd01750006000859d117d328e7c78eb695ff142c81348618606446a37fc57d1a5d167600a806100b60d7c2948860817f141c37f854915fd01762ce8c74802b02ec02d805d107a14940ae81ff002a20f4030805b017d2f7629280ba96b72d6c7884b5f8d5e0e525adc5c11e312bfe283902094373e3c75a4a17850a40524f8c9f1142e2f742fe8b5e942f17dc2f88b5a93e327c450b85ef1435232671790c71f59231670386149117105c6ab466f8cde0c64338867715fd1d262be85fd22a1174e2f88fbc894303740a78ba10869118e2c682150905058e0b188c88313118c0c481871ce1118e71b81851c8d020e0418d1c82c723140c581851c75033e72c80cf1ea103f6020821502c601d405880b318a203f42e987491f2d09462248fa881fb058c02080750162314410a82511d3203f21a2cec5020a328a07ec05b00820854231816304a201d405580b118a244342eb82c90166222c11985cf1f2e36ec3598345045a1be43a08407108600bc87090a701fa12848738e088943056405084a09c1334b47044dbb881236ea704d1371c114436020816300ea02c4628821504a2456c020816300ea02c4628821522193bbe0db81c31ddd457e1c083749b7b1a946de51598a2e10d27c8cfc908593e3e7c884f709de3e3a7c8cf9109e23e6a0b1c16322b208547cb82150159058e3078162962313045884f97808208cc2c38f9681ff1a4c07f40ad815a427c330515d8a0e1444502515b842a0f2c1195159842a01042068232a2af010411941638082058a8aac579039e15c27fcc4df1ff11bce3798578a2a7116c64a843aa2a316f42d3482d987a12bc416514f808e08ca8a6c6d71605452e2cb827f090145261c08281056d3aee2a48eba9927324c1be5147952a2afc2158aae9d373a6c4b1512b8afa44aa8a2c54d1691450e1bf8374a2831534260848f15f613f40b081df02360772128c25100e9438602d803f21c1274e25a865e8677210c19d49c79396274c28889c6a27b198c24b80db14d53ace140889897c313b42778eb294d7125c053849294cb29ac532863d17c144e68bb8de38be2378a89bc8cd0c0244be1558662a25b0fb42f4512b8be2169a894d0dd0d2628e2893c161023d)))) (q (q (ReplayFast.packedGroup 6 0x3aec4a946cd8d9a2732485c6d31bca301a3e0c04d20822a8a200c04d158e17ec4e842218442100469e47578a8e15b22a7c54f0eae388a37cce1508a23dca110c2210f822d042ff86f884430884289890a844301343f085ff04411f860268eff13a91f06026875d9dfe2aaa399c5490a8a24aa37cc50d13e91bde2a48fa08b374234082859b0ef9179620b843e8bbb101c812425398da094a2edc047009606c22ebc1fb036110262c38d3b07c23c2a05ec409017915de20b90248acf407423744738da6287a129c25305aa0aca20ed15d0f8102f62c3841d0751013602685eb01d201342f580bd0cb63cf4331847305fe33a469384ff8b1238fa239c5eb009a11cc05e44e5896a20d2269c3cd0ae902f602685eb01d202f2188c1f702a903a634e865b0cc603a418884af186e206c1558aee86230be424b907b0f2903a633182f90cb61a7468c88cd0ca244dc20386e7062203a205ec04d0d6e002c05e88cd0bd6196c331913d0c9619448c187e0830f398c76f81871df90e8e6368bf282530d5c1d181290695093e3598653049e1782255cb7f0a162dc223ac09f23063152239ce3f0d0e1a34349840d0f52352c674869d216e196c61b8ec1096634e2234cd9d0cb5086634a8218886f105c5ff90dc882710fc203895c84330864241415b82b61be40ac440199ba17ac1dcce83082e222c812834d8b1a3c4205ecc4f01790d1e05980c304190c4636d8adb20d6198c24b82ad0f2d089636d875c843f14946c6404d809a07d60fa821e83230e1c0c8421f943217d45ef41f58bda17ec50e4173942a247450a8b5913d901c611283f2809b01c42f5804d07460d1a026c5eb00e21e2485b8663190e0bf402682090cb615d425a817319a10136359807106ae17ac026866305fa0bd464386b719ba0c448d680c703ea04a41e98b0b069e0d2c37186e5043e0d3476890e11ba10d3609486b7185d0c46038804d235a0d5c66e85eb0cc63ad40fa8b1502520d2c2ee86b3069e0c3c18883d30dca1b8c5858c87069a3b4464a90e108e50d362f58071235a0d5c66e86631d6a07d409490b7190e11a46cd8154848343dc4fc404d80e20d5c12080af074607d409483d3162a0d2c6458b0b0dc617741a68115077201d402643b98a3e0ee21a6c15502b210b428f8ba0868f460466e85eb1d6a198a120ccdd00e217ac33191811d6908465a28b5283bb194475a404d8bd6196c328866305fa07741d190b719ba013424d909b006241ca026c69f0d66013426f84051e8e210c3d585db0699077666e85eb1d6a3bb406341739a3a44f20b7c63b1381049e0578cf481ff0e1487540719a7a3374209807103b607747454071882634f40b9851f19ba17ac7458071049a08441a38337086e11bc0e684011e220562038cd3d02e6104c74586530ca2147c66e85eb02de01c423b85e509ca09040398127021a03fc063416f9a7a05cc35985eb18021baa003c00702dd10de69e817308263a2c3258653075e2ce437544139a7a05cc28f8cdd0bd62c543288413025210dc399846f214210047a3824d0bae0ea2209cd3d02e62c5432886530a3e33742f580c700e6102c23c40718a3e01c42098474886f10dc10890f10d2e4304421443983822f021dcc69f19ba17ac237873308023af21d4c69f10323af20eec651095505ce1d4824f02e6152c69e8cdd162a19440ee83b90bc6431c35e88270baa20bc31a85450acd0ee62929154875305cc69e8cdd0bd610e41d481db077212ae32981dc877305cc1d481db0bd634f421c8cdd0cc20b5c0ee43a98bd634f421c81730a96337432d865303ba07640e790f1062213942108437108601c41dc85e3215e0ea42ea43b98a4a21246848c9502ad07762af8b69018d05ce69e90c70aee1af4414867d02e60e342f58e57077105ce69e8cfb1a7a05cc3288e8a82e734f427f81730eda134c127857719ba0774063876d218e1af44138635103a1f1440f87cf0f7642bc2ea882f167a450488c89a083bb431c2bb86bd103e1eec2f580731d16084485784730baa0fd48104173a35a12ac2698d3d218e15dc27f86bd103e1eec1278cdd03f61bdc063812903ba05cc85785d5184a2cf462b81011f21315e2f588908def024c837849707fe2b62255c4d3049a093c69e85eb09561bdc3c4c64b0cb51bde86385770d7a207c3dd8b3909260fd437b90ae895713fc3598cdd0bd61db473087890956192c0bc80c71afa0de23c4cb391aaa0b2a27fc5eb09fd15de2f585e309ff46042bb44d39a7a431c35985eb120a10e42bb85e309fe3f0c35e881f0eee1eec85785d5105e12e42a2878909a616848bb8af889ff34f42f584390aee178c27f838d215e438c48b88290cfa3b3a37bd0210bab28042fd8b8689ff17ac359830d0db634f421c85770bc6431c37b83551db204ec35e8477162a20743e28dc70baa13fc85745e38bc61f042fd8e128f8327d428589f887730ee487145e39cba141c2888c568aef33742f585250f82196c2bb85e2874b0e941d380c6a1c727a42fd8b30a18f1a94857cbad0bf6282a853c24d20f34154221842f080a3c4282ac4c310323c4420c8434a07f1a4c7628442a04f0acc8a782b69a7b34f42ff902681ff074c07f50278bf22862767ce570771363666e85eb1501178e32980c68873194421c85e2986b044c61a459f8a7e167a6b2c30d073a) (ReplayFast.packedGroup 6 0x133404f80b315b240a2379c9870a862dda243c571092645548664437886a1c94379915507590ffe494854112490f263f487fd19f23fec1e442f79a8e2dcc2a1897e831f1b7c59a82e9031d056e50185708237046c53e8acc8237046c17b8a7d114e36f40b78a7d0da60bdc08d82a70c7a056c49a8a27136e28a20adca7d05ee046c0b786bb103e1eec3bb881d02b61a7435b883906be03a455583ff129a423453b43ff8c1e1a7441c850709722cf4810894707ea126c3a0800f0e9a10ec2bd90be8237046c516815a85ef1adc08d851b05ee056e0ad816f1b7a27c2153d18f10c61a9433583ff163e2a720adca7d1591046e0ad811b14fa1adc21b82a70dee1e6c0b2443782b6046c53e816f0d7e207c3bb84370dee121c16587af0a8a21b23d7d17714e9121e37b86b713d910de0b78a7d0d7e207c3bb84870f5e10dc2a3853f129d265e4b988131472043408a88408f5f0b2c3d7853f10db45dc53d47afa2ee29e2243c973082e207c3bb84cd1dce21b20adc11b14fa05bc0ad44258e8e271a153c2a7084a10de4a88543156d109629f8547129e0a9e8038a9282b71b7c0ad89f1132d056e35285911561046e21b87af14fa1b4c0b786b70f821afc431881f103a1eec0ad811b15422abc4db8a9f12a1056e31e8a7d086e1f043d78a27145226dc25c90210d4a24d41fa82cb1a32288c5178581217d046e551811b153a417c4a6411b95461f0435f881d0f8a207c3e787bb0d6e1a9455589b7090e12e4810810107ea34641af89550b02348c85f8301128e0a9c29589491e2a10ac0ad811b08490a9e81083f5138a0a9c4a7443794fa1ebc51285011526183c21b4a2594fa1ebc4b984170da605bc431863d144a2c2c5154a2582de29f435f88270c6a1b4c3d788630c7a1adc5888a25221225f449a4b1182de25cc20b8b0b899a2fc4436cb0b10d91ebe53e86d302de2c443d78abd0c763f6c8c747af8a161ebc31d8ab0962329f4369816f10c618ec56447af8da614b44108dbd0d7519b635d881f10421fa433646738f761eba26cc67309b12c3e4098417099a2c2e1158000958f1c6c031810109312ae65c3850717590a9e2d98fbf02c211ec1bd82a70929268e5db854313450bde53f8f31082e0d7c17b843493032124005497192e225f60f1856c92e325f44c0842b12e12a8e35b8a9f80161e6e71f89c50b1a344c4f6822c8bc71d043db82ba85ef0bdc24d4171813a1e6c47281710bc528c60898a309493044c1c08e2514923c4241bc38f1d8e061441b4a7f92e6133482a90dc94fb05bc88243e987d211c22c2cb1b0b09297635389f094970e0452445a38da615fc2d18ded09d10f3e36983ce85ef426c0d0913305ed2926189827d202a04d46a04a2d909228b2518c1ff116928b635b800a942b1a9c6f086b893f3262c2a18b9293e318ec2bf8fd693df08a421d49ed9b9e002a4e2c60f1a95270608b810f108101b612d806c937f096c7a648758a8e218a1e7c63d079d0fae19583eb085d018636d806080bb1adc02e42b987120ae20b9c17313e117762c9887487cb0f947fc40b9816602e21a1c58b0bb903e61a180f88b53130c2d4403da22a006415e86e30db600f401f909286db15141b647018d561c02045c0d3011515a629f85688807180c87242d585aa43ea042c085080526f636b8cba91c718fc80740b98172238a4d6cfeb1685266666e8a80928325046b1495d9362150c5e049418a1a144c5b8493f92c6150c578492192fa150c5b3491d8a7e151c4cc48a7914e15242a0894e914f2a7c2a1894a8b0b2c44587449987ea12622c1c1db181908860ae822117f10ff62c2858307f90ffe4a58507129908860af80ef02b905be0b782210bd6147c2b3406d858201b20dfc51f0886147c7fb8f1082df08840df816f11ca0ffc6e78d55105e01342f590b70756247435b835f1aee35d47f2482fa0022ce20f8c51103e112ae2558511114d06fe0b785eb01d206fa2f1c0cb0dcd175641d829f026906fe110821f0bc606fc17685d488033974709416f82de100411085eb1a96344c7f88e3e82df05bc0fa440182de08842f58663186e196c0fa84af080111d602384748803352c2069183092905be0b78401200e0882200c22119d208840b78849080220bc2a285d488031004110884902dd1f0656185111555080605880af016608041d98d78880305bc165822119d23a2c32084010d4e20bc2ea85111bc21af2200cfc3009a10043e08921192e2b2237bc6f71542151c4a54921924228b431d8a30924318f431f8ac6923b01343eb85fb21c624741c789d4901b18f45f147c18f821004136880c923b27842fd8af8921730e44a047c1809a27142fd8a7c8e070dfc38147059496292431e8b828d9b1b4c4dc416f844233a40b782210d9a17ec3e0890b0bd6159c6c6870513de2de23e0c04d12a6150c55c46cd8d9a08843e0890b8a023bfa3e0c5eb1b1a159c399c733198227e2366c221009a17ac49085490a8e1f044e585170acd05be11086cd12162034353816f0bf624fc48e850114fe382c08091231491247611085eb1b1a159c52e8e33149105be0b789be921708842f5863d0c7e10044d68eff0a0236342b38bcd1c662e0a406c04d145a17ec4de46cd844217ac485852d206a203428085671a8a100436687c08acf102c2b386ea8d9b1b4c02686cd0bf6)) (q (ReplayFast.packedGroup 6 0x2ce2219c02d08650a9e3488378843f44cc1f441bf9f26170479c41b78a3e41540df411f836e046c10f864b162a047a10fc11f0bf617b415389cf043e2f5477f850b175d0a9e08f85ed0bf22d8208fc4d1054e047c0db811b04931a7c1c08aee823f06dc12486730dee1c0c88281e315762a142cf81671942047a381d10512b51bde5948a8f12de2b5c0b385b319421c32339cac3152626a457a8bbd02ce1c32327cd1501da026c18a4249854e10dc26881b702360ec412486b70b3201741388641220a2ad4565857d1ebd0a9e0db811b09a20ec47f781b70236134412491050d763e9445382a71556207c32785071569193e453864e87631b643258ec90cbe032c15086e684930e04140883904921a0c1d8462b8c2a198a2b6c281076113460db867309a21aec41386350c563ff45318945147e28cc0f1854710c204048918bff0ad918ae339862a8d230a144d646738d4e3152268c1b7023618ac26886bb1ffa207c40e8a3314d2296c3bb8cc5060615f436a8101184213a2268c64b0b1e436432f829909a118ae35d881f0eee3ff45278ec3128913462458797207a29b2212c96b149d06de0db83ff82de17ec2fc859913e60d4e67d81f483d71aec40f86b71f4a463c4b58a4f0d2228cc51e867314b5068620587250a2e332c8ac857907de068424a41b783d61a7c0db8c61107218ec369862b127e0d4c35387350a86256a1a9c57f18861aea0f5c1b703d60d4c2bf863b0da60ffc3538dbf0e66367a1ffc63b0da61adc55083ff12950d4e2bf863b06a61a9c7eb43538afe18ec36986f717e225442888efa83d707ac0db8801155507ae0db81eb14ba256a0f5c1eb06a50f2632083c887ff109443a4353914e315a0f5c6a70c761b4c6cf88fd09a22e6a0dbcc61036e0d4c4dc88ad0d3e2c0480981eb02ce2f1a1a9c1b70d3e30a463041b798c206dc8828acc83f31e7c1ff41b7991a0be40fc81b71f4a1db438186a706a6367a381c95b0f82236455543538eda1aec40f87770e06193c3e090d706a5193e46c864e8e071ddc83a464f92c6261c4ad8673134107e614091490b2a309c04d87030c9a197a0dbcc8d070a2bbc40a86830cfe07e4327893d0f1e06dc2ba4c61a20a315262bcaab189e005454d4c559ffa28ca52cc2090f1d10de2058436927b0a0440b882d184e0e7a49dc93b0a7e150c49e493b94b2151c49d420b87f22da20fcc1f9041510de28b84368ccb190453b45938626164a315c8630cca18ac3384c21896e41b2076c8171eae03b24d9c58f1d7919b61c689b28ccb19b43338665193119c664086650ce235aa53bc5f11f55164e2cb8e2c848f164c12348bf8d3e2bba2cac59514ed16d626185b48baf3fa42eb47cd8a861f32022c045117d0aa62c482a88e331b5438c459b8a92166a250c141094107ce0f98c2086cf09b41b34c4f8a262362621cb9b103e20741fa90ba98831a7c6144893998e224a60fc147086922be0fe8c1e86a31a1c1a88840842322bc108455185d2154261cc4b9217d30be26090be83cf079c6fe49c18d262704216428b982a393c636828a97ff3f4c5ff8b56822f006408b909281e703cc8a9428b81ee0d2a123c30f2011088e35981ed0516091c11180c51f0d274e4e9855e972f1a745cb848298030d5c6704bff8a1a2e9a233c4670af12fce11f8b8a91b3041465388d90d712fc60828c80979b041481690d6976f037c5d080750a36045421a420b84161dc25c9c6d713c12e261c082811a692e16650830b085620fa5c1c1f7040e1dc25bdcc43092d2de67ef8d2c96e712e449342d385a6471a5b4c51300c5240636c8900851b163c1464b678916031a2dcc5b91ac12d66304866096a709a423d876693ef0bcc32f47378e6e2e124f6cd9316f5118e12a89ed08c50ffe1ff85430a9227da5a2c42b1e7d268e2f587a902dd247648e89a296870a045974b3fa09e2d921f3c3e70875211e5b78b8908562cfa1f3c3e7108d2cf60cf809e96731dc42404b1b9766141c5c746f38de6152458d4a47967215242a18a4687d30fa42494b399272150449d4b2fa02a2c446a0405b9bf6016c7784b1f8816126a58dc54113410ec61ba83b116230dd40e990148e632fdc39883de84b3031412c4b0b9882196a4c2c50513092ade2a0854913112a760628d6c95272bd4597838f158528be5178bd494fb1b545bb425184a2364453e8fa684a33ed41288fa294fb111c7d64a7b887a34ac5fb80c500e129e68d98bc094ef12342204569898215a2517cbc50a9a2eba515cbdb179215345da49b79e8e126a0dbc1db076506d67568f65064e3cba0bec9b71e8105b60da81b702da42940be4459945e28ac22c84531c4127965fb8d2b13c929d6743844b1d1128be5158fa708aa38ba516c02b083d28ae7d18e2b08ae3ed2514c64b21b234047644a258c963182511c58d087524a64948f7c93e3192c14649ed843a2e8c44c49c7a116319c1e849b79c0a115479d494f9d92226430a43f389020fcc04380b4929b3c0c700825b1e1901a6160806885e311542278f6c80d3034c12d82f1230a01a24a3c8c91ed23ac41938f32844308841e947a7853e1e9a464cb4d228a2d5a2a7c54f11911be637c8f80926b3dcc6a48e14925338542278f7290db180c67347fd818a44ea3d7c3f9200636523cdcf710d7513364098973082e3d6c24d80470002) (q (ReplayFast.packedGroup 6 0x104e13488e287e333c437842b9809a3ff20f7c10109ad06be3589066832333a402741818a0a223a0bbc48b092d0296003869d0f2a125a003c68d1a9a042c0bb834309064094206884f0dc6001c03a8c230162029415b40078db23f44002800721ce003a0bbc177030216c46a141818dc61a3421d840d0bc600c20bbc68d0dc605dc21d82b30f6e00c20b6c16d030105de608868d006238fc3a0410b8d3a0e2404e810b116a3fb407890571fca246c3b280c3136d042e829809d071207bc472849719ba101c08581af0572088c0bb8191095e39a454f410b91ca101c66e810b0786104a115c22b0787183454f4379813a0742115cc8d07122e5c1a18389082608ac45a80f11fd908ae11582f9082908ae04e834304561c1c829829f06f20b7c85a43798d3a02941f883c306f11d6e8468775208644fc3fb8b5310210e3e1c7893d0202461c3ba8777227e1e74733875a927b02741c488b5035e077c8934873909205c2392c00b0c1e1c9226cc62509b1176e34e812881ff08141c381d10bb603fa168cf9505a2386a12dcf411eba096c71545cf8b9e0b8c628481992b20414554480d9312286a3ccc07d0f310b767798dfb089e3be2168c44f1f19071e16884a905ba071a145c39d190e0e741ab828a8e1b1b641bf8cb8845b176c116470b901a299a310c01d00621b6c3a08075016642444db43a98752110a037c6b106b201bc83045e98b122e24604447f8b0e180c3578f0b0e16031417190111859107611f83ff9a8a0ba4874421b8eee3ae2054c2e90151080e1bf828105f20044813821b062624f2054c203015245da1d4c4c50d2610d420c812085fb03742ec428da2ee2b72118c6bb0d462d82111c22b045200ba0d3c31506f905a661f865c812f3d5479a825b1c3900ae1ff809700661acc015403380ba046a015c02b0d2615ec66e903f1d8a10b41fa85010066169a015c22310e6025c2cc8cdd01320a3417e81a702d200ac30480051aaa422411881b2834f3374111887301321a7c75e84050b52126c0d386e6805733744398599051a0bf401581690b9e197c3718ddd09221edc6b8800e82d305a40a98d8a805740742cc828d19ba17a43288ad9005630d2146c69f005a1884126828d15b2407432885e8851b00146aa90ab0519088e04b869f0b321a3c34b8db119ba026440c824d07261bac1114393858e0e4a111cdb119ba2064347869f1aaa415c111828d845e091a04bc0970d3e0e0c57740978132163c18d864b21b23b2424683a9012e11fc20e86090519107634f88730839025e2c786d92296025a1d4d0d9091a163c325831b0db21c342ee80978712025c1d4428d8d120a324f7ca7917591bee28586fa93db33ec4e0c601145118e631c917693670bac8428492935b0e042c48eb3050235342ca89ad062a0b942b643c98cc6197c2f583c8931f145c60145c78be215f42e349419282396a4c4cbe1194519ce50c867314010d261a48d2c927f0064516425f9e6e387c12f8f9c920b0cac7ba49018c8a13d246ed13106390f9626e83e508e12356318865684fb09f4123472588222704812418983123b2c0c48c7d1cd50dd66368e6f06e9104e383802f0456104a27dc58d13dd102634984fb1031068628b8725034245543488560869b191c42040718cb201c2094c6d91fc1034630790c5155a3a0c1a6407185ea034403881291d69013e3598d190c022334204804f19f9229e5b58fb890eb18441cb48439a7e421481243a3842a0e8a3edc7db136120ae203841b10851f6e0828b868ad315342b443a189362efc33141ff842a0e820b8c3891e6207fc0b847c1898223722d5cb230b551dc63ed8afa8edb0e74145c28b0d6635923a5c10513fd1cce5268105128517e62fc898e8e1b1acc764847f12091c0e8958dc51b2919ce5058a1d0ce6287a37bca751bd11a46059848b14d519ce2f785c08bf30b6439245ed8c7e37da2e0c4b90a0a1d2a037c30d073a01bc64740e3870e07f407144e5861a205a1efc4e50cbd0a0e59c877105062d9c1ef459f967e2fa22cec185091d13462a3853f0a162622038c48b00e1107636c89b2822f1d0424d402184fa008204bc097022d0e8684f8c670cbd0d4e3d388d4818303040618656813301741a9811f02361b642cc839f013a0e2445d809923b50e7e0658fe486a7318402e8599023617ac3c481f484f7010c20f4099813236020f8c27b0829044e0a8814b1169024e0f889ec80bb047c0fe811302de17e42cc809306a6017217ec5b51d6d08061c381b1212a042c3b24191988e41f20bad0bd07a5044e1008175023e0e1c8388fe3000a044c0c884910859091640c8900840305d4456811f070e05d40898f59076630346e941eb8e8e10720bac11f03fa047c0ba809d212a0be43c78245082905d6100811f0b3a0b2c62a8c250d4e07aa090c17909020a1401740e38222407a049d02f06360e1c0ba83a1024202cc04982fd01c6389c0a381b082430e8418d839f0ee204820bac38715de1a0c457901b05fa05d4268459d823e166411783871a362bba268d02f06361dc40908d788403047c10285990af215d428084d10d7e207c3f487771b1e08040118d6122ee28ea268c78f1ade2052100c2050af240bc2ba8cad070e1adc57782990d0608043c28849014215843b890d104e1080665683870402167441581d51b6e) (ReplayFast.packedGroup 6 0x15b45ea80eb00222c2c0938169016e30945bf819f0d521aac557419f95ea067c585905d0e0e095411583ab03b6094414f8a050bee06fa0edc57b204a32cc1fa878322ee076c85c877d0a022774502429f84a228142fb870084a312e485f877522ed08ae57a819f1396451c2fb83ab1f2502de00880eb016e0d7c2908a7e83b70cbc85c8f8f1409049e57a8169024e067e54a89eb16a242e46598782824f004407580b7033e05a40938a7502a62e84128419f8e42076c619865c82d3004434e8839152502de38382551e5e067c0be86cf07321a2c3438da1204a05a419a80b704562a4c8af829f0cc502de1d58a9d070208d471280b6866b11744214169865a0eac54981690c9a1ce4115c88f17a9067e08d881b0f520cb457a91770c8a20a43be86250d02162411583f51c7e105c3988b7f1fde0eac54983350216067c79686ba866b1d6c59d8344865b1a044d6422b860241741c08281187a20b42ea8491056d03ae00885eb0c1a18041af80eb09f60954797817d02361a048828abf0d461aec40f8777062e26b482e417d97a62b02075c60f0c0218342f583f50b5a16c41b18f2f02fa03ac560823f17d103ae148811b147217a45bf810b15ea269426d859b020a05940758b0482fb05f408589a482fb28444f58a390c05004617c90b70c0205f4008822b0db61b6419a865e845718043068be915821aac508823f06060e3419687830eee15bc11589a68adf0e1486b907116fd004685b860d0c0205f45608be9142208fc2b78011070a1e3c0a68243197105f64c490b70bd6186430286a302fa0e341e18951134a3224589417d8c1e186400882f9108a1e3c4578151029a24ac4d2897502fa265c4a6851316fd05f630789750b6205f230cd0b70c0a183c2f586a3070a001c8388b7f0c06041447e8a948c0b42dc2f59105157d180e6128c4f16fd174611f856e8023139c16280108adf21141708f2e87230e4456b456d8c0e28a4466454b8d5e416a269c3810ad912be303878889031aa42fb8da488ff192438e800a88c70ccc00544038d62203a1e6ce810d8a3a3a1d6c6af1bbd0d2e30183211a32100c22e83e108fe353a19fc3f90e910cce2c490c4862310444d142d988220b6216dc3ad12d90b6630287a885570a2c02e421d843a423c159419f92ee2da44cd4145820a19ba05bc5d50cb902964038482810f0c345bc405f80523f72023c0870af215d466e80470d3a02943068bcf1cd2213c33183431e7a12d436190110cae34ec16d81450fd6439c19981d90c8e3d1c02f40a59302021c2ba80470d3a029446680b70dce1a34003843b19362ab205bc047010e15d405288cd05562ab405b819f1a390b5647685d08557011c05288cd016e021c2ba82af067e197a05bc0870aea011c50140a5810e15d40238a03016e011c15880a4816f021c2ba80470d3a1b9c5018007014b460c5638662810f011c34e80a5016e021c30785b109361c9c373800b000e2b1a0fbc96d02a224d2043c0870cb63cf4331856f014a1a740ec903d040a134c8c181f70935076615580e9800e32e2043c0a50d3a15c416c8663010e385c1e686e70556330a05bc60d01d240940238e690cc607dc0ec80b705b215c20fbd0c9000a12bc7a341d98c1a15bc33180e11cd2029434e873f09a60aac3d140e98c1a029434686870732198c79e873f05563132052c0a50ae2054478940a583ee1864104865f03ee158414984ad014902863548bb480e3162c21d40478d02011c0388b830cbd01c607480470db21a741e68589053240f2023c0470b120a6434e8aef0db201c415781f301b630ac21d841b013d01c6023858905321a7457786810db226fc07482ff06fe1eac56b80a104ae01c416a40e98d3a2bbc2c480e90542196424040a18aea05dc3408589053226fc06381d903b6126c20b80471c7e308c36c869d109e0d2c72089ed0d6a03cc18840478cbe011c58a849719ca18c42c4843b080e106c331860d0c9238fc2ba85790fda1dac47b854b0d3a2bbc34080a10ac217643bf81d5034e118c1c58f9f0296058c4bd44638c8217ac280838b1f3e23ac0a5846303121ec258ac69d15de162402382a90cc61834324843b092229ac4dfc0a10ae91ec64da89bf18a61ae44ca87b11039011e331860d0c9215d434e8aef0b62126c15880470142027a118cb6504622bce40f8777051926fe498897903cd1d6e0b3875a913326fc707416982d2226256bcb750fd90246048849a958f16c4300849b008e2cf2144c21705112ab624b819f14d52aa63728683202923662a488d885130a247ee8c1295431dfc32f4a9f966e2f6c0f189ba951f1ea41654a7986fe424253acf991f1a114470d41e583ca370a536c16f1735298626684170a3604542da8a7f0936027c6e484928df71a9420b89a30df611ec8144a5d8a46363251dc23f1e5d1fae2c390250fd6100a516c6b120b525e64c9842b12f11e6e25d8ac68b8b1a8c3cd85c4810b1814042403f8d9e184c03a8019007e2fe40ac4a29868611fa50dc45d0805262630090b6927b05bc78c491ba152360a471ca11165a2f5c53080a915e5223e7968f6a8e8b28045f98aaa834b0dc40d2408da13a0234394432381aa0c8a066c7450199213e3068e6916fa12d44368c36902328ac04c89ee811f0a440474765990a320c37346498c1e002a26bc6490de1))))) (q (q (q (ReplayFast.packedGroup 6 0x1e43118830883f10c420f816b040a0be42ba8d6f0cbd10c64428431122605ac22c8469808e242222cc07900fa1fec538910e8863176c20f838700f601f4577822f1a0a36b465e83711151107e0b582050f1e05ac3e482e7040a01ec03f807900fa221414b8c6b0ec219dc82188f3208e14f20c0cdab0e7905ae483891f11f200fc290852906ba1a6c03d8079083e1f5431b86790e7a05ac0c088c71062415c42841818a9a13041ae803f0a52148420f87d10dd2140481b891120ca23020b5c41f0fa21ba43de889f1142227425d854d02d60604452886d1221107e03d807f0fee3efc46343d1857202621d9c2b9023d0aee8ec82ba864b00bc18a90de80eb003c843807485e3279c49881e31421008601082ca808710d40218fbc842b08548a742e18cde26a214fc5651e4500fe1ae803e84b340cc221425591263512024c41f00920aea110c5f11be10826192908508b1080e11c8814839b0f4451d403f8d9e183412a8b5f20c207345648a190ba21b3c306822f0d9e183430981cd16ba082412a803f0bd641845648303047e3df413284551e1d07361ca8689041206fc17086cf0c1a184c12a803f0bd62d7c83082f119ae073410182210de21fbc3f886250c8a331454d8ab51b2a0962110ca3304422912101c43113a90736422888d0406073414f83b28863184c4f983030afa282c509871914190bc61ca8689041206fc17086cf0c1a184c01f85eb16be418421882f1085e19ca178d06116be0e5436785eb007e095430981bf0d120824170843104422b3455a85c104b310bc5554221860608fc1108f2f04ca0964178443196c635843f88645198a2a6a104d0610d9e0824309860d08d22d745af843088d309542be83f5007e1b3c2f58d2e8863421449443d7870e405a104c7b705fa08242ec8a7907ad0b167d48d5b1f6d09661958329005a096212ac6cf0c1a0e5434481bf04aa0b8401f8b5f20c20b14148822f15962f7c181863f1a1a412a170c42f18490b165af9061159606fc5af8bd5058a1b3c2f5803f198a1dec2de8d610efa189412a81bf072a1a2c3448b5f05c2172c5348be717160e148068431136a28bc30c8bc51686354457e42e196be2eba162cb5f17bd09560df803f0d9e17ac5af906107ea0954309860d058a08bc1708a531486142478a42e184aa1b3c306822f20c22d7c2f5803f037e0fd416286131aa62d7478a850917510b1655f8bcb14be0c0c6bd4255872a1a145c64183975e2b2c5c589b516c212e42a485051ae500fe5af818304aa00fc136c9b5020a2e2a12ac395020211ba104c7b705fa0f620c1c39502021a2422184d10306082423483950d162d7c3679061140208fc7978ba3058a0b84273825507a2450c00d8029070a40141f98a4f1e0a09b45c744d1807e08241ca81010d12110c4c343d185c21b1c1e84209820a13440df820889a300fc4ca4209820a3df4281803f135106fe10481be844308fc79784e71e2900fe830838703fa405c11083d901be00fa19fc33f0f7d11be344844288d30e5408086850d1241842218aab020a38244ad41f98efe0f520f5c047045d024e04981eb03f214040b7804717662eb424385328423081c7fa41eb83f207ac411893c83d714340f58093042218ec21b819e8423024c0f5843710f907ae58d81eb0422141c81581f90c7624f20f5c1eb157108460f581f902de2ecc55c8b710c7614cc267867083d7011c049c2110126100435b89150a0210346748e3f0c1e11bc2c5846881270844049863b03d508465ff82110a021e1c347840b0b6a1bac8388567163e2b6430483e90f6a36e2108c50103f205bc38e84d122460844388853307ea10d238ec5150a16448c5a444d18a02105c21a432f898a130c111912883f313442808b4f0e3e07e438f84d10a021c74352832f137229b4243c3f5090d0cbe2a18bc70a8605bc286832f03422902197c5010d4a29b41fa843502de1aec40f87e9085e130c40e832f060215fc524879f2176276a38ec71f0a0205bc38e857f0e42150c39a85b514da1aec1fa881f103a10bc21a86971ffa42ec5288a4915cd1c8638f879f124d1c7e268871f0e421c9c530898c8e4f1c842a18a6117291c8655b89208e3f1344286871f14c210dc5ae471f808e0bda38ec9910a862e62380c50d1759134638084d10e023094280816f13f21a942868d5d1806040446e471199b22d72380cbff200e309237cd18715e91b8e304821e8d873b9c266466f8a9a268232ac0af174119262a9871f0c8a43f230ccbc509822eba012c029004a41e449f460b86061c446624605915a105c3d4811a8bdb15f42f645e38d5e182a2cec59d15f5175602686ba8b4715f46a285f119910fc62f882e907e1135e26b8b548b370d64007457b820a136618e8d2f09b21df22b7c6af0d86210c37c456d8b1215da2a7cc050a423094306845d0a5227cc421856d0c1a4094343839902a618342a7456d87ea14044ea8a01163a408222ecd19143615b21f3cc4b0b950ee68908cc4864706e419140a18d4602821b3c973161d08b64b983b883b3195460d419b857a1b8c0cd822d0ef2076411943358d3a0f9a197c63b0b450a7e17289f684a311ac2f1422b8a922f320edc3670ee906fe2938578833f011c5ae416996ca049e5ab897b20be2d0207fc313204d03ae30d817a816f027407f4011a20e) (ReplayFast.packedGroup 6 0x60429085b5120906065068b77184a06020b8ca0d021e2f045e288330fea05c20c0c33f1b2905ae506810f17822f1437887e70b6e05ac55d8171a2062e720b5c10f178218fc5068bc50bee338c5dd8b9d16ee30943d7410f978a2834222860d1d2a43b455d8b9d10862d12078c0f1179214345ce40f1941a14040788abb021e2f045ce8321178a440c41987f4821f2e742848047177903c66718bbd0a122e7206dca0d0992036c0788c251aae1bca06dc4c90b322f2406d87470bf618fc52d809d02d621245de8511021d05ae04e8b4d02e2144c5de810f9a6619dc1b640f1941a03c45a683f9021e2aec74c8bc50e062e72087ca0d0bfa3514400877b178e16f4257912b178903c6078861313422e7425c8849072e416c2948bbd15761abc2818bc50be2375c70340f1973a184c08280f1177a078c46840f1973a12e474685231576121c11540db96ee26845e4811f009a02d639a86bb0436207a04fc529169901fe15d915680fb417418b407b9f1216fc7bb40798202448a03bc63f0de22fa4764864b04d232fa015c5f1181500060b58001103e027c43b8001103e06040b583691222226c3538fcb0d7617ec2ff890d1182011c16c84aa800301e4237800100561ddc0c085b3076a05ac03b89ad023e176a03cc46f00021ddc76b807e800300043bb816b1f8a1752015c24f00021e2c0b5807b00fa00ac03c84590baa19a433580b506d6228a03cc6c90056000406d816b00f20f44078810f12221a8c2ea86bb0bd61812087c6c9000200ac06d816b00f20f447a980f18b6623fc405885681b706040b5804701b603c44888cfb16ba2384286891681e3011c0b580770d461aec2f585f30bf22d7206dc16b023e027e2ea86a511d900ae34f80010f1605ac04f90570ba21e4c0158910813f06040b586b708c501fe0b580990bb501e62d988831016212a000c78b0e7a00042738001066e1e2c39e816b09921f3c3bb807b00fe0c7418b8d45020219d433b866b111210c402685d11fae1b7c2684001866e1ddc2d98001062e19dc1cf86cb00f201f404f80b5052e220205ac7cf0d9601ec03f807900fa14ec36f85430536212a04fc16b0d6e01dc392822e80030cdc0c0839f0d3e1ddc000841918123eec82b87cf0d9601ec03f807900fa02d48878881013e212a05ac07b00fe23c442b809f8a8614ea000c3370302000424684050925000603b8777066e05ac18c839f0f161cf43e787e90302185c03d807f00f221bc33a86770606027c14280b51026000420a83f5009a036c2d38e4d1c7623c431883710a7a39440e38e4a81b701dc0c0809f050a000403d807f06de124476640b580ee0c6404f807703020a14788409f860619d40c080770796036c04f8e3d01e202d40178a39048e105206dc18100ee01ec03f807d1daa110407880b4813f060403b848b0922302420a8247005e043c078809f21360df405880da882b11a40b543cb860619d40b5807710260f2c20a84910002091c234c0991129105603f807d1e0d0f2e03c807d1c91091e0b5804d030201dc01485930b2e091c0908237122219042e2436f83020dbc45f43198d2e0c0418c81010b52342c18a439f8b660cdc414867d0eee060403b82810b2a193c0c083810b660ce4140831d062e04041808a35102e2c441c683bb01d7077c45a80ea86730c740808366866f1e2c36481810b660ed40b58077049e0cdc39e889f0672233c2c4810b135a38fc4268047009a22dc4058602867305ac19b8099009a232c3e7877702d601ec03f83170b2219dc36f853a866f093c3e786c903021b6403d807f00f21fdc2348831050221541cf8414849f093c19b807f00f61f3c3fb86cb0b6601e403e8297852e0ba4435424f8d9616cc03c807d049e21fa19bc07f00f61f3c19c424fa16621920c0c24f030205aa127c91902d605bc12787ff10420cda127c16b0b660ed408d824f0cce19d445e85d4849f05ac2d983b5023618b4488807f00fa18bc320890d02d616cc1da811b0d66161c4668601049e17842ee83cb0c321e9c330462d82d616cc03f807d0d4616042ea862d121a207c31e80470d92221c483810b1016217a30cc16b02de01fc03e901d17fa3d2a0c0c16f030224622d9c8b302d601ec03e85b3055618622d9c90d008e05ac03d88f9120e16cc47646378666024a30ccdad1155176e6a288948ba31cf445244698f9e1e2c03d807f0ba21cf423445d18f161cf444f45cb9c6a20ba2e0c39d182a0dfc3d38da889cf21ec3e787770d9601ec03f807900fa0a6c18b86df0cee134629d88a288df1e2c39e88aa88d31fdc45144598f161cf43bb8d45111110c61b3889e86731fdc440433781261afa0c0cd6117da1fea0b5c18100f601fc03c88f910be05ac23788d682d705ac483818110be23e403d807f00f223b426090770f9905ae0c0885f02d601ec03f807911f222cc0f187cd098223b20c0c91f20b2060445540db80ee031c18f807b00fa38f476987f301ae036c19c83370ddd107e2918613150105ae0b581bf02d611a420f89130ff62014401867908b2221439e84311152234c36d8fc8883f107c442816b00f201f4268837f11521cf43c680a3221e11a2268c41f110a2bbc03c807d0d3e1a74469890908621da4887441f883e3104469885900f601fc03c88f308df1fdc3ea8637106110c620f885900f6)) (q (ReplayFast.packedGroup 6 0x94418a80830212292c8a980f5168e03bc1ba837701820cec16f815c81830ddc08d835f17f62a745f48f2f01821eb45ad4109808e0af408580810702057c64e841b080e0c5404182510c1e183408480f705be055a084c047057a042c040838102be327420d8407062a020c128860f0c1a0dec1bb832504f207bc1af810902a907be16f90ac81070e047cb8347010608341a483a706ed057e17d8b9e81031804040828f144607bc13b87b70c1e0a3c0168601065618340408997008e0b7c51181ef04ee0af432c858d0052009c085849722a60a84061834702ae057c118833d02550a8648a82e707ea309441d909903be0a845f48c531c322cca150ce8f0142390c1df8e190f3a2d945da9023172109de15a82770cbe1cb424b428f8102126c3068081132e183c02382df0c023f54203908503de0a3c24b8231922a400479382c5145d07be307860d19aa217432c82a1129d02063078601010210ec69f8997010213ec3078741000e1834300804703de0b7c07dc96d13e6245407d41ef8d3a1e5207dc94d213e197a040c60f05520bbc3a080950102042c003860d0c0217ac15e804707ea20ac2d6841701d20abc32f82df210a245406089d320d6083416881ef1efa1a741a080fb066907be48a82311eba0b741db8157163216140f78b3685a33e6c16888c88553001c34e82a90dcd0bbe3078741000e1a743ca860106c6183415e80470c1e0b7c08d9129122a253451042df932e14aa0becbe902fa08fc54681e312b10a3e32c828e857b0e1407441d18e820742153c2df1b72235213ec60d0cc508a61ad8bbb1a1a309405f42239a8a306459a41c18daa1e920c1c26d030506f61c182a68323149c1904171808e153c4e4411d83720b0c191855d03810396023854f13e9036e1648c23087d02f606d896c811702f436d869d0b0e1acc186869901160644434811d0811022e674804f044602f42c386b319d21adc023852b0016049c04580e4823b08a413e40e5932a0bb45b8408b8aae309436d810b01161a741868699096e0d84078881d0f8a207c3e7804d063e1a940b882bd09fa3e1474b853901ce06f40b083571a620474721838d0e52344486a80e4857b153430182e0844733a435b822319d2024c3408501017a1b6c34e85870d660c3434c832f009d088e0238914817b02f4674810b009d02f605e801f81e2207c3bb9177003d02f6674804f12e6161c51c822905de03c440f8777009a102405e86d9057a024c3008d191d063764270812d04450bbe35b8c48817b161c34e86b3017a1a6434b830119dd0b66078881f0a621b5405a429b8a2a2dfa078c04d0d7e14042ea86a30d4a1a8435b809311de2ebc67d8941214e03c214bcbd107a2298a079c751136d022e34e80f28003000404540138002004a127c0012195048e0008122848f00043a7423d8002138a0e0c00107b5043e00082ee82073dbc2d88f12815702ac5d040f18b1e27c2075caa10ae9036e0a5893481a3148401f40bf8c7e361a04fc31d0dbe378a03cc079179203ac5a68cff00f22f2404f803f16522ddc06d8bc1008e2ddc05a8abb177a30945ce85031ace040c08380bf000212e405a8abb0d5a01e45e480eb169a027c01f8b2901b62f04308830311ea1dd43be862520420fd43d48823178e0ff427440bf816a351455d409f80f22f24075809e816b01e45e480eb169a02d480c8b28816b01e45e480eb169a02fc05a8bc0817f01e45e480eb10ea2d3205ac0db08062dda03cc07914b602fc05a83b3178102d605f89a101d62d3447d80f1016a03445bb40f181d62d3420689a2817f03ac5a680bf178203c4026831115762ddc0878efe81e302fc5e086b711f6011c3928bbd16ee144435f881f017e2f0435b88fb0e4a2ddc0238bbd0a2230940758b4d0c1e01e45ce891b19660fd45478af0817f01e452d81c11ff901e603c80bf021610e205fc079009a03ac5a689a1023e2f044d1831107ea2ddc05f8b9c80f301e45e080f116ee042c05a89a0821f141c5ce40f180f22f040758b4d11f6104427d84090fa501e60788079165103c602e80f1103e1cd435d40f18eee45dc1458af080f303ac5a680db220a2ddc55d87350baa207c03c8c5881d703c4506810f179217fc35f881f10521fa43bb867d02e22f040c08abb18b245dc6c78d6102022bc452d8bc7061a0aac1408a3509ca2ca409a838d01da03ac61d417182e20606506810f179217fc0788a1482e328340878bc90bfe03c40b88181134223644cb8b768303043c6344171941a043c5e485ff01e21afc40f877722ee2bc40b88bc50d462aec222823d165235640c0810105d2296c00589a105da0d9c5bb423d86ae1c3460a839d06a61db20c0c001141a043c5e485ff01e21afc41290c304c608f41338067103e1ddc8bb86a3103a1f1430f88f51a66386437e86750cee06e41cd920f173a0f6c24084a920c905c655d86010b0e1acc506810f179217fc07886bf104a430c40f8777088a23ec2418171165245dc6998af106021b6c4fd818116ee13142618f0b044608dc8588a5a830328340878bc90bfe03c422288d9001626820b8ca0d021e2f242ff80f10d7e207c3bb835722ee2bc43868d65182a0e741a9410f821e05c42908b771d3240dc22e835d1782036c59441718642043e0788445178a043c5e081711576338c1ad8b9d0856) (q (ReplayFast.packedGroup 6 0x317c1fd806c82bf032c32f864d0cfe0a6434d8d07145504d634d869d1756032c34186e5176237cc2dc8aeb04d22aa409a82b7013a05ea05ac69d175a1a7c3cf809901e22dc446c8995103e1eec3e7879b016904c606586630cbe1a7468d843301da372c27b8dae81db12cc3aa400d9a361404006869f0ae21a6c0658663122a182434e80ed0bd6197c2198d9d08e236d41fa8baf00d61bfa006c5010ae2032c32f86630d3a1a6c34f8cab1b9604c463c806b09da24546d78609096600342198d1a826304c46bf415d8a0e01aa0adc2eb033a1c5c24940ed88021cda065c69d01961fe2019c0ed16c200cc0c8803302b60d6c0768b61206e00ca0adc03302b643d45868a9b16ae056c019890f0606001c2578b5d16c618ec0ae897b0a8e33aa0aec03302b612bc5b1803315360c0c1da869b20ae0c2c56e838f148a076c146415b81da2d82093c5bb039903b6019812701da2d8c0ad890f0c7605ac29740ed82be1b640b48b0d02fa063c1c0830d032625ec0ae80ed0f3a086c8388b4082bb064c0c7815f070205f414088090bbe05a40ae861b0779064e0c790590065063e56e830502ba2d7448791770c8a2d2427a84c100f105f64f98a9b0d5605a4586815d16ba057c6a2877b0eea187c3c08a77212e4124320866d15b905a60b4815e82d716f401589f282d34444019415f93e600cc003815b121e2d742f885ed14890576003803282b700cc0ae80790a82150c29f8b4112f62d5c28c809d1786056a0aec15f148a0c7c0ae415f953627cc36f80330b46049a0aec033000e2d744f986f10fe219142f8829122ee08bc0ae8a730d62057c5688bb90451057e37887f10c8a0c5c180816900650576019800716ba1bc43f88645062e0c04321867d0db63a9439f838302ba057c4b2816989ae0fc41c68237035d057e0198ea5031e150c583415d950e063c4a44127800e2d72019cb65024e05740af819f121e00cc078881f02d614c20afcb6502d2057c5ae40238126008a0b4c04702bb05745ae800b16ca049c0b7815d16ba05a461284cd0202024c6af416996ca049c0b4890f032603c440f817d0a61064e5b2812702de441454d417d96c618f4522416982ba2d74028810b045a05a20aec12716ca243c01980f110420574296816b8c762d8a0aec15f16c9049e0938b5d16ca057404c4165801215c20afc79f13e505760af897b02ba150c03c415d824e2d940ae8a4502be25ec078881f04362d040b28b0d1186209c31a816b02e30ec47fa8b8304e105ae5ab8bff12f905965b2812716ba0aac57980f082bf2d94093815d148a04461c4809d1e86057c065867f11760aec47b85d702221f2a0afc2f303e10576078881f009a363c5ae412796ca0574078881f0eee049c18e800b008e2d94078881f0eee45dc56e897b16ca03c440f89f3105219f43e7870d02be05a407888270c6a2d24464850b0df641a4583415f969635745848b35169223240c284f8824f29140ae8b6501e2207c3bb800b008e0ce4093415d96ca057454d80471fe5057654d85890aee17ac88241458a920512099c2bd065a026a096c38505f23002084d05f020a2af450789fd179503ee36e82d881eb0c4c50b40ef8a260a6a074ca471ffa0bda072ce070dba168a06dc22f1e2d02b636a88b8810f1a9c3518aa512aa2a5c041c51311b1012646d804880f7257c31e8936800f021c056803f010604e4880860d183a3f640038ea906ba0e643438da10c8e409434283431c12325413e82f503e60d2c19590ed008e3cbc433801100f6060a041c0ad0c1a3f640038ea906ba0e643438da10c8e40943428e09192a44041a590ed04fa036c01f804702aa1ecc04140ad8c1a3a5413e8007052618341a58c3704fa001c306834b220e2c2c06d90ed0f2e411402380ad14ea27cc464825e815b183413e8007164a0d2c8838b0b01b61e5c82280471036086432391d3192632841858a930e26229c2a6816a810715bc4a38a9a80230b844ca40078216001c0288687220e198c06d80e5087e1c1c2c380ad08c2004415e84170cc60b9c60286e10105039600385af0d1a162434e86950d0e39a416380510cc60ab424a400780a2120c89780070e7d03063548c38802338a40238c050021026e15e8e2906be046c043804707561bb45158f68810f011c2ab4083808e153c0b8808301ca103c49340838a9e278a028c0e900a216c4158849a8103468c24a405181020e0430080c109f6094c2f4860f0c1a0af4023805102360d7c5f480830a0244a42878a3b02c9020e02382bd0c0218340858051010217a408d8381018213ec129835f1e5e026c0af843b0d2a020c2c58693000e183c0438d2d01ee3a7c7748327159d026e0be82f0810f046c5f4869d153a08d42e482df1079014602382bd021602041c0815f018210ec34a80830bd2162c41786870d26180427d82530c1a327430785eb010e40a424a80890e82026c42080ef184a0e341c090ad025a14040b081a505660b9c07a86bf103e1b243dd80511632390c0ca871b12cd03d661289bb153e064c39d86230f7a1e841dd8b1902661c6c59340ef818210ec0408381193a17a42c5882f0c0213ec129810b092a026c307874120521a543068047165e0d44151814b0cbe08e407d40c181020e040af8c9d0bd2042c003860f0c1a180415e80470d3a16b420384170836) (ReplayFast.packedGroup 6 0x3ae40ce811f01e2207c3dd859902ca242a0cec0790a820b620b2c69100f2082c01981258a4a0594092419b823e13242cc819b00f1008e0ce8022833703c440f87bb07a20a5c4a28a4f020a1cba04ec379070e07f40cd81fd0db60e1c04e83d483370ab40cd81ac813b027410040b7857a02da0e6c5050065065e0e68deb032d07a63b890da83b714242ce41cd8dbe0a541b98bf482b7146c0ad41b78db604320d8c0330a4e239c7fa915509420b6a0d0c933045612e4505418d92da11c40194185808a30920a0c0f100b50026004879482670024112412f80120fb208ac0090fb10436004901281870024373409b80121a62022ccff200e011428f8b1f018644cc67d809a817b0c145814045817a10dc2059039036e13ec408851f085e1a3c8038045163e04540be812f01320432097c0090756155c376874d1e3504562058493163e147c21785b515b21a3c83882af1b7101160b4840b022a145c4c781a11996126c52584c50089045603c86d5081640e408a899f145604bc28f9123036e10bc52584b7092611ec29b86330a6a102c5328285163e3b2410f412f817a04cc0654115801202f404c8d0302360ccc086c00d123a27bc4a98abd15622a2c0f18afe81db0e9424240bd8012102c28f8fcf2246043421781150d121a4c34b80bd0636091458f849301da18c413f9133177e2d641f440ed817a2c7c89181150a3e16d4205842f021a3f3c1f9812f22660f940768478825f02f4891840b163e147c2178a7f1d920fa40a3812f093e085478940bd817a030e2058fcf0a3e2c7c3718566817b147c205842f0d2e16d48918a49017a124c1f48ad9028e04bc0a080c50186322c44683ae817b0024205851f207241e421786970d261a3c344824d07261baa04dc40b07d1021e20b803320520bac05e405b835e1adc019804700b6002c043809b02de03bc35f881f0eee30940c6818502de1b3443181b11a8a255a0d8c63d128906360b7860313510616176881f1bc22a9c4a583cf144d021e0d781850c021adc02d800b0066011c07785eb010e1ae440f8777036206346a2905f12b506c66a2860312a106366a28aaa830b06bc4e081af00b600cc02380ef1fde1ea41fa86bd00f2207c3dd80630eb9016e0d781db039a18040d885891472420c4f285b11fde17ac35b800b0066045c35a81e9086a10b428084b70d72207c3e7801123aa3ffa008c0470aae01e43b3847b03ee370437b805b002206140c6853a83d3002432390830d021b640f484dd12d9076e0d781b10d6e002c0ed84cd1bde3ffa0edc11b035e07343008d271f99073600481af1d061adc0d8800b0bca005c323856d039a1a4c346868703d213320e6c577035d06c60d786b7013601442b641af813206960198ac90e023bfa0cfc00d159106761c1819580122bba0c9c0091fc9063e0048fe083034414564417d801230a2094c009025105ae49a8032807b0d6401f83870b3600f40a7908907a505a6004905682bf18fc675415b82b641e20aec3f90065056e00486db10721b9c2f38579170601aa09fce290b9640a209ac051045904c60048d0281ef002441c40f581ee07b465440cb8c1e271471f8ce9081a162423a849a801b0c7c08f800d166101b60148285062638c407a406b8b2e00a400d914b02420e2a006c00d0b76378435381f50d75003618f811b001a17ac3c4831f023e2f7a006c31f023e2f7c18f811b0ee6218408086a7023e1aec4138635103e1f3c3c5877713621f6c86b883722462be40198bad030214342ce8e790c960ea2004c135001235fc0a98dc71afe00240a98147027601b403580cb08ca31cc0a68573001a1a6c4d78cb11749032e098806d001235fc372814702a604ec3b28dd5196a32946ed406d801235fc372806d0d3a08bc02087cb028e032c15d813b01ae32440a680fd00d619ec341877f06aa056a036c06b0012032c036846d0cc501b60358009026201b42328d2480db01b40808d7f001204ec6d941318bd604c2036cd7f0012051c62d406b80d643e4004406b80121d040048d7f028e054c0368033001a1b9434d869f0362316c66d8c311a3e062c4c2806a80db35fc0a68008801b35fc004814d19ba00340368101027e056c078881f0eee35fc1ab800900e604ec0a984b50d3e19ec34186e50efe0d5417180c70f0a07548678e4302be057483a415f819636646b483b719ed056e00480731afe04ec0a980cb0dca1a6c4818cdd03f104fe0368033027e35fc004815321f2347a09fc50d00d501b66bf80090d3e01b40198153028e31fc2bc80ee80db01b46bf815f18fe1a7c2bc84aa80db00242368130801b35fc00481531afe057c036800d027e056c6e3869f099e26bc5bf415b82be1a7c2558c7e827f1a7c0ad89af16fe04fc0ae8c6e82bf051c004413f8012032c09f415b8012032c6d3813f88d6198a036c00d0d3e35fc01980ef1b8e054c004400d9afe00240a9857280130034065865f096a155c004812500d904d6065865e8263032c331406d982e056c0198da30d3a1a7c0368e6d1a361a74219406d8d3a1a7c1f188db1a3500360368cab001a04fc6bf400d801a371a05ac5cd0c2901b600680cb0cbe190433185eb0d3a1a6c68d8c91045e186c2e782910262372c50580b5026a192c30a844502be1a6c34e8bab0d3e2dbc065845b1326041463d8bef18ca)))) (q (q (ReplayFast.packedGroup 6 0x2c52a405f8016264a026c00b13fd00be0058bea803f17bc0194011983a03e45fc81d700be08ea006c40700e1002e0058011005e007c0fa818080171adc0068e4100150046006800b0d6e3904078881f0eee45dc00f8af902d20036005804d0b1238fc026800d00a20134023804d001a0af404580330bfe002c026856d005e373440f87bb0f520fd40088b7f011600cc2ff800b009a15b40178dcd104e18d440f87bb01de30942c487a90e620fd435b80110a562c644b88fb080b7035408e404d809a002c0be800c809b007c02d804d00f626c45c38ab911b101ee02d80f1103e1ddc026807b099200bc00f86b717be26c457c8b31175a461c08080450b5200cc30a832b0a1a10ac7bc8fb102a239e40f18ef680f7002c124800c80b7007c0cf40238e820b2403f401196d201e2006c02f0116007c35b80110046016c02685f502e62b144d58b81001a0054084405b8022016c11786b7005e1854792405b8016016c348812480b7008c008819c8047004411780450282207c3bb86b7005e18540b9801f001645dc18e8023115a056c4f785571e55008e08085a9008a00cc53d8af71e3e10ac5744011804603c440f8777008e0044753831d22ee032c01988270c6a207c3e7896315da076c03c4011808e002c02d802301e2207c3bb831d02020c5c33b87cf061a01ec2c48681005e032c03c8033010628e420b843515a60e8c08b8f450d12004476c91d323aa085c048817701d9020e04580f1103e1ddc18b866b063a013404181050c06154458c408381de309404580f1103e1ddc18b8307061219ac33a831d105219f44138635104a187c86187bb009a00bc4b7826d10b6261c4d482e916aa2cd40838b6903ca098c13382cd03c20fdc127844b1d42170a03dc70d0015016e03d800b0b12011c02d80f10516207c3bb87cf010628e420b8a571f76428c23d8079127614da041c0cb006607b44a28083149d01ee02381ed001616240178e3f03363732017c07b005e007c0058cfb034901ee03d830f061a002c1d88ec90c96267432f407b801633ec00581d90db21acc097807b0b1e026c01780930b1e1acc3258a2502f2197c14584c705a624fc24d40938016076436c86b3025e163c18d807b013613143258a250cbe22b409082d30f7101ee1d8800a805f002c2c788cd0c023b24052839123a5002e049800b005e03c440f877700f61b0c049404b88222b54025834c80f701ec017c02f01260af402dc05b004640bc71f407b805e024c078881f0eee02b461286b722ee03ec23f82bd01e2207c61280cb006601ec60a8e4f073a03d203dc07b0a6100be04980f3005e04fc0b78051045a02b4017813f01322bd44b1905f15c9026604c811a82df046c078881f0eee032c019817122ee01ee0b7807b010628dc31e8ae082e3046c078881f0eee1b0a09fc02f01e6024c09f8e29023603c440f87bb019600cc03c85130e3604144a2863d137104fe0498e29005e03cc08d80f1105219f4056808b027e2c645bf817103c62cd45274171927218f44c1402f8126002e1e186b7001623a40b889c519a60d0c323858d1a2600ba0b8c10b012503ce08d86b7015a024c079800b030a0b62079c11b05b2024c056811b01e2207c3bb8821184a133409f81010df2070403c40e981661b6c07940ad808e024e00f81711362024c0d780f1103e03a403c801f0e1602b2049c04501d205c40b78093035a242c46c8704835b024c00f8c0702de0bdc43140e982e205bc00f89b101d22e1c04988d881d305c40d680930a3603a428d90710af236140a6827481d3007c4d88be302de0e141c0811b15f2024c5d686bf112e207c40e81010f9e110c03c895d05b212dc0b3853b0c3a03a20d6c093003e26c40ce8bd1008a06bc0d681df03c62cc41ab888c835b007c0b78bd10d7e209c31a8756833b007c70640a997c6299c57c80a9166105c60b48093003e05bc8408af8813b02740c9408b83de05c42b181ad01160b2c0b78473143e270c499863d079e3f1c40f86a701e22752045c1f102e200cc28a819d0c2e06b41b086b70016016c499831f009a03c43868825104e20a44f4808b1416187c31a867d1a66414450e8c5320d219d421581c70b8507c627f819c83df06b4714819c83db013401141ad833a06b402d80f1103e1ddc8bb89e0835b06b4551804503da1f8484041ed82e2248c82f89d6835b05c428a80330c6e05c42888a00833b007c50c4171803e28640238a128047032c02d401f804603dc00f4099996e03c200fc09901e2207c3bb917701320134078881f003e1fa46b08b0082cb1a4c836411f86560bac86c406d99ba05c200fc6d9013203c440f804d0046007c06182af02c9007e00f80230b321adc1d8862a803f06b4011819d023e011404c859903da007c1c0828100da409a0f6c6d9001106b6011811f008a0264078881f0eee1fa40268d6122ee316407b9116833b0264078881f009a059624d83f508bd047e04c80f1103e1fa4026802311ca0fd415f405d801e030a011c02300ba03c440f8777023e0aac8bb8a3c823f008c15c805c81d31a94617402387a2008c51e8cb3103e03c404c40238b320594011811f009a03c440f819d14fa03a4212419d8046056c02283d1023e03c40cdc8270c6a428c5318bff128a41a451f415b99ba056a0b2c0230336047c078881f0eee) (q (ReplayFast.packedGroup 6 0x12c08b8087001500ae006899700150056005800d1026002c456802b0016003402380150b6201e40f8860f21060cac1e1812d14ae11ec5698117096e14dc3e8903501220d5c0b5402b8016003400a83c309990056006888b001500360bc812f0016132400685f1033605ca006c0150016043c0064015802a002c0878045025e05e42be85a50fe219141178615025e2c2c78f81ad1a8a03ea00ac00b021e0d5c022861502e6036a005c00b00ee03ca005c0470126003c005822f000a03cc1c38205018615e40a58c5c8017024c0078015045e03ac015800b0106024c00780150c8e005c1bf80ef010a170404c8127025e18041448cf30cc6196c58881dc810b024c1bf828b0132049c097864b21de02144e040eb802a024c007847f045d00ae00a8093001e07ac612401581d634340158c250016005460740eb805601de612800b02d226f4056402b80ee03bc6878093000a39cc0238093001e05e4002831d0ef616f4015802f18ee35841fa85eb031e0e82015c00b008e05e40498005063a1dec2de802b025e33ec0b681d102ba16aa03bc0ef008e024c002800f02f203b403b8089005d01de02381790126003c0768005063a1dec2de80a300ed020e08485530c8a020a049c09301d6002c0858645020e1b5c0b68552821745dc075800b020f02b40a2816900f503ae04980f301d60fd447240eb81e605a41fa800b020e042c0bc815d1092002c61280ea821705a402383c30f5205ba083c1690212151405e8cea81e704b400a800b02e2303a028cb830af100360bc863f01a9002e00581790c7e035407b800d0159013607b80ac801b002c0bc863b005e1b6436e83b1018604bc08380a501260c1425c89012119002e006802f0c7a002c08580d48017024c023809b008e013405286df0a06002c049404f801e0352026c00d005e18f407b80d4801b011c27f852b122a390402680f3001a047c03c80f900a2013c4e04051922a04bc09081ad02820144082828b077203ea07cc1f10aae3eba079c093008e390427f891501e603e40d9805e81e71b7c005c4b9001600541f3400b801601fe26a8c9f0df1014636f86dd01ea01c402f8b21020a0602026c5890216011c02884ff072240947148843122a14ac09783f5009a075c7d88121035a046a026c10b00fe03cc0d9804c810745dc041831c83671d6c03c41ab9f02078470a407580ea39f20bbc1d11b0d05c636a8078802b0054049415b839205ea05bcde91d260784744408b816e3b72041c083020a022a05bc1e51be90036841800c803b29ac00e83e311bd01d66f381ed1cfd0056082807a800b00540024019847a1c3a002cd29000a06fc03a804702f2074400c407582e203ca00cc1bf001e011c1178f13000a06fc694800f02b6011c0bc835702ee09540ae8092800b04041028387035602dc5488723000a1f2406181d5008e41fc69081b3054a197a002c205070e06ac0ea8cad1d6a12d4256818f20fe001432d8019078a124c233807483f30744077409181220c5a0fbc1f703f2007c50e41f9800e28620fbc00703ae07445ef41f5939217c455841f383e6007c0eb89cc83e7273c0e88ac483e3026c2a680a48067109c01941ef884600ca0f6c44b00650796227803280cb0194019406780ce00ca0f0c4510065076e22a803283b3113401941d78bee00ca0e8c5fd0065071e22480328383115c01941b7888e00ca0d7c453006506b62158032834b142401941a18d5641220cfc04710e50676003872480ab015416a417d86360a0a0b6c54100f104b609680788263146c83c412d8a8601ea08ec02f006604bc023827102f230dc32086591e920f243fa411b81f20c1402f89150689043650081a113a903fe0198ca1170a32bc31387d681d726f457a40b5841200ca048c30506060242044c63b18ee0c741fa877b093616f405180891ac20a742f58e56812b0e0407f40498cbe12cc0c6400f85f23234024810d0cbe02d486980950efe03ac2b883c7029e003a05aca590093047401182f9057a012408d80b48093043c08e838505f20af4024802d204e197c33181311189046e087811d0a55008e1c282bd0046074205ac65f0cc602d40c6410f821e04b42ab811b070a41c41ab8d88825b04b4087c38502fa41c40ca8131005e047452c862100f20e1417c83b50522434c3fe821d0e822b64007826b048609cc1e382c100ae11f489a816d021d05f603c811d070a0be415e817d0cbe198c172824b0c2a194409880c322e618848698adb0e82156a0bec8450f1e0e140a1815104b1047608e817d005d047617c82bd02f2198c2f588b1008a0674097857f0da6028408e84eb036e02f20cec609216d066e022804c826b018409a802f02f202b40cbc63b013626f40c2c53f00f106060f181968017002c504417980162f9205ec00b017901de005807682ef002c40c417180161d2a0b7c00b11c5056e00587328283002c4bc413f80162a7a097c00b17d10496005859e8243002c423411d80161e4208dc00b14550426005914c820f002c89240fb80162aca07cc00b15d503d60058ba481e7002c49840f18016250a077c00b144103b60058a4c81ab002c53740cb80162cda056c00b160502960058bb48137002c5ed409980162b3a049c00b172102460058a828117002c57140838016258203fc00b13bd01ee00589ba80e3) (ReplayFast.packedGroup 6 0x3df47b981e51c2a1d0400480051efa07647c081e51c2a06dc7b787b71ea2033c0038395004a176417e86b1016202bc0598eeb0af218a412b855f02563d947bf8ead036a0b0c25284ef024501c60ed90851edd01be0d2808b0aaa2652036c0090d5e002400283ab0bd61b0479788990fae1bfc41f405f9e52380c0f28f1e80bb1484004401580120054505805f142601e42ab854d000e08bc7914015800a27a402f8a1300de24cc0f1806d00ba28045058879001214840229079034a165c13f8015088101be0048bc300db002402e8a0100da3f9c499406d800a002450f8007143218ec239805d1402017c50989e90e2a03dc5dd906280d30584247807880bb0174082805f14260f9c505405d9266002c02e86d117260e0c061405d9432017402f8a130a8a14b481a917702d2278202fc00900d2149c02f849b0642124c3a08bf7031901a60048879083d017e0048ce307ea017c6ab810c80bf002400283f513d2338c4ea804504223cc420b8a0b004a2e844998a1900be09544e180f713c20eac8318069020241340b3807880d30024836807922aa12dc2a1816702fe345c1438edb09de3a7202fc5eb00190176004863f0c76270c5e18a1e809b00240038bd1009a0744509404d8012001c5e8804d00ba0fd42908bbb064210bc5098ac317aa12dc072405d801201345d3800717a214845dd832114262b0c5ea845f206206b411f87f50b8d0136004800717a230945bf815d009a15ec0b489a8809b00240038bd116fe057457a8a130012001c5e886391be62f542578bd8806b42141f540118012001458c803516fe078c0088aab060601345008223149e001c5c38d4503a21ddc54c88010f3a0e346578b8f077e205c14082e701290136002800900222aac58c803516fe078c2948a01000a002458c88330f3a1fd41df82e7000e184c1908b871716199432e403594020024002801115562c6401a8caf000e06445c38b8b0ba603dc527403580122aac01a81a103222e2a01ac8330f05008e0c88008802300240088ce316fd0046002800916e200440d28b1903c61ac41ad8e99072a008c83487dd0fbe1f943bb86e90cfa0eec1c68035061a0d3c01fc1391dd500d60d29177062e2b7c0d68cce8047153403c4011945a0022002c00906ba008c505802300ba28040048005004601740df8c252032004401a8007009900d602f802300221f0c32290d712650016004805f004601740df8c25007e1404002803480bf0024011805d037e309401f850100be01a40028b7f139612e4037807e80d3017c01189d5001201a4011806f002201b4499908d13c101b6011805d140101a60048011004601740df8c2520321df4312800b14020136004803f0a02013202fc0090046017480c8011007e140449389f5139201bc4ec84db02ba002c50340359e122dfa011c009000e00240df901900be004402e8035004621c403681d703e62ebc4d58b8101762f2a011c0351e26002402e9019002208bc30d87590866008c22d82030fb601d201ac0092032017c008805d076a074403680711e2608bc30d8759070a008c17c845b1cfa38444e38f4f006a01a4797407187ea3c4c0049019045e10cc011820302d501b685b80da80d7057426c4005800a004402e8240809b40846cb815d125900f6182830315090046004838700d62f7404e8e09007a0f5c0fe80e307b2002416b835d007e18848448011009a0552035c0091c12184c004868510a5017e81b8008809b00241e08ea50e7e1ff42c1804d00f22b6c2ad405d81a20022028c1f70011013e2d08c62809b074c0cc81748097383c7b381e503b63d8c8428f60808f00243038328805f01cc79e889080570c840044017801200fc7578ca1170a06947ba400f8c260022006c00908c21abc05a400b800e002603c8009001625cc022800d008e3d4c0ce80a50aae07c404d813f136604940d28ef51eee054407c4009801a032c015800f0012017c00b80f0801300ac007800900f207c436a812d02f200bc06a8017801e002c004807903e21b540968045002e05e431f852d206a25ac3e380bf0c920c5c0d78cce805f01c407a863f03c615aa015c00f014a01ec00680f70016002403c800f008a026c056813f034a07a2004c02b0016011428d82111fea15c4004804b176e00bc02e404b8016146c8aa8211008a00ac0368cdd002e0f7c32f80c70ca604bc050811c805f0bcc1578b7a8013002c022851b0b6a15c43af91551fea00ac036801702860534836826f07de158424b800907bd00ae66e80d50016146c0078179005600bc0448571042229ac08083ef20d900ae0058131001e0034015806b032900ae005851b00a1003e007816902f202b40158197005d00ae0078169017a0424088809b02f203540c2815e802f012c00b802b0016044409a404b8016005c518802b802e05a4056800b008a0c140bc802b005e10a40e3900a8057049400680cb02f203548bb877b01463b2420980ee802f05c40158017025a05e405f80d4802f005c015c179001601140fc4017801601140bc804d024a37cc1d8802e802b11ec2b48078801b002c694800c801f3cc4005400d809e00340058f5302f218fc007802f21b204a423d8079025a02940f887c0801f002c0068f5302f2011400781850135003e07781d11bf10036007800d0016105c0158017002a))) (q (ReplayFast.packedGroup 6 0x351201fc02718050006089800080730534000403381320002016c089000100a603a8000804f050c000402180020544015401d800201742358c1e8037000402e8443098a10d404c8c1d02b60d9432a8156803300444c34017817e15e40618571039e081c04a817d14d60074417400d9c363e340f28f94800700b405880b3001a0124005802b087a00cc0518257002e051c09d801904f6015c2bc80028033012400d802b0166037c00b813b028e00cc051802d087a035c00680af0052009c2218ff50352157c0bd8189092e197c15381a701762034757898a802f00ac059804901be02c40198257014600b421e800b01ae0034057802900e61a2c343802100323fd42af84970cbe0a9c1138079045e05ec07b8047002e3cbc63889a48043012401580b3001a00a4057803302560564051802d087a002c13d802100d900ce043809900e50086014800d003615e408c80a3005a009c00d80208007012406b800d0192083c01f80031df23a8c7728e471de601bc77780e7059a00e412381ef00a9000e02480d701be000c7298e5f1caa38e419383b701063c040384003807e006c006818b000601bc7d4911d0066016402d406f839a06945bf40038092037c0dc808d00063afc7558f01076e020a036c0e900af3e547c681b71f15012601580b3005a10f4024800b16da0632024c0bd015e00a4095800d02ae001e0808006808f031c05d85790ac2012c0c381a50195003601680b32022011c06e800c808f03740c6804700162db2023c00b0056036407180e1016602c40149071092e197c32b8631008e110c344807301320122025c54d0099012601580dd005203640719071092e02c405980e10cbe195c3188079008e110c3448073096e02bc2b088350daa19042f581df004e028c12b81371a6e07ec117817b01ee005402480b9016e036c063857d0d5200f43f14049812e203401283bb0f3a1ddc037807c808f02bc06e818d07ea038405881010286068c039817b0d16021c11d837d04ae01b4067804a8063096c0f381e51bfd001e00080070286052c2bc80070002052c015800b00920fd401880470002001c0a3814b001a17ac5ea86ff17a10126000800702960122018c0b50062011c02b81a516e100c602b80470002001c0a3814b001a02940008089000e050c02381470062137c0778dff1dc20a7c0f287631e39015e0008047000e051c0a5800d011200c40768fa300ae137c79080ef8b620452076c0070002052c1fa8048816b011c0008007028e052c00684c91e02012402bc0571e4101260238007014a002c02440a58002051c0c6802b006901260238001000e051c0c6802b0652000404c8147016a012407b80a4816b01fc0768fa31f1602d478080ca81db01fc0768f9503b6386a076c0b502ba02e2023c0ed0126003c02340ed800e03ae0a38000805f021404e4005800a00ba074c00501fd038e00280e8801306c400440a9800a02a206dc005170903562f1800881a312bc00440cf800a418a066c00509a5032e0028a92818f001465040c5800a3e5a05fcd57001102f65dd80088177001474d40b9800a1f5a05bc005107d02d60028cae815b001481e40a5800a0a4a051c0050c5102866ef8008813b416c004409ba076002204cc35b00110256002838a812714a400440918a460022047c5270011022e230800881131b0400440878d620022042c6af0011020e0028b18810300144b4407f800a0eaa03dc005165501de0028a8a80eb1b140044073872a0022038c0051511019e0028b3080cb1464004404788f211dc1f08009162e1c22020c3ad0011001e004803f0c2600240208007045e39d2020c009008e00fc32d8041017212cc7488e8909da14a4747404180123a4c01f8a5d001200140338c371e7a011c020803f00020d6c294905b06c63a3c3458e7709a61d14281806480cf00242a5803e80cb00141d58a931d09011e00a8e930012011c73d803f000e00041ad85290bc62ebc36381f5047e39da023c25d04c239dc6f480fd1ce90106004851d007f0024000803f1d261b141e68041008e3a240f28de905fa1d042ec813b1ce238dc05780b31cca13c403284431fea06a4262855902f63a4473585650199019601f8e93008239d402bc5b10eb1011e0209085001200fc3038e9280830024000803f1d260f343628e8703b606dc6f48e890e820c845fb8494807f000402085eb007e0f84771865a807f17ac0008e89016e076401f40419d0e07040d78de9007f054c747403b802225fa01bc011124900860de8020804b001459040198dea0022000c0091f82000401d8f7280030014004802505d601040238f2f1e26148400c80c50166127425881cb1efe385474a872b1ede00dc01f800101023d4201fc025038a06ec01f4041800a011c79780571e26006406280b30396385401d8f7305d612cc7bd8f83059e2a747b28071002a122403380651ea2128c8d182ff0e1e023c72c403b80123c4c00c80b3039638540128521084206ac0f6816b02061d6200cc009000e00240238f2f00ae3c4c01285210eb210cc1178f6f20220a447b9816b07ba04f40a48741029e01047568e811cb23bac11980e700761d0c107801880e300940e181b9007f00fc756404780123c4c81b81fe804b00241908f7d004a011c0388e14808f002401286cf008e0cac0598e44804b) (q (ReplayFast.packedGroup 5 0x1c4d880330006001c01d81050a9200140068ac921ae1df431284d509722eb2006c50100562f7a003c007000600140198182800f00ac047800301a230940038049205618ec0bb8036800f000c612802b0a0203440ae8007001a00444978105009e0512008c00302ba309401585010da618ec0a28b7318e900360018c250a6624bc1a2830300662742003c00302ba30940e8857b1bf226e2002c00b002200340028007033e26c2008c00d000e26c40038bd10006001c5c380110a062eb2008c003000e2e1c019800500f22b241dc83030202044400186ab170e12ec36a8c2517c616042798cdf0c661262006c0030022041400a8005000e002c0198ac90d5608fc30580f70171001600a80070016299c003800d001600cc009800f01260014564800305d2002c01d89b1081e26645e840058006004c007800d0066001c005803b00ee020401281050972359c115807b07ea001468440138066001c0eb800b00ce1074564400d80660054003800b14ce019c5648d45047e0ffc3ba85eb03ae410c3c080a1109206845d6868b17a20e3402a80b8800f001c0068017002605a40018a4f1b762b9200bc0031401004e0018169002a044457285f11be62e3a003c033000e0414009895b002a17c40098169007a2a148059139159a18fc0888a32800f00540098221013e1b7431f863b000e0c743ba877d0c8a189400b80331569005e007857d0972030427a84d50602140404d80870d0e2b345198a85188a0332009c0150afa17c402380e5097212f425f823f0be21aac181857d07f6132c662826518b21dd402987530f061fd413181a1199a0cc40098a770b8e034c87981c30426129c3cc400d80060062004c003175e09b46b3400783a201aa001c003001202140034009801a002402e80eb0885002602280030012002c00d80f7002d006e0018b0a802f0174028822f00bd00360018689000f017404540038052001c00e80eb000602ac21a4007805a02740038009001a0184014800b01ee08bc0158035006601e421a801b0aae3c8c025801702ae1dbc05780a702c6265200bc029005600cc0628257015a00c4505400d801200a407b86db0af2005c0138164800701740758043086a000c5d0400980660024006801e801300242b1801f018e008402280db034a017401a80790aae012c7d7401f808a0174004856300fe01e42ab8eaf018e06942a68fb2801300e40658ff50072032c032803f0072032c01080b7001602e400f857d018e1aa4004807907ea011c2d384c10fce42fc5424039809a003603f805d004200fc01a8039001901367fa804500990156034901a809300444c1404799da) (ReplayFast.packedGroup 3 0x1005e0014001800117aa024400789988007000c000800b000a00bc5ef40038002001400180330126035456540038002003c0208001000a000c04e8685000e0022001c001000a00bc0014007800615140c98a690c7e26f40b48afc8003002c003801701a200340008011059602a400a4001802e00ac0008006801b00340ae80170056140403c80630f7e16f43e18645002a074487f40118046005a006c017000e00ac06885010022005400981d11be604cc0064017800a000c003800500662f7c565801502ba0c0c0e8900b04aa2f9c0888a688007000c5c5401380062e3a008c003170d00360018ae4800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36717 : (runProg 6 (evenMask 217) (s36717,get4 s36717 0) p36717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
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
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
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
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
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
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h18 h26 h28 h30 h40 h63 h64 h76 h84 h90 h102 h104 h107 h109 h110 h120 h127 h128
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s36717 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3806,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z798,(R (R (R Z5156 u63 63) u84 84) u127 127),Z798,Z798⟩,⟨Z1740,Z5978,Z1740,Z1740⟩,⟨(R u120 Z2693 120),(R Z6802 u18 18),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4223 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1058,Z5427,Z1058,Z1058⟩,⟨(R Z1893 u38 38),Z6160,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2952 121),(R (R (R Z7132 u28 28) u40 40) u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z440,Z4654,Z440,Z440⟩,⟨Z1235,(R (R Z5583 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2242,Z6348,Z2242,Z2242⟩,⟨Z3339,(R (R (R Z7496 u18 18) u40 40) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R Z651 u109 109),Z5016,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u126 Z1535 126),Z5774,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2518 57),(R (R (R Z6552 u28 28) u40 40) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3572,(R (R (R Z7761 u28 28) u40 40) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,Z6020,Z1765,Z1765⟩,⟨Z2731,(R (R Z6858 u40 40) u104 104),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z304 7),(R Z4387 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1104,Z5466,Z1104,Z1104⟩,⟨(R u7 Z1992 7),Z6202,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3018,Z7195,Z3018,Z3018⟩⟩,⟨⟨(R Z517 u12 12),(R Z4906 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1352,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1352,Z1352⟩,⟨(R u76 Z2284 76),(R Z6390 u18 18),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3388,(R (R (R Z7557 u18 18) u40 40) u104 104),Z3388,Z3388⟩⟩,⟨⟨Z689,(R (R (R Z5035 u63 63) u109 109) u127 127),Z689,Z689⟩,⟨Z1582,(R Z5797 u107 107),Z1582,Z1582⟩,⟨Z2572,Z6600,Z2572,Z2572⟩,⟨Z3618,Z7799,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3918,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z928,(R Z5250 u109 109),Z928,Z928⟩,⟨(R Z1816 u107 107),Z6068,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2825,(R (R Z6927 u40 40) u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4511 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),Z5492,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),Z6244,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3106,(R (R Z7285 u40 40) u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u76 Z583 76),Z4933,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1377,(R (R Z5671 u63 63) u127 127),Z1377,Z1377⟩,⟨(R u62 Z2354 62),Z6438,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3469,(R (R Z7623 u40 40) u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z720 7),(R Z5069 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1634,(R (R (R Z5827 u63 63) u109 109) u127 127),Z1634,Z1634⟩,⟨Z2632,Z6664,Z2632,Z2632⟩,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4142 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z989,Z5296,Z989,Z989⟩,⟨Z1848,Z6120,Z1848,Z1848⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R Z7029 u40 40) u104 104),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4599 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),Z5547,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2177,Z6304,Z2177,Z2177⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R (R Z7406 u18 18) u40 40) u104 104),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z599,Z4977,Z599,Z599⟩,⟨Z1447,(R (R Z5701 u63 63) u127 127),Z1447,Z1447⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6508,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3527,(R Z7733 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z768,(R (R (R Z5114 u63 63) u84 84) u127 127),Z768,Z768⟩,⟨(R u65 Z1689 65),Z5858,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2661,Z6712,Z2661,Z2661⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3823,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u76 Z803 76),(R (R Z5163 u84 84) u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1746,(R Z5990 u28 28),Z1746,Z1746⟩,⟨(R u120 Z2698 120),(R Z6819 u28 28),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z247,Z4315,Z247,Z247⟩,⟨Z1072,Z5436,Z1072,Z1072⟩,⟨(R u102 Z1898 102),Z6172,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u121 Z2956 121),(R (R Z7153 u40 40) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4687,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5591,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2247,(R Z6360 u18 18),Z2247,Z2247⟩,⟨Z3353,(R Z7515 u18 18),Z3353,Z3353⟩⟩,⟨⟨Z657,(R (R Z5021 u107 107) u109 109),Z657,Z657⟩,⟨(R u126 Z1546 126),Z5781,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2538 121),(R Z6560 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3589,(R Z7766 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,(R Z5213 u107 107),Z897,Z897⟩,⟨Z1771,Z6032,Z1771,Z1771⟩,⟨Z2740,(R (R Z6869 u40 40) u104 104),Z2740,Z2740⟩⟩,⟨⟨(R u7 Z317 7),Z4415,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1110,Z5471,Z1110,Z1110⟩,⟨(R u7 Z1997 7),Z6212,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3032 57),Z7225,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4913 u84 84) u109 109),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1359,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1359,Z1359⟩,⟨(R u76 Z2288 76),(R Z6400 u18 18),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3424,(R Z7562 u18 18),Z3424,Z3424⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z5041 u63 63) u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1600,(R Z5802 u107 107),Z1600,Z1600⟩,⟨(R (R Z2585 u18 18) u58 58),Z6616,(R (R Z2585 u18 18) u58 58),(R (R Z2585 u18 18) u58 58)⟩,⟨Z3644,(R (R Z7823 u40 40) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4054,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z942,Z5271,Z942,Z942⟩,⟨Z1821,(R (R Z6082 u40 40) u104 104),Z1821,Z1821⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z6947 u18 18),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z334,(R Z4556 u107 107),Z334,Z334⟩,⟨(R u7 Z1143 7),(R (R Z5498 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,Z6260,Z2136,Z2136⟩,⟨(R Z3119 u128 128),(R Z7297 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u76 Z587 76),Z4954,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1387,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1387,Z1387⟩,⟨(R u62 Z2367 62),Z6452,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3477,(R (R Z7668 u40 40) u104 104),Z3477,Z3477⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5093 u84 84) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1640,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1640,Z1640⟩,⟨Z2642,(R (R Z6676 u40 40) u104 104),Z2642,Z2642⟩,Z3719⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4156 u84 84) u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1023,(R (R Z5306 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1859,(R Z6130 u28 28),Z1859,Z1859⟩,⟨(R u57 Z2940 57),(R Z7058 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4614 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1193,(R Z5553 u107 107),Z1193,Z1193⟩,⟨(R Z2187 u110 110),Z6316,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3317,(R Z7444 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z618,Z4985,Z618,Z618⟩,⟨(R Z1470 u30 30),(R Z5754 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2477 u64 64),Z6518,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3533,(R Z7738 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5126 u63 63) u84 84) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1698 65),(R (R Z5868 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,(R (R Z6743 u40 40) u104 104),Z2665,Z2665⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R Z5176 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1752,Z6002,Z1752,Z1752⟩,⟨Z2706,(R Z6840 u28 28),Z2706,Z2706⟩⟩,⟨⟨(R u102 Z286 102),(R Z4334 u107 107),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1076,Z5444,Z1076,Z1076⟩,⟨(R u102 Z1957 102),(R Z6180 u18 18),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2960 121),(R (R Z7164 u40 40) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4707 u63 63) u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1277 121),(R Z5609 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2254,(R Z6368 u18 18),Z2254,Z2254⟩,⟨Z3373,(R (R Z7524 u18 18) u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z675 u30 30),(R Z5025 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1558,(R (R Z5788 u63 63) u127 127),Z1558,Z1558⟩,⟨(R u121 Z2547 121),Z6572,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3596,Z7779,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨(R Z913 u84 84),Z5218,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1790,(R Z6046 u18 18),Z1790,Z1790⟩,⟨Z2761,Z6878,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4466 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1119,(R Z5475 u107 107),Z1119,Z1119⟩,⟨(R u71 Z2021 71),Z6222,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3048 121),(R Z7254 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4919 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1365 u28 28),(R (R Z5642 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2306,(R Z6412 u28 28),Z2306,Z2306⟩,⟨Z3443,(R Z7593 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z5046 u63 63) u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1604 u127 127),(R Z5812 u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2602,(R (R Z6636 u40 40) u104 104),Z2602,Z2602⟩,⟨Z3653,Z7828,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z88,(R Z4087 u107 107),Z88,Z88⟩,⟨(R Z964 u84 84),(R (R Z5277 u107 107) u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1828,Z6100,Z1828,Z1828⟩,⟨(R u120 Z2857 120),(R Z6958 u18 18),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z339 7),Z4570,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),Z5509,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2154,(R (R Z6276 u40 40) u104 104),Z2154,Z2154⟩,⟨Z3124,Z7332,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z591 76),Z4959,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1391,Z5688,Z1391,Z1391⟩,⟨Z2412,Z6464,Z2412,Z2412⟩,⟨Z3505,(R (R (R Z7692 u28 28) u40 40) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z742 71),(R Z5098 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1654 u128 128),(R (R Z5842 u63 63) u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2647,(R (R Z6688 u40 40) u104 104),Z2647,Z2647⟩,Z3737⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4170 u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1046,Z5418,Z1046,Z1046⟩,⟨(R Z1866 u104 104),Z6140,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z2944 57),(R (R Z7077 u40 40) u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4627 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1207 u56 56),(R (R (R Z5565 u63 63) u109 109) u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2198,Z6328,Z2198,Z2198⟩,⟨Z3321,(R (R Z7463 u40 40) u104 104),Z3321,Z3321⟩⟩,⟨⟨Z625,Z4992,Z625,Z625⟩,⟨Z1487,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1487,Z1487⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6528,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3548,(R Z7746 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z787,(R Z5136 u84 84),Z787,Z787⟩,⟨(R u65 Z1704 65),Z5960,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2670,Z6761,Z2670,Z2670⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3841,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1756 102),(R (R Z6012 u40 40) u104 104),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2722,(R Z6845 u28 28),Z2722,Z2722⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4366 u63 63) u127 127),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1098 u18 18) u30 30),Z5452,(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z6192,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u121 Z2964 121),Z7170,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4719 u63 63) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5616 u63 63) u127 127),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2280,(R Z6380 u18 18),Z2280,Z2280⟩,⟨Z3382,(R (R Z7530 u18 18) u28 28),Z3382,Z3382⟩⟩,⟨⟨Z679,(R Z5030 u109 109),Z679,Z679⟩,⟨(R Z1578 u63 63),(R (R Z5792 u107 107) u109 109),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2560,Z6586,Z2560,Z2560⟩,⟨Z3613,(R (R Z7789 u40 40) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z919,(R Z5227 u109 109),Z919,Z919⟩,⟨Z1797,Z6056,Z1797,Z1797⟩,⟨(R Z2770 u118 118),(R (R Z6912 u40 40) u104 104),(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4478 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1127 u118 118),(R Z5482 u109 109),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2086 57),Z6232,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7267 u40 40) u104 104),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z579 76),Z4927,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1373,(R Z5663 u107 107),Z1373,Z1373⟩,⟨Z2318,Z6428,Z2318,Z2318⟩,⟨Z3452,Z7603,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5053 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5819 u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2612 u118 118),Z6648,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3707,(R (R Z7846 u40 40) u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4115,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,(R Z5285 u109 109),Z969,Z969⟩,⟨Z1838,Z6112,Z1838,Z1838⟩,⟨(R u120 Z2911 120),(R (R (R Z6996 u28 28) u40 40) u104 104),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4590 u107 107) u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),Z5527,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2161 u58 58),Z6292,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7358 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u76 Z595 76),Z4964,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1427,Z5693,Z1427,Z1427⟩,⟨(R (R Z2449 u107 107) u109 109),Z6484,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3517,(R (R Z7713 u40 40) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5106 u84 84) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1658 u128 128),(R (R Z5849 u63 63) u127 127),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2656,Z6696,Z2656,Z2656⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4188 u63 63) u84 84) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1051,(R Z5423 u109 109),Z1051,Z1051⟩,⟨(R Z1870 u104 104),(R (R Z6150 u40 40) u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7105,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1223 120),(R (R Z5576 u63 63) u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2208,Z6336,Z2208,Z2208⟩,⟨Z3326,(R (R Z7479 u40 40) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z646,Z5000,Z646,Z646⟩,⟨Z1497,Z5768,Z1497,Z1497⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z6542 u28 28),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3566,(R Z7752 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z794,(R Z5150 u84 84),Z794,Z794⟩,⟨Z1726,Z5970,Z1726,Z1726⟩,⟨Z2680,Z6786,Z2680,Z2680⟩,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3808,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z799,(R (R (R Z5157 u84 84) u107 107) u109 109),Z799,Z799⟩,⟨Z1741,Z5980,Z1741,Z1741⟩,⟨Z2694,(R Z6804 u18 18),Z2694,Z2694⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4227,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1064,Z5429,Z1064,Z1064⟩,⟨(R Z1894 u38 38),Z6162,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2953 121),(R Z7133 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u26 Z450 26),Z4666,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5586 u63 63) u127 127),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2243,(R Z6352 u18 18),Z2243,Z2243⟩,⟨Z3341,(R Z7497 u18 18),Z3341,Z3341⟩⟩,⟨⟨Z652,Z5017,Z652,Z652⟩,⟨(R u126 Z1536 126),Z5775,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2524 57),(R Z6554 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3574,(R (R (R Z7762 u28 28) u40 40) u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z854 65),Z5208,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1766,Z6022,Z1766,Z1766⟩,⟨Z2732,(R (R Z6864 u40 40) u104 104),Z2732,Z2732⟩⟩,⟨⟨(R u7 Z306 7),(R Z4391 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1105,Z5467,Z1105,Z1105⟩,⟨(R u7 Z1993 7),Z6204,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),(R (R Z7197 u40 40) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4907 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1353,(R Z5626 u109 109),Z1353,Z1353⟩,⟨Z2285,(R Z6392 u18 18),Z2285,Z2285⟩,⟨Z3413,(R (R (R Z7558 u18 18) u40 40) u104 104),Z3413,Z3413⟩⟩,⟨⟨Z690,Z5036,Z690,Z690⟩,⟨Z1585,(R Z5798 u107 107),Z1585,Z1585⟩,⟨(R Z2581 u58 58),(R (R Z6610 u40 40) u104 104),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3619,(R (R Z7808 u40 40) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3923,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z938,Z5253,Z938,Z938⟩,⟨(R Z1817 u107 107),Z6072,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2837,(R Z6932 u18 18),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4512 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),(R (R Z5493 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),Z6248,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3107,Z7290,Z3107,Z3107⟩⟩,⟨⟨(R u76 Z584 76),Z4935,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1379,(R Z5673 u107 107),Z1379,Z1379⟩,⟨(R u62 Z2358 62),Z6440,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3470,(R (R Z7625 u40 40) u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1635,(R Z5828 u109 109),Z1635,Z1635⟩,⟨Z2634,Z6668,Z2634,Z2634⟩,Z3715⟩⟩,⟨⟨⟨Z141,(R Z4150 u84 84),Z141,Z141⟩,⟨(R (R Z992 u18 18) u28 28),(R (R Z5297 u63 63) u127 127),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨Z1853,Z6124,Z1853,Z1853⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z7031,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4600 u107 107),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1174 71),Z5549,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2183 u110 110),Z6308,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u126 Z3199 126),(R Z7409 u18 18),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z605,(R (R Z4978 u63 63) u127 127),Z605,Z605⟩,⟨Z1459,(R (R Z5704 u63 63) u127 127),Z1459,Z1459⟩,⟨Z2454,Z6512,Z2454,Z2454⟩,⟨Z3528,(R Z7734 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z774,(R (R Z5118 u84 84) u107 107),Z774,Z774⟩,⟨(R u65 Z1692 65),(R (R Z5859 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2662,Z6719,Z2662,Z2662⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3824,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z804,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),Z804,Z804⟩,⟨(R u102 Z1749 102),(R Z5992 u28 28),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2700,(R (R Z6824 u40 40) u104 104),Z2700,Z2700⟩⟩,⟨⟨Z268,Z4319,Z268,Z268⟩,⟨Z1073,Z5437,Z1073,Z1073⟩,⟨(R u102 Z1900 102),Z6174,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z2957 121),Z7155,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4690 u63 63) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1248 57),Z5596,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2248,(R (R Z6362 u18 18) u28 28),Z2248,Z2248⟩,⟨Z3355,(R (R (R Z7517 u18 18) u40 40) u104 104),Z3355,Z3355⟩⟩,⟨⟨Z663,(R Z5022 u107 107),Z663,Z663⟩,⟨(R Z1547 u90 90),(R (R Z5782 u63 63) u127 127),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u121 Z2541 121),(R Z6564 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3591,(R (R Z7771 u40 40) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,Z5215,Z909,Z909⟩,⟨Z1773,Z6036,Z1773,Z1773⟩,⟨Z2741,(R (R Z6874 u40 40) u104 104),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4419 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1113,(R (R Z5472 u63 63) u127 127),Z1113,Z1113⟩,⟨(R u71 Z2016 71),(R (R Z6214 u40 40) u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3033 57),(R (R Z7243 u40 40) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4914 u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1360,Z5632,Z1360,Z1360⟩,⟨(R Z2289 u107 107),Z6404,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3425,(R Z7564 u18 18),Z3425,Z3425⟩⟩,⟨⟨(R Z701 u110 110),Z5042,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1601 u127 127),(R Z5805 u107 107),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R Z2586 u18 18) u58 58),Z6620,(R (R Z2586 u18 18) u58 58),(R (R Z2586 u18 18) u58 58)⟩,⟨Z3645,(R (R Z7824 u40 40) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4055,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z943,Z5273,Z943,Z943⟩,⟨Z1822,(R (R Z6084 u40 40) u104 104),Z1822,Z1822⟩,⟨(R u120 Z2852 120),(R Z6950 u18 18),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4559 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),(R (R Z5502 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2145,Z6264,Z2145,Z2145⟩,⟨(R Z3120 u128 128),(R (R Z7302 u40 40) u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z588 76),Z4956,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1388,(R Z5680 u109 109),Z1388,Z1388⟩,⟨Z2401,(R Z6454 u28 28),Z2401,Z2401⟩,⟨Z3498,Z7676,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z736 71),(R Z5095 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1643,Z5838,Z1643,Z1643⟩,⟨Z2643,(R (R Z6678 u40 40) u104 104),Z2643,Z2643⟩,Z3722⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4159 u84 84) u109 109),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1027,Z5308,Z1027,Z1027⟩,⟨Z1860,(R Z6132 u28 28),Z1860,Z1860⟩,⟨(R u57 Z2941 57),(R (R Z7063 u40 40) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1203,(R Z5557 u107 107),Z1203,Z1203⟩,⟨(R Z2188 u110 110),Z6320,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3318,(R (R (R Z7448 u28 28) u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z620,Z4987,Z620,Z620⟩,⟨(R Z1472 u30 30),(R Z5755 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6520,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3534,(R Z7739 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z782,(R Z5131 u84 84),Z782,Z782⟩,⟨(R u65 Z1700 65),(R (R Z5871 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,Z6745,Z2666,Z2666⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z833 u18 18),(R (R (R Z5177 u63 63) u84 84) u127 127),(R Z833 u18 18),(R Z833 u18 18)⟩,⟨Z1753,Z6004,Z1753,Z1753⟩,⟨(R u120 Z2709 120),(R Z6841 u28 28),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u102 Z288 102),Z4342,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1079,(R Z5445 u107 107),Z1079,Z1079⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z6182,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2961 121),(R (R Z7165 u40 40) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4715,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1279 121),Z5610,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2256,(R Z6372 u18 18),Z2256,Z2256⟩,⟨Z3375,(R (R (R (R Z7526 u18 18) u28 28) u40 40) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z676 u30 30),(R Z5027 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1564,(R (R Z5789 u107 107) u109 109),Z1564,Z1564⟩,⟨(R u121 Z2548 121),Z6576,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,Z7780,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5221 u63 63) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1791,(R Z6048 u18 18),Z1791,Z1791⟩,⟨(R Z2766 u118 118),(R Z6887 u18 18),(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4467 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1124 u118 118),(R Z5479 u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2022 71),Z6224,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3059 121),Z7258,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z576 76),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1369,(R (R Z5646 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2308,Z6416,Z2308,Z2308⟩,⟨Z3445,(R Z7594 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z705,Z5047,Z705,Z705⟩,⟨(R Z1605 u127 127),(R (R (R Z5813 u63 63) u107 107) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2607 u118 118),Z6638,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3656,(R (R Z7843 u40 40) u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4088 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z966 u84 84),(R Z5280 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1832,Z6104,Z1832,Z1832⟩,⟨(R u120 Z2858 120),(R (R Z6966 u40 40) u104 104),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4583,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),(R Z5513 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2157 u58 58),Z6280,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7333 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z592 76),Z4960,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1392,Z5689,Z1392,Z1392⟩,⟨(R Z2425 u63 63),Z6468,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3509,(R Z7693 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z745 71),(R Z5100 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1655 u128 128),Z5845,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2649,Z6692,Z2649,Z2649⟩,Z3739⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4171 u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1047,Z5419,Z1047,Z1047⟩,⟨(R Z1867 u104 104),Z6142,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u57 Z2945 57),(R (R Z7085 u18 18) u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4643 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u120 Z1212 120),Z5570,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2202,(R (R Z6330 u40 40) u104 104),Z2202,Z2202⟩,⟨Z3322,(R (R Z7469 u40 40) u104 104),Z3322,Z3322⟩⟩,⟨⟨Z626,(R Z4993 u107 107),Z626,Z626⟩,⟨Z1490,(R Z5762 u109 109),Z1490,Z1490⟩,⟨(R (R Z2503 u110 110) u128 128),Z6532,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3550,(R (R (R Z7749 u28 28) u40 40) u104 104),Z3550,Z3550⟩⟩,⟨⟨Z788,(R (R (R Z5137 u63 63) u84 84) u127 127),Z788,Z788⟩,⟨Z1706,Z5962,Z1706,Z1706⟩,⟨Z2674,Z6767,Z2674,Z2674⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),(R Z5185 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1757 102),Z6014,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2723,(R (R Z6851 u40 40) u104 104),Z2723,Z2723⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4367 u63 63) u127 127),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1101 u18 18) u30 30),(R (R Z5453 u63 63) u127 127),(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R Z6194 u28 28),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7176,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z493,(R (R Z4720 u63 63) u127 127),Z493,Z493⟩,⟨(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R (R Z5617 u107 107) u109 109),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58)⟩,⟨(R u76 Z2281 76),(R (R (R Z6382 u18 18) u40 40) u104 104),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3384,(R Z7536 u18 18),Z3384,Z3384⟩⟩,⟨⟨Z680,(R Z5031 u109 109),Z680,Z680⟩,⟨(R Z1579 u63 63),(R (R Z5794 u107 107) u109 109),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2561,Z6592,Z2561,Z2561⟩,⟨Z3614,Z7791,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z922,Z5231,Z922,Z922⟩,⟨(R Z1813 u107 107),Z6060,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 Z2777 62),(R Z6918 u18 18),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4486,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1128 u118 118),(R (R (R Z5487 u63 63) u109 109) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u57 Z2089 57),Z6236,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7273 u40 40) u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4929 u109 109),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1374,Z5665,Z1374,Z1374⟩,⟨Z2320,(R (R Z6432 u40 40) u104 104),Z2320,Z2320⟩,⟨Z3454,(R (R Z7607 u40 40) u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5056 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5821 u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z6652,Z2613,Z2613⟩,⟨Z3708,Z7849,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4117 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,(R (R (R Z5291 u63 63) u109 109) u127 127),Z976,Z976⟩,⟨(R Z1839 u40 40),(R Z6114 u18 18),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R Z7011 u40 40) u104 104),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4594 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),Z5528,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2162 u58 58),(R Z6294 u18 18),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7366,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4965 u63 63) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u76 Z1430 76),Z5696,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6488,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3519,Z7715,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5107 u84 84) u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1659,(R (R Z5852 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2657,Z6702,Z2657,Z2657⟩,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4199,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1053,Z5424,Z1053,Z1053⟩,⟨Z1871,(R (R Z6151 u40 40) u104 104),Z1871,Z1871⟩,⟨(R u121 Z2949 121),(R (R Z7123 u40 40) u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1224 120),Z5577,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2210,Z6338,Z2210,Z2210⟩,⟨Z3331,(R (R Z7481 u40 40) u104 104),Z3331,Z3331⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z5001 u63 63) u127 127),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1498,Z5770,Z1498,Z1498⟩,⟨Z2507,(R Z6544 u28 28),Z2507,Z2507⟩,⟨Z3568,(R (R (R Z7754 u28 28) u40 40) u104 104),Z3568,Z3568⟩⟩,⟨⟨(R u76 Z795 76),(R Z5152 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1732,Z5972,Z1732,Z1732⟩,⟨Z2681,(R (R Z6788 u40 40) u104 104),Z2681,Z2681⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3809,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z800,(R (R Z5158 u84 84) u107 107),Z800,Z800⟩,⟨(R u102 Z1743 102),Z5984,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2695,(R (R Z6813 u40 40) u104 104),Z2695,Z2695⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4247,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1067,(R (R Z5430 u63 63) u127 127),Z1067,Z1067⟩,⟨(R Z1895 u38 38),Z6164,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2954 121),(R (R Z7140 u40 40) u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4670 u63 63) u127 127),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5588,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2244,(R Z6354 u18 18),Z2244,Z2244⟩,⟨Z3351,(R (R Z7502 u18 18) u28 28),Z3351,Z3351⟩⟩,⟨⟨Z653,Z5019,Z653,Z653⟩,⟨(R u126 Z1541 126),Z5777,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2525 57),(R Z6556 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3575,(R Z7763 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3862,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z856 65),Z5209,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1767,Z6024,Z1767,Z1767⟩,⟨Z2735,Z6865,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z314 7),Z4399,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1107,Z5468,Z1107,Z1107⟩,⟨(R u7 Z1995 7),Z6206,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3021 57),(R (R (R Z7210 u18 18) u40 40) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z519,(R Z4911 u84 84),Z519,Z519⟩,⟨Z1355,(R Z5628 u109 109),Z1355,Z1355⟩,⟨(R u76 Z2286 76),(R Z6394 u18 18),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3415,(R (R (R Z7559 u18 18) u40 40) u104 104),Z3415,Z3415⟩⟩,⟨⟨Z692,Z5037,Z692,Z692⟩,⟨Z1590,(R Z5800 u107 107),Z1590,Z1590⟩,⟨(R (R Z2582 u18 18) u58 58),(R (R Z6612 u40 40) u104 104),(R (R Z2582 u18 18) u58 58),(R (R Z2582 u18 18) u58 58)⟩,⟨Z3620,(R (R Z7809 u40 40) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3939 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z940,(R (R Z5257 u63 63) u127 127),Z940,Z940⟩,⟨Z1818,Z6076,Z1818,Z1818⟩,⟨(R Z2848 u56 56),(R Z6936 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4554 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),Z5494,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z6252,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3117,(R Z7293 u18 18),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4936 u63 63) u127 127),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1381,(R Z5676 u107 107),Z1381,Z1381⟩,⟨(R u62 Z2360 62),Z6444,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3471,(R Z7644 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z723 7),(R Z5088 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1637,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1637,Z1637⟩,⟨Z2635,Z6672,Z2635,Z2635⟩,Z3716⟩⟩,⟨⟨⟨Z157,(R Z4151 u84 84),Z157,Z157⟩,⟨(R (R Z994 u18 18) u28 28),Z5301,(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨Z1854,Z6126,Z1854,Z1854⟩,⟨(R u57 Z2938 57),(R (R Z7048 u40 40) u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z387,(R Z4602 u107 107),Z387,Z387⟩,⟨(R u71 Z1175 71),(R (R Z5550 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2185 u110 110),(R Z6310 u28 28),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u126 Z3206 126),(R (R Z7418 u40 40) u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z606,Z4979,Z606,Z606⟩,⟨Z1461,(R (R Z5707 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2461,(R (R Z6514 u40 40) u104 104),Z2461,Z2461⟩,⟨Z3530,(R (R (R Z7736 u28 28) u40 40) u104 104),Z3530,Z3530⟩⟩,⟨⟨Z778,(R (R Z5119 u84 84) u109 109),Z778,Z778⟩,⟨(R u65 Z1694 65),(R (R Z5862 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2663,(R (R Z6726 u40 40) u104 104),Z2663,Z2663⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z808,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z808,Z808⟩,⟨(R u102 Z1750 102),Z5996,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u120 Z2703 120),(R (R Z6834 u40 40) u104 104),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R Z269 u38 38),Z4322,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1074,Z5441,Z1074,Z1074⟩,⟨(R u102 Z1903 102),Z6176,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2958 121),(R (R Z7158 u40 40) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4691 u63 63) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1274 121),(R (R Z5597 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2250,(R (R Z6363 u18 18) u28 28),Z2250,Z2250⟩,⟨Z3357,(R Z7518 u18 18),Z3357,Z3357⟩⟩,⟨⟨Z665,(R Z5023 u107 107),Z665,Z665⟩,⟨Z1553,Z5784,Z1553,Z1553⟩,⟨(R u121 Z2542 121),(R Z6568 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3594,(R (R Z7777 u40 40) u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5216,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1787,Z6040,Z1787,Z1787⟩,⟨Z2744,(R (R Z6875 u40 40) u104 104),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z319 71),(R Z4434 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1114,(R (R Z5473 u107 107) u109 109),Z1114,Z1114⟩,⟨(R u71 Z2018 71),(R (R Z6216 u40 40) u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3034 57),(R (R (R Z7252 u28 28) u40 40) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4915 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1363 u28 28),Z5636,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2297,Z6408,Z2297,Z2297⟩,⟨Z3427,(R Z7588 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z702 u110 110),Z5043,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1602 u127 127),(R (R (R Z5806 u63 63) u107 107) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2589,Z6632,Z2589,Z2589⟩,⟨Z3647,(R (R Z7825 u40 40) u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4083,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,Z5275,Z958,Z958⟩,⟨Z1826,Z6092,Z1826,Z1826⟩,⟨(R u120 Z2854 120),(R Z6953 u18 18),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z336 7),Z4562,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),(R (R Z5505 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2149,Z6268,Z2149,Z2149⟩,⟨Z3121,(R Z7314 u18 18),Z3121,Z3121⟩⟩,⟨⟨(R u76 Z589 76),(R Z4957 u107 107),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1389,(R (R (R Z5686 u63 63) u109 109) u127 127),Z1389,Z1389⟩,⟨Z2402,(R Z6456 u28 28),Z2402,Z2402⟩,⟨Z3501,(R Z7688 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z739 71),(R Z5096 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1646,Z5839,Z1646,Z1646⟩,⟨Z2645,(R (R Z6680 u40 40) u104 104),Z2645,Z2645⟩,Z3733⟩⟩,⟨⟨⟨Z164,(R Z4162 u84 84),Z164,Z164⟩,⟨Z1032,(R (R Z5309 u63 63) u127 127),Z1032,Z1032⟩,⟨Z1864,Z6136,Z1864,Z1864⟩,⟨(R u57 Z2942 57),(R Z7068 u18 18),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1205 u56 56),(R (R (R Z5558 u63 63) u107 107) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2194,Z6322,Z2194,Z2194⟩,⟨Z3319,(R Z7449 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z621,Z4989,Z621,Z621⟩,⟨Z1476,(R Z5757 u107 107),Z1476,Z1476⟩,⟨(R (R Z2480 u40 40) u64 64),Z6524,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3545,(R Z7741 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R Z783 u12 12),(R Z5132 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1701 65),Z5956,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2668,Z6757,Z2668,Z2668⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3839,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z840 65),(R Z5178 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1754,Z6008,Z1754,Z1754⟩,⟨(R Z2716 u84 84),(R (R (R Z6843 u28 28) u40 40) u104 104),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u102 Z289 102),Z4347,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1092,Z5447,Z1092,Z1092⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6184,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u121 Z2962 121),(R (R Z7166 u40 40) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4717 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1280 121),Z5613,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2259,(R Z6374 u18 18),Z2259,Z2259⟩,⟨Z3376,(R (R Z7527 u18 18) u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z5028 u63 63) u107 107) u127 127),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1574,(R (R Z5790 u107 107) u109 109),Z1574,Z1574⟩,⟨(R u121 Z2550 121),Z6580,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3610,(R (R Z7787 u40 40) u104 104),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5222,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1792,Z6050,Z1792,Z1792⟩,⟨(R Z2767 u118 118),(R Z6891 u28 28),(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨(R u71 Z324 71),Z4474,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1125 u118 118),(R (R (R Z5480 u63 63) u107 107) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2023 71),Z6226,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7261,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u76 Z577 76),Z4922,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1370,(R (R Z5649 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2310,Z6422,Z2310,Z2310⟩,⟨Z3447,Z7601,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5050 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1606,Z1606⟩,⟨(R Z2608 u118 118),Z6642,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3663,(R (R Z7844 u40 40) u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4091 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z967 u84 84),(R Z5283 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1833,Z6108,Z1833,Z1833⟩,⟨Z2863,(R (R Z6987 u40 40) u104 104),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4586 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),Z5517,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2159 u58 58),Z6284,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7337,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z593 76),Z4961,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1393,Z5691,Z1393,Z1393⟩,⟨(R Z2427 u63 63),Z6472,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3512,Z7701,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1656 u128 128),(R (R Z5846 u63 63) u127 127),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2651,Z6694,Z2651,Z2651⟩,Z3741⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1049,Z5421,Z1049,Z1049⟩,⟨Z1868,Z6144,Z1868,Z1868⟩,⟨(R u57 Z2946 57),(R (R (R Z7090 u18 18) u40 40) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4645 u63 63) u109 109) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 Z1217 120),(R (R Z5571 u63 63) u127 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2204,(R (R Z6332 u40 40) u104 104),Z2204,Z2204⟩,⟨Z3323,Z7471,Z3323,Z3323⟩⟩,⟨⟨Z628,Z4995,Z628,Z628⟩,⟨Z1495,(R Z5766 u109 109),Z1495,Z1495⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z6534 u28 28),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3563,(R Z7750 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5148 u84 84) u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1712,Z5964,Z1712,Z1712⟩,⟨Z2675,(R (R Z6774 u40 40) u104 104),Z2675,Z2675⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1758,Z6016,Z1758,Z1758⟩,⟨Z2725,Z6852,Z2725,Z2725⟩⟩,⟨⟨(R u102 Z293 102),Z4375,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R Z1102 u18 18) u30 30),(R Z5464 u107 107),(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,⟨Z1977,(R Z6196 u28 28),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7179,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4730 u63 63) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R Z5618 u107 107),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨Z2282,(R (R (R Z6384 u18 18) u40 40) u104 104),Z2282,Z2282⟩,⟨Z3385,(R (R (R Z7547 u18 18) u40 40) u104 104),Z3385,Z3385⟩⟩,⟨⟨Z683,(R Z5032 u109 109),Z683,Z683⟩,⟨Z1580,(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),Z1580,Z1580⟩,⟨Z2563,Z6594,Z2563,Z2563⟩,⟨Z3615,Z7794,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z924,(R (R Z5234 u63 63) u127 127),Z924,Z924⟩,⟨Z1814,(R Z6062 u28 28),Z1814,Z1814⟩,⟨(R u62 Z2781 62),Z6920,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4494,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,Z5488,Z1129,Z1129⟩,⟨(R u57 Z2091 57),(R Z6238 u18 18),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7275,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z581 76),Z4930,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1375,Z5667,Z1375,Z1375⟩,⟨Z2321,Z6434,Z2321,Z2321⟩,⟨Z3456,(R (R Z7613 u40 40) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z716 7),(R Z5058 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5822 u63 63) u109 109) u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2619,(R (R Z6656 u40 40) u104 104),Z2619,Z2619⟩,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4118 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z977,Z5292,Z977,Z977⟩,⟨Z1846,(R Z6116 u18 18),Z1846,Z1846⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R Z7017 u40 40) u104 104),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4596 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1169 71),(R (R Z5531 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2166,(R Z6296 u18 18),Z2166,Z2166⟩,⟨(R u62 Z3181 62),(R (R Z7378 u40 40) u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4971 u109 109),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u76 Z1439 76),(R (R Z5697 u63 63) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6492,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3522,(R (R Z7723 u40 40) u104 104),Z3522,Z3522⟩⟩,⟨⟨Z754,(R Z5111 u84 84),Z754,Z754⟩,⟨(R u1 Z1663 1),Z5855,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,Z6704,Z2658,Z2658⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4206,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,Z5425,Z1054,Z1054⟩,⟨Z1885,(R (R Z6152 u40 40) u104 104),Z1885,Z1885⟩,⟨(R u121 Z2950 121),(R Z7129 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4650,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1228 120),(R (R Z5580 u63 63) u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2212,Z6340,Z2212,Z2212⟩,⟨Z3333,Z7483,Z3333,Z3333⟩⟩,⟨⟨(R Z649 u109 109),(R Z5012 u107 107),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1499,Z5772,Z1499,Z1499⟩,⟨(R u57 Z2509 57),(R Z6548 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3569,(R (R (R Z7759 u28 28) u40 40) u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u76 Z796 76),(R Z5153 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1735 u38 38),(R Z5974 u18 18),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2682,(R Z6799 u18 18),Z2682,Z2682⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3820,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z802 76),(R (R Z5159 u84 84) u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u102 Z1744 102),Z5988,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u120 Z2697 120),Z6816,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4251 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1070,Z5431,Z1070,Z1070⟩,⟨Z1897,Z6168,Z1897,Z1897⟩,⟨(R u121 Z2955 121),(R (R Z7147 u40 40) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4671 u63 63) u127 127),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5590 u109 109),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2245,(R Z6356 u18 18),Z2245,Z2245⟩,⟨Z3352,(R Z7506 u18 18),Z3352,Z3352⟩⟩,⟨⟨Z654,(R (R Z5020 u63 63) u127 127),Z654,Z654⟩,⟨(R u126 Z1542 126),(R (R Z5778 u63 63) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2535 121),(R Z6558 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3579,(R Z7765 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3863,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z859,Z5212,Z859,Z859⟩,⟨Z1770,Z6028,Z1770,Z1770⟩,⟨Z2738,Z6866,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z316 7),Z4405,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1108,Z5469,Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z6208,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),Z7224,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4912 u84 84) u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1358,(R Z5630 u109 109),Z1358,Z1358⟩,⟨(R u76 Z2287 76),(R Z6396 u18 18),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3422,(R Z7561 u18 18),Z3422,Z3422⟩⟩,⟨⟨Z695,Z5040,Z695,Z695⟩,⟨Z1591,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1591,Z1591⟩,⟨(R (R Z2584 u18 18) u58 58),Z6614,(R (R Z2584 u18 18) u58 58),(R (R Z2584 u18 18) u58 58)⟩,⟨Z3632,(R (R Z7810 u40 40) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4050 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z941,(R Z5269 u109 109),Z941,Z941⟩,⟨Z1820,Z6080,Z1820,Z1820⟩,⟨(R (R Z2849 u56 56) u63 63),(R (R Z6941 u40 40) u104 104),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4555 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),Z5495,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z6256 u28 28),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R Z3118 u128 128),Z7295,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u76 Z586 76),Z4952,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1384,(R Z5678 u107 107),Z1384,Z1384⟩,⟨(R u62 Z2364 62),Z6448,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3472,(R Z7645 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z725 7),(R Z5092 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1638,(R (R (R Z5834 u63 63) u109 109) u127 127),Z1638,Z1638⟩,⟨Z2637,(R (R Z6674 u40 40) u104 104),Z2637,Z2637⟩,Z3718⟩⟩,⟨⟨⟨Z160,(R (R Z4154 u84 84) u107 107),Z160,Z160⟩,⟨(R (R Z996 u18 18) u28 28),(R (R Z5302 u63 63) u127 127),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨Z1858,Z6128,Z1858,Z1858⟩,⟨(R u57 Z2939 57),(R Z7054 u18 18),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4603 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,(R (R Z5551 u107 107) u109 109),Z1182,Z1182⟩,⟨Z2186,(R Z6312 u28 28),Z2186,Z2186⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),Z7421,(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨Z609,(R Z4983 u109 109),Z609,Z609⟩,⟨(R Z1469 u30 30),(R (R Z5753 u107 107) u109 109),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2475 u40 40) u64 64),(R (R Z6516 u40 40) u104 104),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3531,(R Z7737 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R Z779 u12 12),(R Z5125 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1695 65),(R (R Z5865 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2664,(R Z6738 u28 28),Z2664,Z2664⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,(R Z5172 u84 84),Z811,Z811⟩,⟨(R u102 Z1751 102),Z5998,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u120 Z2704 120),(R Z6839 u28 28),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R Z270 u38 38),Z4330,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1075,(R (R Z5442 u63 63) u127 127),Z1075,Z1075⟩,⟨(R Z1923 u109 109),(R Z6178 u18 18),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u121 Z2959 121),(R (R Z7163 u40 40) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z473,(R (R Z4706 u63 63) u127 127),Z473,Z473⟩,⟨(R u121 Z1276 121),(R Z5608 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2253,(R (R Z6364 u18 18) u28 28),Z2253,Z2253⟩,⟨Z3372,(R (R Z7523 u18 18) u28 28),Z3372,Z3372⟩⟩,⟨⟨Z667,(R Z5024 u107 107),Z667,Z667⟩,⟨Z1554,(R (R Z5785 u63 63) u127 127),Z1554,Z1554⟩,⟨(R u121 Z2544 121),Z6570,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3595,Z7778,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5217,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1788,Z6044,Z1788,Z1788⟩,⟨Z2745,(R (R Z6876 u40 40) u104 104),Z2745,Z2745⟩⟩,⟨⟨(R u71 Z320 71),Z4453,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1116,(R Z5474 u107 107),Z1116,Z1116⟩,⟨(R u71 Z2019 71),Z6220,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),(R Z7253 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4917 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1364 u28 28),(R (R Z5637 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2299,(R Z6410 u28 28),Z2299,Z2299⟩,⟨Z3428,(R (R (R Z7592 u28 28) u40 40) u104 104),Z3428,Z3428⟩⟩,⟨⟨(R Z703 u110 110),Z5045,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1603 u127 127),(R (R (R Z5810 u63 63) u107 107) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2596,(R (R Z6634 u40 40) u104 104),Z2596,Z2596⟩,⟨Z3649,Z7827,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4086 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z961,(R (R Z5276 u63 63) u127 127),Z961,Z961⟩,⟨Z1827,Z6096,Z1827,Z1827⟩,⟨(R u120 Z2855 120),(R (R (R Z6954 u18 18) u40 40) u104 104),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4567,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),(R (R Z5508 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,Z6272,Z2151,Z2151⟩,⟨(R Z3123 u128 128),Z7320,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4958 u109 109),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1390,Z5687,Z1390,Z1390⟩,⟨Z2406,Z6460,Z2406,Z2406⟩,⟨Z3503,(R Z7689 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z740 71),(R Z5097 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1649,Z5841,Z1649,Z1649⟩,⟨Z2646,(R (R Z6684 u40 40) u104 104),Z2646,Z2646⟩,Z3735⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4166 u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1044,(R (R Z5312 u63 63) u127 127),Z1044,Z1044⟩,⟨(R Z1865 u104 104),Z6138,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u57 Z2943 57),(R Z7072 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4620 u63 63) u107 107) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1206 u56 56),(R Z5562 u109 109),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2196,Z6324,Z2196,Z2196⟩,⟨Z3320,(R (R Z7456 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z623,(R (R Z4990 u63 63) u127 127),Z623,Z623⟩,⟨Z1481,(R Z5759 u107 107),Z1481,Z1481⟩,⟨Z2487,Z6526,Z2487,Z2487⟩,⟨Z3547,(R (R (R Z7743 u28 28) u40 40) u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z785 76),(R Z5133 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1703 65),Z5958,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2669,(R (R Z6759 u40 40) u104 104),Z2669,Z2669⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3840,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),(R Z5181 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1755 102),(R (R Z6010 u40 40) u104 104),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2719,(R Z6844 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z290,Z4350,Z290,Z290⟩,⟨(R (R Z1097 u18 18) u30 30),Z5449,(R (R Z1097 u18 18) u30 30),(R (R Z1097 u18 18) u30 30)⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z6188,(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2963 121),Z7167,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z484,(R (R Z4718 u63 63) u127 127),Z484,Z484⟩,⟨(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),Z5615,(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨Z2279,(R Z6376 u18 18),Z2279,Z2279⟩,⟨Z3378,(R (R Z7529 u18 18) u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z678 u30 30),(R Z5029 u109 109),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1577 u63 63),(R (R Z5791 u107 107) u109 109),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2551 121),(R (R Z6584 u40 40) u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3612,(R (R Z7788 u40 40) u104 104),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,Z5225,Z917,Z917⟩,⟨Z1794,Z6052,Z1794,Z1794⟩,⟨(R Z2769 u118 118),(R (R Z6896 u40 40) u104 104),(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R u71 Z325 71),Z4475,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1126 u118 118),(R Z5481 u109 109),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2083,Z6228,Z2083,Z2083⟩,⟨Z3071,Z7262,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z578 76),Z4923,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1372,(R (R Z5652 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2316,Z6424,Z2316,Z2316⟩,⟨Z3451,Z7602,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z710 7),Z5052,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,(R Z5817 u109 109),Z1614,Z1614⟩,⟨(R Z2611 u118 118),Z6644,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3668,(R (R Z7845 u40 40) u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4099,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z968 u84 84),(R (R (R Z5284 u63 63) u107 107) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1834,Z6110,Z1834,Z1834⟩,⟨(R Z2877 u127 127),(R Z6992 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4587 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1163 71),(R (R Z5520 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2160 u58 58),Z6288,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7353 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z594 76),Z4962,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u76 Z1426 76),(R (R Z5692 u63 63) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R Z6476 u40 40) u104 104),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3515,(R (R Z7707 u40 40) u104 104),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z748 71),(R Z5105 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1657 u128 128),Z5848,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2652,Z6695,Z2652,Z2652⟩,Z3754⟩⟩,⟨⟨⟨Z194,(R (R (R Z4187 u63 63) u84 84) u127 127),Z194,Z194⟩,⟨Z1050,(R Z5422 u107 107),Z1050,Z1050⟩,⟨(R Z1869 u104 104),Z6148,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u57 Z2947 57),(R (R Z7102 u40 40) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1222,Z5572,Z1222,Z1222⟩,⟨Z2207,Z6334,Z2207,Z2207⟩,⟨Z3324,Z7472,Z3324,Z3324⟩⟩,⟨⟨Z631,Z4997,Z631,Z631⟩,⟨Z1496,(R (R (R Z5767 u63 63) u109 109) u127 127),Z1496,Z1496⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6536 u28 28),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3564,(R Z7751 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z5149 u84 84) u109 109),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1714,Z5968,Z1714,Z1714⟩,⟨Z2676,Z6780,Z2676,Z2676⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1762,Z6018,Z1762,Z1762⟩,⟨Z2729,Z6853,Z2729,Z2729⟩⟩,⟨⟨Z294,Z4383,Z294,Z294⟩,⟨Z1103,(R Z5465 u109 109),Z1103,Z1103⟩,⟨(R u7 Z1990 7),Z6200,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7192 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4731 u63 63) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1341,(R Z5623 u107 107),Z1341,Z1341⟩,⟨(R u76 Z2283 76),(R Z6386 u18 18),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3386,(R Z7550 u18 18),Z3386,Z3386⟩⟩,⟨⟨Z686,(R Z5034 u109 109),Z686,Z686⟩,⟨Z1581,(R Z5796 u107 107),Z1581,Z1581⟩,⟨Z2566,Z6596,Z2566,Z2566⟩,⟨Z3616,(R (R Z7798 u40 40) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3903 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z926,(R (R Z5246 u63 63) u127 127),Z926,Z926⟩,⟨(R Z1815 u107 107),(R Z6064 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 Z2790 62),(R Z6922 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4510 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),Z5489,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2093 57),(R Z6240 u18 18),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7283 u40 40) u104 104),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z582 76),Z4931,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1376,Z5670,Z1376,Z1376⟩,⟨(R u62 Z2351 62),Z6436,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3458,Z7616,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z719 7),(R Z5067 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5826 u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2623,Z6660,Z2623,Z2623⟩,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4119 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z980,Z5293,Z980,Z980⟩,⟨Z1847,Z6118,Z1847,Z1847⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R Z7027 u40 40) u104 104),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4598 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),Z5546,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2171,Z6300,Z2171,Z2171⟩,⟨(R u62 Z3191 62),Z7392,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z598 76),Z4975,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5700,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6500,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3524,(R (R Z7725 u40 40) u104 104),Z3524,Z3524⟩⟩,⟨⟨Z758,(R Z5113 u84 84),Z758,Z758⟩,⟨(R u1 Z1672 1),(R (R Z5856 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2660,Z6708,Z2660,Z2660⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4215,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1056,Z5426,Z1056,Z1056⟩,⟨Z1888,Z6154,Z1888,Z1888⟩,⟨(R u121 Z2951 121),(R Z7130 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z436,Z4651,Z436,Z436⟩,⟨(R Z1229 u84 84),Z5582,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2213,Z6344,Z2213,Z2213⟩,⟨Z3337,(R Z7494 u18 18),Z3337,Z3337⟩⟩,⟨⟨(R Z650 u109 109),Z5015,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u126 Z1530 126),(R (R Z5773 u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2512 57),(R (R (R Z6550 u28 28) u40 40) u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3570,(R (R (R Z7760 u28 28) u40 40) u104 104),Z3570,Z3570⟩⟩,⟨⟨(R u76 Z797 76),(R Z5155 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u102 Z1739 102),(R Z5976 u18 18),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2686,(R (R (R Z6801 u18 18) u40 40) u104 104),Z2686,Z2686⟩,Z3805⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36717 ok36717)
