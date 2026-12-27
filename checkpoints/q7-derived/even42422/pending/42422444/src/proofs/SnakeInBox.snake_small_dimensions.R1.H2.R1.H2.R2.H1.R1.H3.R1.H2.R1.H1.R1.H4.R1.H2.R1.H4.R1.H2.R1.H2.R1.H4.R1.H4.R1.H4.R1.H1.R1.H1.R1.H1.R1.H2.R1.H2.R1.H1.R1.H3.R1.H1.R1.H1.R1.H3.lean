import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s11007 : Store4 := (node (node (node (node (node (lf 286725) (lf 14027448519) (lf 125354795368476) (lf 286725)) (node (lf 1220745) (lf 123709622493385) (lf 123156845821996) (lf 1220745)) (node (lf 1400875) (lf 66527500755045) (lf 134702523547656) (lf 1400875)) (node (lf 4765294659) (lf 8121139304) (lf 4765294659) (lf 4765294659))) (node (node (lf 4630585349) (lf 123709085524113) (lf 136350985551916) (lf 4630585349)) (node (lf 1286173) (lf 15101305045) (lf 8486367067296275890234) (lf 1286173)) (node (lf 3154468903) (lf 7382777898) (lf 134701985955862) (lf 3154468903)) (node (lf 1035941177416278210) (lf 2007229) (lf 1035941177416278210) (lf 1035941177416278210))) (node (node (lf 112710479093893) (lf 48933972254741) (lf 119859653066816) (lf 112710479093893)) (node (lf 1302685) (lf 15101272273) (lf 125357211287616) (lf 1302685)) (node (lf 3355738132) (lf 7382630448) (lf 1103509463463952426) (lf 3355738132)) (node (lf 57729796874249) (lf 3326217) (lf 57729796874249) (lf 57729796874249))) (node (node (lf 1712273) (lf 135254427451590) (lf 136353669906516) (lf 1712273)) (node (lf 15235063971) (lf 9003074085041039229092) (lf 125358553464916) (lf 15235063971)) (node (lf 9224227824150619963546) (lf 1859763) (lf 134704670638148) (lf 9224227824150619963546)) (node (lf 119860593516738) (lf 3350935) (lf 119860593516738) (lf 119860593516738)))) (node (node (node (lf 1161964990027153412) (lf 14966972619) (lf 100066027552796) (lf 1161964990027153412)) (node (lf 1515657) (lf 16711885001) (lf 8412553067204515938358) (lf 1515657)) (node (lf 26941055131685) (lf 7047258185) (lf 1103500665089097736) (lf 26941055131685)) (node (lf 55530505183301) (lf 9445854497302812360888) (lf 55530505183301) (lf 55530505183301))) (node (node (lf 11074084997) (lf 1008921229322158224) (lf 116560447045686) (lf 11074084997)) (node (lf 86322065875085) (lf 14832738461) (lf 116560715481146) (lf 86322065875085)) (node (lf 4362477613) (lf 15906480301) (lf 134701180813348) (lf 4362477613)) (node (lf 57729259987013) (lf 9445858999802391134396) (lf 57729259987013) (lf 57729259987013))) (node (node (lf 1216014783430770704) (lf 1098999269854716114) (lf 123158724870216) (lf 1216014783430770704)) (node (lf 1843357) (lf 843875) (lf 116561655005256) (lf 1843357)) (node (lf 105015777091751) (lf 974899) (lf 1103490772168654896) (lf 105015777091751)) (node (lf 128106595147913) (lf 3244303) (lf 128106595147913) (lf 128106595147913))) (node (node (lf 1812127763) (lf 53332287332425) (lf 126458870415456) (lf 1812127763)) (node (lf 3020202019) (lf 1892455) (lf 126458467762266) (lf 3020202019)) (node (lf 12953559213) (lf 2007269) (lf 1103509465343000646) (lf 12953559213)) (node (lf 43985633050636) (lf 3260743) (lf 43985633050636) (lf 43985633050636)))) (node (node (node (lf 1335443) (lf 16040845519) (lf 109961632350236) (lf 1335443)) (node (lf 1269787) (lf 122610245001371) (lf 119858981978166) (lf 1269787)) (node (lf 6936768500368374268044) (lf 136904835915977) (lf 134702523580428) (lf 6936768500368374268044)) (node (lf 97926681079912863791333380) (lf 2056379) (lf 97926681079912863791333380) (lf 97926681079912863791333380))) (node (node (lf 1188989885118226436) (lf 1745107) (lf 126456051843126) (lf 1188989885118226436)) (node (lf 4228112407) (lf 15101321423) (lf 136351925076026) (lf 4228112407)) (node (lf 450611) (lf 1958094) (lf 1103512761596231716) (lf 450611)) (node (lf 57729259986953) (lf 3187075) (lf 57729259986953) (lf 57729259986953))) (node (node (lf 5435957261) (lf 1098999269854716052) (lf 116561923440716) (lf 5435957261)) (node (lf 2617548835) (lf 15369789635) (lf 136352864600136) (lf 2617548835)) (node (lf 16711622839) (lf 2023669) (lf 16443179076) (lf 16711622839)) (node (lf 1044949476249747592) (lf 3277079) (lf 1044949476249747592) (lf 1044949476249747592))) (node (node (lf 5704491029) (lf 14564368585) (lf 1867876) (lf 5704491029)) (node (lf 125355869642914) (lf 128108608413863) (lf 136354877866086) (lf 125355869642914)) (node (lf 106115691405495) (lf 7986798647) (lf 1103512764549021776) (lf 106115691405495)) (node (lf 1062970472298815628) (lf 3252619) (lf 1062970472298815628) (lf 1062970472298815628)))) (node (node (node (lf 1089541) (lf 6510223433) (lf 126454307012636) (lf 1089541)) (node (lf 102814874558611) (lf 15101305051) (lf 136351656640566) (lf 102814874558611)) (node (lf 8707709976289488437388) (lf 136355080093896) (lf 1103512759985618956) (lf 8707709976289488437388)) (node (lf 1468229558850879559) (lf 2105565) (lf 1468229558850879559) (lf 1468229558850879559))) (node (node (lf 1155085) (lf 1794259) (lf 119859250413626) (lf 1155085)) (node (lf 1564831) (lf 53332622901328) (lf 116561118134336) (lf 1564831)) (node (lf 12550824083) (lf 7449747505) (lf 1103496269055787046) (lf 12550824083)) (node (lf 57730333745221) (lf 3318163) (lf 57730333745221) (lf 57730333745221))) (node (node (lf 14026940557) (lf 16577716423) (lf 1671244) (lf 14026940557)) (node (lf 3615787041520735256611) (lf 57181383442500) (lf 126457528238156) (lf 3615787041520735256611)) (node (lf 32438948806682) (lf 2023651) (lf 134705745166440) (lf 32438948806682)) (node (lf 1663051) (lf 3227943) (lf 1663051) (lf 1663051))) (node (node (lf 14295408773) (lf 1843417) (lf 100067101294636) (lf 14295408773)) (node (lf 1324114369164197927) (lf 9076843046387410583718) (lf 1103466580228128776) (lf 1324114369164197927)) (node (lf 532542) (lf 2023655) (lf 666609715228344332) (lf 532542)) (node (lf 6375989319) (lf 102265050841116) (lf 6375989319) (lf 6375989319))))) (node (node (node (node (lf 548869) (lf 14966989007) (lf 126454307012636) (lf 548869)) (node (lf 1515669) (lf 15101272277) (lf 125355869110316) (lf 1515669)) (node (lf 3020251171) (lf 8121032807) (lf 134699301765128) (lf 3020251171)) (node (lf 15235375299) (lf 8121139288) (lf 15235375299) (lf 15235375299))) (node (node (lf 4630618117) (lf 1008921229322191048) (lf 1409068) (lf 4630618117)) (node (lf 1946370068) (lf 15101305037) (lf 8265042167208377647162) (lf 1946370068)) (node (lf 7449468967) (lf 6577274922) (lf 134705744510998) (lf 7449468967)) (node (lf 1646665) (lf 1941725) (lf 1646665) (lf 1646665))) (node (node (lf 112711552966797) (lf 48384216547396) (lf 1572928) (lf 112711552966797)) (node (lf 1843359) (lf 9445746397716005191888) (lf 126456722931776) (lf 1843359)) (node (lf 294932) (lf 6979977264) (lf 134702523875376) (lf 294932)) (node (lf 57730333745161) (lf 3195149) (lf 57730333745161) (lf 57730333745161))) (node (node (lf 14027202705) (lf 135254830153926) (lf 1736788) (lf 14027202705)) (node (lf 11476983971) (lf 1099005867797004452) (lf 126458065109076) (lf 11476983971)) (node (lf 9224218816401005428890) (lf 1728691) (lf 134705744511044) (lf 9224218816401005428890)) (node (lf 44535388921925) (lf 3227973) (lf 44535388921925) (lf 44535388921925)))) (node (node (node (lf 1204357) (lf 16040714443) (lf 102265050841116) (lf 1204357)) (node (lf 1777801) (lf 51683154083914) (lf 109963377180726) (lf 1777801)) (node (lf 26391299309604) (lf 8121032777) (lf 1103509461182251016) (lf 26391299309604)) (node (lf 55531042054213) (lf 9445854497302812229816) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 11074117765) (lf 1008921229187940496) (lf 119858981978166) (lf 11074117765)) (node (lf 8117414155484147122316) (lf 1826911) (lf 9150566947541339553850) (lf 8117414155484147122316)) (node (lf 11215908654132681342992) (lf 909415) (lf 1103490771363348516) (lf 11215908654132681342992)) (node (lf 40136939708425) (lf 17249018081) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 1695889) (lf 9003002018649834406036) (lf 125357748158536) (lf 1695889)) (node (lf 1843345) (lf 811075) (lf 119860189937736) (lf 1843345)) (node (lf 1107986675685277862) (lf 811059) (lf 1103496269726875696) (lf 1107986675685277862)) (node (lf 128107668971721) (lf 3260687) (lf 128107668971721) (lf 128107668971721))) (node (node (lf 945853788618653843) (lf 66526963769429) (lf 1835104) (lf 945853788618653843)) (node (lf 6778363941) (lf 61029808136231) (lf 136354072559706) (lf 6778363941)) (node (lf 12684992669) (lf 2007253) (lf 1103512763877933126) (lf 12684992669)) (node (lf 1062970472298815690) (lf 3293511) (lf 1062970472298815690) (lf 1062970472298815690)))) (node (node (node (lf 1597587) (lf 1712209) (lf 116558702215196) (lf 1597587)) (node (lf 50031738724379) (lf 9224371956933029675210) (lf 123157516910646) (lf 50031738724379)) (node (lf 8707709976289488486564) (lf 136904835899593) (lf 1103490769752735756) (lf 8707709976289488486564)) (node (lf 1468216364308684866) (lf 2105595) (lf 1468216364308684866) (lf 1468216364308684866))) (node (node (lf 145140366778372) (lf 14698586323) (lf 136351656640566) (lf 145140366778372)) (node (lf 6375596055) (lf 15101321375) (lf 112163071557696) (lf 6375596055)) (node (lf 483379) (lf 16040902862) (lf 1103478676869480486) (lf 483379)) (node (lf 48933703852101) (lf 3227907) (lf 48933703852101) (lf 48933703852101))) (node (node (lf 3288473609) (lf 14564352199) (lf 123158993305676) (lf 3288473609)) (node (lf 2886000675) (lf 15369789603) (lf 116561923440716) (lf 2886000675)) (node (lf 16711688377) (lf 2007267) (lf 134703463465030) (lf 16711688377)) (node (lf 1044953874296258696) (lf 3244315) (lf 1044953874296258696) (lf 1044953874296258696))) (node (node (lf 10537312403) (lf 16711885013) (lf 136354877866086) (lf 10537312403)) (node (lf 125355399856260) (lf 131407143297191) (lf 1103458883646619656) (lf 125355399856260)) (node (lf 105565935550622) (lf 16712130791) (lf 1103509466550960216) (lf 105565935550622)) (node (lf 5436465223) (lf 3187075) (lf 5436465223) (lf 5436465223)))) (node (node (node (lf 872488965) (lf 114912858317001) (lf 136349911810076) (lf 872488965)) (node (lf 120407060603027) (lf 14832853205) (lf 7379562422871689527354) (lf 120407060603027)) (node (lf 3288719399) (lf 136355080077512) (lf 1103496267847827476) (lf 3288719399)) (node (lf 13893181639) (lf 2105533) (lf 13893181639) (lf 13893181639))) (node (node (lf 9887652997286160605188) (lf 14698569923) (lf 136351925076026) (lf 9887652997286160605188)) (node (lf 1826975) (lf 6510329936) (lf 119859653066816) (lf 1826975)) (node (lf 3422855189) (lf 7047094321) (lf 1103509463195516966) (lf 3422855189)) (node (lf 48933166948361) (lf 3178761) (lf 48933166948361) (lf 48933166948361))) (node (node (lf 11879456905) (lf 1108007568621060294) (lf 119860995244116) (lf 11879456905)) (node (lf 11208532131) (lf 57181383442468) (lf 136353133035596) (lf 11208532131)) (node (lf 105015911211163) (lf 2023635) (lf 1103509464806129726) (lf 105015911211163)) (node (lf 6107537483) (lf 3309863) (lf 6107537483) (lf 6107537483))) (node (node (lf 954848892909928580) (lf 16711885001) (lf 112161729380396) (lf 954848892909928580)) (node (lf 12215181474) (lf 9076870067985174806694) (lf 1103472077786349576) (lf 12215181474)) (node (lf 532528) (lf 16577781943) (lf 532528) (lf 532528)) (node (lf 7449731143) (lf 109961632350236) (lf 7449731143) (lf 7449731143))))) (node (node (node (node (lf 548883) (lf 16040730831) (lf 136349911810076) (lf 548883)) (node (lf 12416360585) (lf 14564368585) (lf 126455380754476) (lf 12416360585)) (node (lf 11544125602) (lf 7047274569) (lf 1103490769484300296) (lf 11544125602)) (node (lf 46734412128323) (lf 8121024600) (lf 46734412128323) (lf 46734412128323))) (node (node (lf 2483200005) (lf 941365585509941392) (lf 102266795671606) (lf 2483200005)) (node (lf 1946370060) (lf 14832804045) (lf 109963645616186) (lf 1946370060)) (node (lf 7449600047) (lf 15906676941) (lf 1103473179177041956) (lf 7449600047)) (node (lf 44535120453701) (lf 1941693) (lf 44535120453701) (lf 44535120453701))) (node (node (lf 774704907479523460) (lf 48384216547348) (lf 112163608428616) (lf 774704907479523460)) (node (lf 1286289) (lf 6913040483) (lf 136352327729216) (lf 1286289)) (node (lf 1499191) (lf 974947) (lf 1103486374122078256) (lf 1499191)) (node (lf 119311039013063) (lf 3244301) (lf 119311039013063) (lf 119311039013063))) (node (node (lf 1543675923) (lf 135254830104774) (lf 1785946) (lf 1543675923)) (node (lf 15235113123) (lf 1099008066820260004) (lf 136353669906516) (lf 15235113123)) (node (lf 12685107373) (lf 9224480056518695862450) (lf 134706147213380) (lf 12685107373)) (node (lf 44535388872717) (lf 3162439) (lf 44535388872717) (lf 44535388872717)))) (node (node (node (lf 1335429) (lf 14966972615) (lf 8265006121918684200988) (lf 1335429)) (node (lf 1777849) (lf 51683154083866) (lf 112162400469046) (lf 1777849)) (node (lf 26391299260428) (lf 136904835916005) (lf 1103512759717183496) (lf 26391299260428)) (node (lf 55531042086981) (lf 9187586568371679461560) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 11074183301) (lf 1728595) (lf 123157516910646) (lf 11074183301)) (node (lf 2080595991) (lf 53332690034719) (lf 8412724206189379584058) (lf 2080595991)) (node (lf 12886352016) (lf 1958118) (lf 1103496268921569316) (lf 12886352016)) (node (lf 44535120453641) (lf 17249018049) (lf 44535120453641) (lf 44535120453641))) (node (node (lf 13825720464) (lf 1098997070630109332) (lf 136352864600136) (lf 13825720464)) (node (lf 1008911880251736208) (lf 811043) (lf 123158724870216) (lf 1008911880251736208)) (node (lf 1107989974220161190) (lf 679987) (lf 1103509463866605616) (lf 1107989974220161190)) (node (lf 128107668906121) (lf 3162391) (lf 128107668906121) (lf 128107668906121))) (node (node (lf 1220629) (lf 66526426865737) (lf 126459138850916) (lf 1220629)) (node (lf 125905692565667) (lf 131407277777095) (lf 125359358771296) (lf 125905692565667)) (node (lf 1564735) (lf 8121147495) (lf 1103509465611436106) (lf 1564735)) (node (lf 990906280989769868) (lf 3342663) (lf 990906280989769868) (lf 990906280989769868)))) (node (node (node (lf 1597603) (lf 5436448841) (lf 123155772080156) (lf 1597603)) (node (lf 10404224882845128286226) (lf 9224371956933029675162) (lf 125356540198966) (lf 10404224882845128286226)) (node (lf 8707655931444491223180) (lf 1117020816129425608) (lf 1103496267310956556) (lf 8707655931444491223180)) (node (lf 12027736546106405347394) (lf 2105589) (lf 12027736546106405347394) (lf 12027736546106405347394))) (node (node (lf 145140366835721) (lf 14295916739) (lf 1490998) (lf 145140366835721)) (node (lf 6375858207) (lf 14967070879) (lf 8265096213702441074752) (lf 6375858207)) (node (lf 12550856883) (lf 7449944145) (lf 134701315031078) (lf 12550856883)) (node (lf 57729796874309) (lf 3252619) (lf 57729796874309) (lf 57729796874309))) (node (node (lf 5435957257) (lf 14967054535) (lf 125358016593996) (lf 5435957257)) (node (lf 3422871587) (lf 1876069) (lf 119860458373196) (lf 3422871587)) (node (lf 136352328261814) (lf 2007251) (lf 134704134553680) (lf 136352328261814)) (node (lf 8560262142083443769480) (lf 3277083) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 14295408787) (lf 1777877) (lf 1884262) (lf 14295408787)) (node (lf 125355869642884) (lf 9076870068535266394310) (lf 1103463281693196296) (lf 125355869642884)) (node (lf 1581121) (lf 2040055) (lf 1103509466953613406) (lf 1581121)) (node (lf 5302214727) (lf 3219847) (lf 5302214727) (lf 5302214727)))) (node (node (node (lf 1409359877) (lf 123709085573321) (lf 125355869110316) (lf 1409359877)) (node (lf 120409073885339) (lf 14832853197) (lf 8265006138411358617658) (lf 120409073885339)) (node (lf 4228259887) (lf 7449698347) (lf 1103509461987557396) (lf 4228259887)) (node (lf 15503794375) (lf 2007277) (lf 15503794375) (lf 15503794375))) (node (node (lf 9887797121270329483268) (lf 14698569875) (lf 1523770) (lf 9887797121270329483268)) (node (lf 14966579355) (lf 6510280784) (lf 9150593972437638709312) (lf 14966579355)) (node (lf 409636) (lf 7382827088) (lf 1103512761730449446) (lf 409636)) (node (lf 57729259970569) (lf 3211529) (lf 57729259970569) (lf 57729259970569))) (node (node (lf 14026940553) (lf 122060287918278) (lf 125358553464916) (lf 14026940553)) (node (lf 11476967587) (lf 55531914428452) (lf 119860995244116) (lf 11476967587)) (node (lf 9224227824150620029098) (lf 2023603) (lf 134703462531140) (lf 9224227824150620029098)) (node (lf 120410282221763) (lf 3326247) (lf 120410282221763) (lf 120410282221763))) (node (node (lf 152834129715218) (lf 1777865) (lf 116559775957036) (lf 152834129715218)) (node (lf 15436406946) (lf 1908841) (lf 1103473177297993736) (lf 15436406946)) (node (lf 106115691389105) (lf 2023607) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449862223) (lf 116558702215196) (lf 7449862223) (lf 7449862223))))) (node (node (node (node (lf 548899) (lf 13893198023) (lf 1277980) (lf 548899)) (node (lf 14564139157) (lf 16711950553) (lf 7084387493895012302902) (lf 14564139157)) (node (lf 1417261) (lf 8121032805) (lf 1103496267042521096) (lf 1417261)) (node (lf 46734412161093) (lf 9445854497302812360920) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 4630814725) (lf 1008921229322190992) (lf 112162400469046) (lf 4630814725)) (node (lf 1946320908) (lf 14832803997) (lf 8265096210403906191418) (lf 1946320908)) (node (lf 1450033) (lf 15906676909) (lf 1103478676735262756) (lf 1450033)) (node (lf 48933166964805) (lf 1810621) (lf 48933166964805) (lf 48933166964805))) (node (node (lf 918828891648401540) (lf 46734747664404) (lf 116561655005256) (lf 918828891648401540)) (node (lf 1581213) (lf 827491) (lf 112163608428616) (lf 1581213)) (node (lf 531454995955236886) (lf 974931) (lf 134701986119728) (lf 531454995955236886)) (node (lf 128107132035271) (lf 3162383) (lf 128107132035271) (lf 128107132035271))) (node (node (lf 1812111379) (lf 1777753) (lf 125359358771296) (lf 1812111379)) (node (lf 1351717) (lf 1099008067021611172) (lf 123159932829786) (lf 1351717)) (node (lf 12685107357) (lf 2040053) (lf 1103496271203270726) (lf 12685107357)) (node (lf 43985633099844) (lf 3227975) (lf 43985633099844) (lf 43985633099844)))) (node (node (node (lf 1597573) (lf 16040714439) (lf 105563585773596) (lf 1597573)) (node (lf 118759605043336) (lf 50033282596890) (lf 116560447045686) (lf 118759605043336)) (node (lf 95119232770189) (lf 128108608659657) (lf 1103478675124649996) (lf 95119232770189)) (node (lf 46734412128261) (lf 2056411) (lf 46734412128261) (lf 46734412128261))) (node (node (lf 1188989885118226436) (lf 6107603027) (lf 125356540198966) (lf 1188989885118226436)) (node (lf 6375596059) (lf 15101321435) (lf 123157785346106) (lf 6375596059)) (node (lf 1466419) (lf 16040902862) (lf 1103509463061299236) (lf 1466419)) (node (lf 48933166964745) (lf 141303889002688) (lf 48933166964745) (lf 48933166964745))) (node (node (lf 1140957193) (lf 1098999269653364884) (lf 1638472) (lf 1140957193)) (node (lf 1335331) (lf 15504023779) (lf 126457259802696) (lf 1335331)) (node (lf 12953526455) (lf 64877763379250) (lf 1103512762401538096) (lf 12953526455)) (node (lf 1044953874766045382) (lf 3227927) (lf 1044953874766045382) (lf 1044953874766045382))) (node (node (lf 5704425491) (lf 66526963769417) (lf 136354743648356) (lf 5704425491)) (node (lf 94569074278532) (lf 131407277777063) (lf 136354475212896) (lf 94569074278532)) (node (lf 35738356244535) (lf 8121147447) (lf 1103509466014089296) (lf 35738356244535)) (node (lf 1062970472097464460) (lf 3285391) (lf 1062970472097464460) (lf 1062970472097464460)))) (node (node (node (lf 106663500726404) (lf 6510223437) (lf 125354795368476) (lf 106663500726404)) (node (lf 102815008792731) (lf 9224362949183415074970) (lf 126456051843126) (lf 102815008792731)) (node (lf 8707709976289488486540) (lf 136355080093924) (lf 1103509461450686476) (lf 8707709976289488486540)) (node (lf 1468229558448218178) (lf 2105581) (lf 1468229558448218178) (lf 1468229558448218178))) (node (node (lf 13490069641) (lf 14295916691) (lf 116560715481146) (lf 13490069641)) (node (lf 1302683) (lf 1008928926708908190) (lf 9150539929242110165056) (lf 1302683)) (node (lf 12550824099) (lf 7449944113) (lf 1103490771497566246) (lf 12550824099)) (node (lf 44535120437257) (lf 3260675) (lf 44535120437257) (lf 44535120437257))) (node (node (lf 1187981) (lf 14967005383) (lf 136353133035596) (lf 1187981)) (node (lf 6644097059) (lf 57731139018789) (lf 123158993305676) (lf 6644097059)) (node (lf 1531963) (lf 2007219) (lf 134704671424600) (lf 1531963)) (node (lf 1044953874766045320) (lf 3162407) (lf 1044953874766045320) (lf 1044953874766045320))) (node (node (lf 14295474325) (lf 16711950553) (lf 2031736) (lf 14295474325)) (node (lf 1324114368627269666) (lf 9076870068535266394278) (lf 134699301388296) (lf 1324114368627269666)) (node (lf 4362584112) (lf 16712130743) (lf 1103512766159634536) (lf 4362584112)) (node (lf 6375989323) (lf 100066027552796) (lf 6375989323) (lf 6375989323)))) (node (node (node (lf 2483101701) (lf 123709085556937) (lf 126455380754476) (lf 2483101701)) (node (lf 837756402579759250) (lf 14832853149) (lf 8412580091001303466042) (lf 837756402579759250)) (node (lf 7449485359) (lf 7382777930) (lf 1130531059751780372) (lf 7449485359)) (node (lf 15503843527) (lf 2007261) (lf 15503843527) (lf 15503843527))) (node (node (lf 112710479126669) (lf 1744981) (lf 116561118134336) (lf 112710479126669)) (node (lf 14966841503) (lf 15101321425) (lf 123158187999296) (lf 14966841503)) (node (lf 409620) (lf 7382827056) (lf 1103478677137915946) (lf 409620)) (node (lf 48933703852041) (lf 3227913) (lf 48933703852041) (lf 48933703852041))) (node (node (lf 1450129) (lf 135254830153938) (lf 126458065109076) (lf 1450129)) (node (lf 12013838499) (lf 1099008067021611234) (lf 123159530176596) (lf 12013838499)) (node (lf 9224227824150620029082) (lf 1859795) (lf 134704133701700) (lf 9224227824150620029082)) (node (lf 113263389532354) (lf 3178801) (lf 113263389532354) (lf 113263389532354))) (node (node (lf 152835740327954) (lf 2040025) (lf 119858310889516) (lf 152835740327954)) (node (lf 126456052375714) (lf 7047274597) (lf 1103478674856214536) (lf 126456052375714)) (node (lf 12953575609) (lf 2039929) (lf 12953575609) (lf 12953575609)) (node (lf 14027448523) (lf 123155772080156) (lf 14027448523) (lf 14027448523))))))
set_option maxRecDepth 524288 in
private def p11007 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb9406f8041005a02aa01fc325013a003c01f809705bd003e1548325001e01040ff403f807e025c09b40998132137c0b8c26f099104de192816705ca0fbc077813702b90266135826d099900fe01f809785a60b4404c403f875e05c404b809d05520c9417280ef0b1600540ff803f009a15f410d819f05f5086e18c819b04360c9415481eb052200422bec3250c3a0fd40f543af875e15f2311c36105a6041209cc36f06da125a04cc1670272005c04c8104827304dc09c80168c430d241c141ff83fe07ba30fc61107050a1614282508c0b0b7c30282e68c3b081419685c70451186e15386138462184a05fc0bf02c1171e19285c68afb0da4192857c8c3301c4051434182520d0230bc2fd05c5185619282e4846708cc13a82488c2709cc12445b782621262082c10502c50a6e14d85b681af035c1c1461186da1362307c367072204d41bb83648333041416981988afb0e442be460d86da0e0a305c22f0485182627584ef09a208bc13482448c0f03ac2e0460586c2160a1f8c27f07e1091e0a1813f069a0d2412382d7070117e61bc819d04b50b761b685f88483090416e44ed8b6213b2301c0eb028518060b681608b6309ac03885b08bfb04c42fe45ff869a091a2fec0e7027917ee01c81188bf30c041c0431f858e0c7a2d4c3910b5117de02581e089130f6c09f8131091107fe0f081ff03e117b613585ec8beb09ac1c240c18182013217dc37905f517ce13583828be30d3412245ef80c208a22f6c307070917ae06b838082430c3409042c985920c8a2d6c00f01e5066606e82e4825b01540cc40ad84ea04b2034c06901590a4605e82908b1f0a7c2d640cd81760332228c04f0b1d054e0a9845086c70d8c0b1459d84e204b2008c27d04c5002e008800b01e50ec602983b0865f06040cb420b84160cba1d8c59d076101ee016807a8bd3063416e4445861211122f3c32b099d17961bd82cf05e9178e2258445861611ba0c5c18d031611122f0c0e302090a4610482908bbf0de417a40ff81b603fa2e7c2eb0b9d09961aa835104c901f6032807c8bbb02cc03e45db825205ea2ecc1bd0ab9175e1af824e8bab08c41274121859e0b7a069c12101a5069e28281a70a0516ee11885ba8ba7068c18d40d7869204fa06ac0d701aa0d3a1acc2cf05c10ade1af835904c10a4614882b68b3b001c000859c8b3f06042cf45d1859e0be21d8c3b101ed173e09180f68afb059c2be42d9858e0b622e3c2cf0b8d173619582c9063d172e16785c9833a0be20a0c06d0281171e18782de8b8b0dc4164834e858b0b141a745c3826204fa2e0c2c705b516fe11782448b7b0dd41c5445186ea09fc1d6838a888f038c07e418988ba11440c4844681cb0d9407281628af3036c07e40b981720132146c22f05190b7616382dc866304a40bb419983e606b4198819880770efc01d43b5804200742bc40ad815a0ed41e980948b770a8412445b986260eda2dbc233049116d6098813c84970a6c119824a849b08c412645b386be0b7a2d8c245068e0e0a2d7c2d305a2005a2d6c09d0b5708e414a45a982ca0ea20acc13302b10a3e117828e8b4f0e941d381ea853b0a7414b45a5805a03ca066c0610199080e05d80610405168e1b480f28b43008402981bd0061167e01081ab0b3b0654198c591005d01460258330807b08e414c82af0525008e028802303ca00f22cdc01f006104b6118824880c7018c09640cd857e03320c9c18103251666108833281bf037c07743f38302065208ac0ad07e5044608a83a5022116061be814c840f081c12f43f186ce16020f3c21703cd0ede1b3859887670fc41d94009876e00221d9c3b30011161e1ba858686b701841ad42e186d20b820afc39102bd0e1e1b3838684970dac1254295871e0a5214bc38f052d0a4e1c7829285bf0da416f42e786d20b9a171c36905c50b961b482e484a30dac128424d86d60932124c36b0491093e1b5824e87130d9c1c4438d86ce0e321c5c367071505761c8815c8b3309ec2c0405b80b604b22cbc0db01e50f2e0ce826080930f2c024459584020132101c2030099164e13c82608b230f3c1dd43b98772012202fc05f0099163e00d803c800b00140c943f584160cc21f9c06900f90ee61dc80f887c70fc41f143ed81ba045a1f0c3e107d9043e015810f07df037407743bf877e0f121f5c05f02590f1e02483c7005d0f6e099813e87b304cc09e43d7840a0cc21dfc3f1077d0f0e1fa83c287730fcc1ec43b187ae0f6c1d883b907760fac1f78030879301240ca83c907cf0fc41f340d381a603da2c6c1ff00990fce1f883c887df000c0ca43cd87e60f321e3c3c707750f561f783d481eb03d41eb43e5861e03ca1efc3f307ad0f3e1f983e4876b0ed41e7807c81eb0fcc1dd40f181e2003407a412b825601241ef83c787e60f1a2c5c0db01f516261b582a50491161e1b58273071516161b5823104ea0a9c03b824a82c30e440af8161026e0412115c2a5064a07aa111c223009608aa06fc0df01ba058a2c1c16301ba04120b1c39102c50f461f783d084bb02ec15b40e181be03841b2420786f2097410381a08b030dd41c3457f86b20d7c12f435b857e080c114426384c60d6c12e457d85520ea2145c1db051508860ed828e843b0874110804c8af70dbc1c14237846a08dc00b434382520d0a085c1290215) (ReplayFast.packedGroup 6 0x17bc2b741df80ca01fa0edc36906ce0c6c2ac41d586d20d9c2e9419f833e0dac231419f819201c4203419986d20d9c18b418f838e0c6a0c2c1c904c1060e1b48367063505de1a8835504c105ce0ce83168247048c08d854e82e303440b6c11b01ed059e2c8803282c702c403e410b80aa042a0adc36f070102ee1a883550176097a050c26702b6058c136826b0142056c0388369060e1002050c35106aa09841b480c90892119c0ce80a082c70da41b3813706ce099c1b4815f02c31114226415f86a20d541e5415d86d20d9c09b415b86d20d9c1b5845d060e11820a6c37b029900fe093803e828f08c406c4141809e00c209cc061058504de05e846f05fe11ca09ac46f01d6108205ec307060611b204fc0bd013d03be01480f301de0c9c16f40e381c603ea081c3ab020501be1af8295052e060c037403f858e00fc16d412f82360ec2094c2030402096a05bc0b700c21632090c0530061043603885c2807f00fc07381010225040e1ba810281ab0a6406a40e586ee0eac0a880e4821706dc010802e820b067413e81d4820709dc1c340e980e20f6a072c287071503661be826081ab0abc2d540c5846a093a060c01d005d026604c84d109ca09a427740bf818a0302057c0c90011003617f832b015d0026006800908e100362c2800d01aa137c05f848081ab161400685ed08c500360068476818f06740e740bf81d6180c12080de815f170419f8109007d02861808468813b01b4020400d88d6054c006409781d6108a020c27304a1003e18883b6801b002404b800d001e010423d81db03ce063430d847c808303ac22c85e90c36118a007c00f008211fa006c00d0012025e26085db0905011e2f8813e801b003c22184230b0a0aa4094804108c603ac085810d020200e40238091051e0764094810d0072042c18e800d0681011e0b38163015604bc0a0404181d616d4248860706ee054417e8309071a0a24265403f858e0c82007c36702ce02741ba858f04720ad400781350141003e1c880e50209003610981ec801300240a9800902ce040c007809d0b1e02fc006812106ba18141cb8389011a0e1a006c09d02ce002414f80af026a0ddc082821b001a0e5c02380830711003e08180d500121614007815b02ae11941678097007e076c0f382e301ce16d42458187091d00fe246803f0b69003e08180d5001216140078041028e036411780c7090a176c26140c781d204c406340e98b8a031e09c848c808316140b380c70122019c02040d989aa13a423f84bb042e0cac1a0406786ee019a020c041099613a423f80e90975010606c8137033e136423d80e9098d003e00783250206010206cc4e309920c1406c415b80120b3c307813506e6059c2d9839707120e1c12982f90bc205240ae4157859e0c9416f40e9860a03a20a3c4d309ba138c09cc1db0b9904de259819f097504860b9815e82070024186831305fa0354211844301d304a41a1833f0432179a06cc47d09c612e41958129067d03560048153097e176c24040c78c4604d42c182e2815f0c940b38604812f04841cb83b680cf09ec0a8838c8013031c004403f81ce0b8a004c067012e00fc004858f0556136c10b82ba814305cc0b0409780ce13ba037c20903bd019e0b38009013a188c2c2806f012e05b4033847d066212e204bc167013a0582037c167013a12fc24081290c0205da033c26b0c42025a02bc2cf00d100961bc85c8801300fc02b800909d6019c0508267045e059c1378091004a136c14585b7055601bc24c402584de024409a81630202136c11781db05160b2415580248143019c117824500da059c1378091015e04bc09a84db05160aac24c827d00df1714012c02509e1019e2c284e480130024273806704d60e0c1a4836d09d20b3c04b40678b0a1372004c03f00ae019c0378008812f0e1409b813c812b0b3c171406f84d608bc0b380a102ae025c2bd860b028e063c0c2824500da01bc0cf8091015e04bc23c828b05560ab404a827d07a600941d9813901d20b3408180d501b1051e135857b0919025e1358097026a08bc305824500da02bc048828f03c60af204bc13504d608bc122806d015e024404b40af82ce066204bc26b051a187c155819d002101a60ce85de804b188c187819d06f20be412d85e106c5002604b8453045e0884050815700d2124c098836f028e04f409f80d5004a002204bc135045e059c26b81db044202440b1810106460d141a58167020a00341c0813f05fa01b40ad821a80cf1614231400985160d3c11080af0596019c004405780ae00fc04b413781ce185a04bc58502e2025c16884eb09b61344134813685a309ac2bd849104d615ec305848d030e122a04bc58502e2025c2774009812a0f54004417189be13940b8857b091d06663118583020a0b94006815b8746011a09bc1870c15015e01f81370b0a139409a816705a217840ad8105001a06641d1804700da1822023c0ab00ae011a0adc13502b61602168c13502c60244275826f851e076c26d419f845e088209bc03f0b0a067c09b82fd012e09ac1c1834706920db4121813d01ce0b8c1678611030e133a0cfc19f0616132210dc6230b060b820cfc4c909be09bc1c241378bea025e26684e7012e09b430540df8c4204f204bc4d7030e1332020c2df05ce0b4c077403f82ce00fc31182a9064a)) (q (ReplayFast.packedGroup 6 0x100c086843082230c1c014840108ba0434217410584fa17e2007c00f092504061bc85ca81fb08c40a040df81be026e073809480e717f404a406b81ce026a01fc07300d500de181845e805300fc0148037015b0c2c227409b85c60b9c1af80fc81330c0c04d8468805300a401f405186060404234403f860611d2014c03f00a20264167837b05fa06742e8802905c5026608283a3015a04441bf809901ce037a088c03f05fa0252082c111007d014617e803f022e04142e3822700a206742f24117840208142f24111859e0bf416f410585fa055c1114101880616c422f40bf80e2091204dc26b08bd00a601481d080eb0a9412482a5046a01d4128404d822600c408b403f860e0dfc09b837f007e029401bc2fd033a004415982b1009a087401b810480d7026c035403f807e0dfc05280bd06f60bf40ce827d00220adc17a8211017d00fe1bf80a5028e0dfc09b819d007d03f61d1824881af01b4126407780ee0a0c06b40f38b6a039c077812702f502be0f680ae81c7052407140ef82d6010c194811881b309f406c40e986560cf206bc2a704a103562ac80a5836e0582051c237049d02760c681e88127060404940298af200a404e409383f60f22014c0db01fa00a40494017871e0d9411e823b002d027606d80ee8127036c1f24031805603ca00dc03100360ed2037c071028501ae11e806a808306b4097403d806e0132009c42d0866003e1358428801b003c0b580d7080a035c006800f02ca004c01e804101260772020c619002500f607484aa8027044406b84e5001f0e6c0b48165001e0e9c309809d007a01040a880128083035403885c302a2109201ec39b02a2003c0b5816507f2081c1fb400f81ae00f40b5816502d20e9c007849d081a12f430980e90969003e007800d02d212ea007c16901ae003c0208111096d01060078169074e184c25c400f845e05a40b5800f02ca0e6c020826900de04e4250849b02a216e4243849f02620dc4162406f81ae05a4262404182d205ac006823f0145003e00780d7008205941ed843a801f035c020800f00e201bc272404183ba003c0b483a7014a0f6c0368071008210fa052c00f013a077404980a4813b00340b48441073600340b28151087205e40b7842a801f05ac01e83ff001e05ac06b8404801f0e6c1d3816502d6003c1fc813307f606fc09f809d07f9035e08083db02b2059401e80d702020e9c2ce84a3061617aa0acc165007a035c08083a5094e056417e85ea82b3050c12380e705ce12b206bc1650222040406b826b086d04461d380ac80df0e9c037410180da0e9c2ea810102d605a40c441018202086400683a700da0a140888071014a024c22d411182d6101a080c101043200340b583a700da17541c2830b03b104061bf803d074e01b42ea8098814b05ec1ec8159024e039c08081110072029210cc06d074e17540b2816b043201c41fc421982ca10da103c16f02f107760b2843c83b3132420880d5099506de18385e282e7071c16f4139881e03560498618807b09e41d3839b007a032c16180b78562030c02640a3897612e40c485be807b0e6c13c83a7057e030c09c859504c50036006827907360e9c00680d5055e00f405b82c280df01b42ea400d801a05940b581d900de0e940518415095e03a426f40a3814616c423140a38816104c13585f307b20e14306834701ce0bf420c824306b20b5c0a3409184ea092a037c41b096203a4272400d82d205940b5800d02e60e9c30984a9073605cc205815100e202ec098814302c6123405180e7031a0244037848882e70e6c1d3861302a2101c09980bb027e0624009c17302f100360b2816b04fe00341d3839b002606dc0ee82ab040d06de11c81b6840f101c10382190c26137a10cc2bb04270864227420780e204fc1a68133048a129413484ae801b0e6c1db800f001a11d2037c3a7074a01bc17241e3860e11c20dbc1b705250776009803d055e0b0c10f81b683b30e9c11941b78472081a0a3c4e109da105a03ac07500f2005a0a0c379036d004e0ee80128037006c0a0403f84ea051a006c31308e20cac17e800d05b20c7c19e842303b2078c1098459067e0ca42d3803e841b0b5418b4209850616ea0f6c3290b51079e09c82250585075619584f0831708141144189897201c4207415182a209fc2de415587e205520c3c18b08aa06240c581870895062e0c58188815700b401580aa837f09a410c82bc836f09f41e540f980b20112019c1f3034a0fca001c3dd07be0f841dd8195000600ca077c02901e60b3c07740f581ea03e20cfc3690b2d05fe00e857282e7123c254816f0971058e03880ed8bfe04fa05dc071027d0286150828104a1027e15285d70c29004e009823b053a027c149408f85a603b430a407f831a0b6202fc50b00be15ba032c1b70ac5017e0d68568803b0284133806d06a20d5403f801d011e06142ac401d80fe099c1a88355003a02ec130819b00bd007600e807f04ce0da41a8836706aa05cc130402f80aa014c2a5401d811206fc05083670a16148c2a6801d00ca014c017407f8142076c04481830a1600740508367033e076c0df852300ca07542b78055005f00bc1dd83cd02c601fc2ad814502fe05520eac35104ce0d5412f8261041a17ba0dfc19f0142099c1a883550346098412f820d03b602240ea850b037e) (ReplayFast.packedGroup 6 0x292005c15d0003000402d8027034600540e281cb0016158c285854d0ad204841dd83cf065e064c1748012802b0d441aa8129002a018405c402786d20d9c024831b0a16009c2b940158056005428581cb03050056015801505d2016c01d8059034607140e585690ac615340c080530b360eec1e7819503f2080c2ba40598056060c0468558809301841ad82c104520804132403b805600041b4836700d614ba015c02b02be0052015c02b06d20d9c01d831b0ae500ee22781a7089e06ec0d7855c80570054015836906ce063a015c50b0ae60674013c091089d007600e8094802b00540cc850b004e087c22782c1012215ca013c0150582080c0008395002a06642ba855b016a142c297801f00b6153408e8053073e15cc01d85690402079c048802b004d00ee0d781f9078d0056000805b06d20e841b3839d002a046402c8049089e08a418a820100750126101832d00020da41b381a3062e009e02d850b0a9a14bc2ad85750aee014c00f811d016a07f41e3401580020da41b3831706d200fc297401383f607d42bb820b0ad9002e03c8503004e13ea000c00106d20d9c09b8001002a004c0ce82fd011a074a000c01500260e7c1d08395073a00040e3800b01060252005c0150002071c0e2817e800300540d18013073e0e841ca839d001601240e98087012a00042914005809a03c2000c05b0a9a014c06083bb079a00040a281de800315a4031800101fe14ea000c05b0a9a014c06083bb000a15d400085990aed018e1a983510b160be2024c36706d20c5c00a81cb02bd002e00a81a306d20d9c28285030a1606040e583170a120ba427b8369001603c402d83a106d60e7400e819709ea0fa42d2807b07a201d408a80a909f10056227818300da004c0c1844f00b60da4100806f0a1615340488053010203c400a810703420ba412a85750a4602cc02482f30a76018c0fb83f50ad9018e08d8395077204ac0a2817502a90126059805b0a9a014c1cf835306a20e841ca839d0aee0bdc08f81fd00c6012404a83d100f901be1b483670149004e2a880e700b60da41b380f10a86140401080130ab20c6c18b81c703460ba42a9812107760f3c197404383f6167a014c11b01ea0482009c05b0a86041c1b4836706d616841de83c3002600a42378461031a01bc22b8451080a010c288401386ce004c2da84328123070c0dd8562810315840de857280f3008400f852880db00ec03685d90a0901b60d481b10a05018e016819e80b701e4031805b00da0d441ab814b02fa053203cc06300da01e4178836906ce0d5406c831a80f3018c02d814f00da0da41b383550ab20504052402586d20d4c1b382fd004a0292032c3550281018e1b3800f08ed016e036806300b60d540a0836706d2113c18d80a50ade0194285406d86d20d9c18b836706d204dc0088367065a07542bb40118022003a001c00302850046036801101020db423a401180520e14008809108c5004603c819d0022032c05b407980520e14235826b08c501de19d855480eb0fb408c404b8146008a018c0db006100ae0158332807b01d403b82a50132012c1928079053600f2040c0290701015e1cb809a8007039c001404f81d60f6201dc50b0ad206ac2b1401b809e00ec00d40178626005a003c30d000d011615181ec807f025c238403d83fe01142fb80808057083c10281ce802f005c13d83b7072e0adc16f4017802e0edc1cb827b0afe0b7a00bc19b020609740cd82b5007a0edc1cc836906ea0e4c13d80ad013e066c1cd8397075a040c0eb836902e60d840158017007e0332015c02b019a015c055829103dd02b61db839705cd029e1df8022812b147c28e83a880e70b6c0738072800f0dcc1c3400382f60254053400183f60bac00185cf000e00040b3819481470794050c1a5078a0f8c1f3818100660644174820c813f096412b80e0800b0f341e781f9000a177204dc3eb0231019e17e8066811f01c42304081854a023c0404015802a16b2036c02900d9026611a8588808307cc020409184da113a00bc5af002d012e048804a812b049c2fd408f81f207aa040c2a503dd015e03082268097027c1528325018a07fc01580a3011e0114025805903c208aa007c08100ae004c04a80c9001d02561c08349081202ec24740578412003e04a80570102003a04ac01300db015c0368267049901d6047807480db01b42f540818026056a039c3eb01dd01ae0e5831a80af004c1c24051855202ba01bc1c100c9004e02b830300a200a4218803705fa078c028802906fe004c06f40378b0a00da028c1e3015a014417e8029020203ec06d809480a30bf41818057005201ac0284057819200da028c36f01320e0a01bc051015a00dc02b82fd0502028404081d6806f01cc01b83030052045a039c11105fa01cc088802905fa0fdc04d842880a30144181802905fa02fc03580bd017f02b407e805180a202fc05685c701ad02fe0288057015a00a417e80bf0af6099c06340bf86fe10b421383f7002610a410b82b9017e0aac116810481af0c1c0a3406b80d610c204dc09b00dd015e06b810d05fa01ac18180ad00520bf402b849680d715ec098826700d604f2086c30301ae02b417e8057025e1064086845e825f0bf405680d700ae0c0c014849680af0f5c02b40d782220c1c05682710052125406b85c2822f))) (q (q (ReplayFast.packedGroup 5 0xc6c1b3836901a9001600081c90aa206cc2274001800a000402d836906ce002c174800f002613fc29f8533005e034c1ef83bb006a068c222831b0a99004e1b3800f00160ba4002800100b60da41d0839d002603c402680cf003200bc00a853902da0f7c1dd80350346111418d856e802b016c017801b089e0e7402d83a106d203c402680cf05d200d41dd83df02da005200dc36906ce068c18d80368033003c1ce805b07420da400980f1009a033c00582e9000a000428384fd06760ce4010816c802b0ba429a810b07760f3c019819d0a6d003e00a810f000203742d1802d00320da40788107001600141b3801f001e141c279850306760ce401181e50a16143405082ed0a09003e1ce839f03e20ba41b4836706d6009429c85150abe146c0c381a30052006c0a2800f011d0096174833b067200942b185350aca0104176855c804b0ba408583bb077a0f3c1e180330046145c28c82ed0a25007e02d854b09fe143c2a380a702150056005800500b6004c00a80250a99005602d80130a4e001429980d109fe007c000802f0a960d9c00582e906d20c6c0d1859b07760f7c07b812305da04b42a44013800a002c17480010026005428384fd06760ce40b880218a1614341ee82ed07c214140198502802b002c1b3800500260ba4000805b06d200bc00a853906760ce429d853d06360bb40d185370b360eec1e780330a69005600583670026007c174800106d205c41ef83bb0242068c222831b0ade042c2b1401385d2001400084fb0a4a14b4020833b067214ac29782ed0a61002e000836706d204dc18b856f00b6153419c832d0aed001602d836907420d9c1ce800b062e04dc2238013000a14bc0898135083e0b7420e400580b60da41d0839d01b60012009c369020e03c402d854d0a5e04242a0400b80260054005800105e20bcc2b783390aed004e00a800b0002004c28582ef0a1a0ce42834013802a002c00080130ace15a417783390ad5004e005800100420bbc02f801280430054174800106d20d4c1a8836705ea0c6c0d1802700561594010803307c20f04090402b86720052013c05b005e15c4021855e802b002c174800100b60e841ce854d0a9613fc17882ef00aa15242a781ad002a009c089854301c6151429081250162024c2a3402780b60004005854d05e215242a580150a4e0da401f401580b60da41b3819f006203c42a380190a1e041c025400b80b6002c27f80010a96070422782fd066a153c17981d080170bf4000800b066e0cec2b882f30ace06c4009c1d1089d002e000833b0a0d000600a800100260bf40e9819d001500560378000802700041b4836704fa) (ReplayFast.packedGroup 4 0x44000846b080e001400b8471058e001c22c8217031a17a403f809d01da04ec17e803900260fc2003c01f0022110c079807300ce10d2002c00108d6006c00e4001800a11c400084590192008a002c011002e00441d58005000e11d40008459001e002c074400584ee0042000c011000a039421a81310032118c05d8001080d0016238801f0022039421a83ab088616d404b800500490006008801f01ca10d41d5844300020096103843c8047101c00a8021831a058a00ac01508c5007e0a98010802b0044309839904e600542c3401d84260af200dc269089d0066141803c802b020c1264011802211da009c16b027a039c02b400180020142007c305089d002e10a844e800b0114000c00b0026099c000835106aa0614000800f010a0014005836906a60d9c00a8069026d003e007800b86d20d9c0c180a500160004042801580260e7c1d08395073a0072009c0010112004c0004005800a02240004005800a003e007855906d20d9c0328136801f00040e681c902ed00160078001002a156400c85550036154c00280128037155422781a50aa1006602e818a802b113c00085510372004e0458556801f003c2aa8013089e00540da8550802b076c009c001002615640e4835106aa164a009c05b0a8601dc007c00b01860872005c36906ce)) (q (ReplayFast.packedGroup 1 0x8422c832900050006008800500e2000423580170036011a003c01f0886176c21140058022101c0008005002e11c400384230012013c21e4007803e) (ReplayFast.packedGroup 0 0x2a007c221800500e2001c006800108e2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11007 : (runProg 5 (evenMask 217) (s11007,get4 s11007 0) p11007).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h63 h64 h75 h76 h80 h84 h87 h90 h98 h107 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u67 := (R (R (R (R Z4186 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have u69 := (R (R (R (R Z4188 u20 20) u63 63) u84 84) u127 127)
  have u26 := (R (R (R (R (R Z5087 u20 20) u63 63) u84 84) u90 90) u127 127)
  have u53 := (R (R (R (R (R Z5189 u20 20) u63 63) u84 84) u117 117) u127 127)
  have u54 := (R u62 (R u56 (R u53 Z2774 53) 56) 62)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s11007 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u71 Z2010 71),(R (R Z4915 u20 20) u84 84),(R u1 Z6 1)⟩,⟨(R u80 (R u76 Z583 76) 80),Z2279,(R (R Z5297 u63 63) u127 127),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1023,Z2668,(R Z5990 u28 28),Z1023⟩,⟨(R u1 Z1663 1),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R u1 Z1663 1),(R u1 Z1663 1)⟩⟩,⟨⟨(R u1 Z39 1),Z2074,(R (R Z5071 u20 20) u84 84),(R u1 Z39 1)⟩,⟨Z652,(R u126 Z2386 126),Z5516,Z652⟩,⟨(R u7 Z1141 7),(R (R (R (R u53 Z2741 53) u54 54) u61 61) u181 181),(R Z6190 u75 75),(R u7 Z1141 7)⟩,⟨(R Z1814 u67 67),(R u126 Z3206 126),(R Z1814 u67 67),(R Z1814 u67 67)⟩⟩,⟨⟨Z291,Z2151,(R (R Z5119 u20 20) u84 84),Z291⟩,⟨(R u80 (R u76 Z785 76) 80),(R u80 Z2498 80),(R (R Z5642 u63 63) u127 127),(R u80 (R u76 Z785 76) 80)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R u56 (R Z2902 u54 54) 56) u64 64) u184 184),Z6486,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩,⟨Z1837,Z3359,Z1837,Z1837⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R u107 (R Z2239 u75 75) 107),(R (R Z5155 u20 20) u84 84),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u65 Z847 65),Z2608,(R (R Z5778 u63 63) u127 127),(R u65 Z847 65)⟩,⟨Z1497,(R u121 Z2962 121),(R Z6614 u98 98),Z1497⟩,⟨(R (R Z1923 u69 69) u117 117),Z3613,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R u71 Z2018 71),(R (R Z4965 u63 63) u127 127),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u80 (R u76 Z589 76) 80),(R u76 Z2288 76),Z5425,(R u80 (R u76 Z589 76) 80)⟩,⟨Z1077,(R u56 Z2678 56),Z6014,Z1077⟩,⟨Z1724,Z3119,Z1724,Z1724⟩⟩,⟨⟨(R u65 Z64 65),(R Z2081 u120 120),(R (R Z5092 u20 20) u84 84),(R u65 Z64 65)⟩,⟨Z683,(R u126 Z2394 126),(R (R Z5550 u63 63) u127 127),Z683⟩,⟨(R u56 Z1197 56),(R u126 Z2818 126),(R Z6370 u98 98),(R u56 Z1197 56)⟩,⟨Z1821,(R u126 Z3210 126),Z1821,Z1821⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z2183 u98 98),(R (R Z5131 u20 20) u84 84),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u80 (R u76 Z797 76) 80),(R u57 (R u53 Z2518 53) 57),(R (R Z5671 u63 63) u127 127),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1372,(R u57 Z2941 57),Z6506,Z1372⟩,⟨Z1854,Z3385,Z1854,Z1854⟩⟩,⟨⟨(R u1 Z398 1),Z2253,(R (R Z5173 u20 20) u84 84),(R u1 Z398 1)⟩,⟨(R u26 Z869 26),Z2613,(R (R Z5831 u63 63) u127 127),(R u26 Z869 26)⟩,⟨(R u126 Z1541 126),(R u126 (R u121 Z2996 121) 126),Z6646,(R u126 Z1541 126)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z3647,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z2023 71),(R (R Z5001 u63 63) u127 127),(R u65 Z31 65)⟩,⟨Z599,Z2336,(R (R Z5487 u63 63) u127 127),Z599⟩,⟨Z1123,Z2700,(R Z6062 u28 28),Z1123⟩,⟨Z1735,(R u126 (R u121 Z3157 121) 126),Z1735,Z1735⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R u121 (R u107 Z2112 107) 121),(R (R Z5097 u20 20) u84 84),(R (R Z164 u3 3) u20 20)⟩,⟨(R u7 Z722 7),(R u107 Z2432 107),(R (R Z5586 u63 63) u127 127),(R u7 Z722 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6398,(R u57 (R u26 Z1239 26) 57)⟩,⟨Z1828,Z3318,Z1828,Z1828⟩⟩,⟨⟨(R u7 Z338 7),(R Z2188 u98 98),(R (R Z5138 u20 20) u84 84),(R u7 Z338 7)⟩,⟨(R u1 Z814 1),(R u121 Z2541 121),(R (R Z5707 u63 63) u127 127),(R u1 Z814 1)⟩,⟨(R u76 Z1430 76),(R u121 Z2949 121),(R (R Z6538 u28 28) u98 98),(R u76 Z1430 76)⟩,⟨(R Z1867 u98 98),Z3427,(R Z1867 u98 98),(R Z1867 u98 98)⟩⟩,⟨⟨(R u26 Z459 26),(R u107 Z2270 107),(R (R (R (R Z5182 u20 20) u63 63) u84 84) u127 127),(R u26 Z459 26)⟩,⟨(R (R Z912 u84 84) u90 90),Z2649,(R (R Z5868 u63 63) u127 127),(R (R Z912 u84 84) u90 90)⟩,⟨Z1580,(R u57 Z3033 57),Z6686,Z1580⟩,⟨(R Z1976 u98 98),Z3854,(R Z1976 u98 98),(R Z1976 u98 98)⟩⟩⟩,⟨⟨⟨Z35,(R u56 Z2047 56),(R (R Z5050 u63 63) u127 127),Z35⟩,⟨Z631,(R u126 Z2377 126),(R (R Z5508 u63 63) u127 127),Z631⟩,⟨Z1128,(R (R Z2717 u84 84) u120 120),Z6098,Z1128⟩,⟨(R (R Z1790 u3 3) u43 43),(R u126 Z3202 126),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩⟩,⟨⟨Z247,(R u121 (R u107 Z2121 107) 121),(R (R Z5107 u20 20) u84 84),Z247⟩,⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R Z5616 u63 63) u127 127),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u121 Z1280 121),(R u56 Z2888 56),Z6430,(R u121 Z1280 121)⟩,⟨Z1832,Z3326,Z1832,Z1832⟩⟩,⟨⟨(R u71 Z364 71),(R u107 Z2232 107),(R (R (R (R Z5147 u20 20) u63 63) u84 84) u127 127),(R u71 Z364 71)⟩,⟨(R Z833 u145 145),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z5746 u63 63) u127 127),(R Z833 u145 145)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R u121 Z2955 121),(R Z6562 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z1871,Z3501,Z1871,Z1871⟩⟩,⟨⟨(R u76 Z481 76),(R u107 (R u76 Z2275 76) 107),(R (R Z5221 u63 63) u127 127),(R u76 Z481 76)⟩,⟨(R (R Z942 u3 3) u20 20),Z2663,Z5966,(R (R Z942 u3 3) u20 20)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R u121 (R u107 Z3058 107) 121),(R Z6893 u98 98),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u7 Z1995 7),(R (R Z4907 u20 20) u84 84),(R u7 Z1995 7),(R u7 Z1995 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u71 Z2012 71),(R (R Z4916 u20 20) u84 84),(R u1 Z7 1)⟩,⟨(R u80 (R u76 Z584 76) 80),(R u76 Z2281 76),(R (R Z5302 u63 63) u127 127),(R u80 (R u76 Z584 76) 80)⟩,⟨(R u53 Z1030 53),(R u56 Z2671 56),(R Z5998 u98 98),(R u53 Z1030 53)⟩,⟨(R u65 Z1704 65),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R u65 Z1704 65),(R u65 Z1704 65)⟩⟩,⟨⟨(R u1 Z42 1),(R Z2077 u120 120),(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127),(R u1 Z42 1)⟩,⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R u126 Z2388 126),Z5525,(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u7 Z1148 7),(R (R (R (R u53 Z2744 53) u54 54) u61 61) u181 181),(R Z6226 u75 75),(R u7 Z1148 7)⟩,⟨Z1818,(R u126 Z3207 126),Z1818,Z1818⟩⟩,⟨⟨Z293,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R (R Z5126 u20 20) u63 63) u84 84) u127 127),Z293⟩,⟨(R u80 (R u76 Z791 76) 80),Z2501,(R (R Z5646 u63 63) u127 127),(R u80 (R u76 Z791 76) 80)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R u56 (R Z2904 u54 54) 56) u64 64) u184 184),(R Z6494 u28 28),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1838,Z3373,Z1838,Z1838⟩⟩,⟨⟨(R u71 Z370 71),(R u107 (R Z2240 u75 75) 107),(R (R (R (R Z5156 u20 20) u63 63) u84 84) u127 127),(R u71 Z370 71)⟩,⟨(R u65 Z849 65),(R Z2610 u98 98),(R (R Z5782 u63 63) u127 127),(R u65 Z849 65)⟩,⟨Z1498,(R u121 Z2963 121),(R Z6622 u98 98),Z1498⟩,⟨Z1925,Z3635,Z1925,Z1925⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u71 Z2019 71),(R (R Z4978 u63 63) u127 127),(R u65 Z21 65)⟩,⟨(R u80 (R u76 Z590 76) 80),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z5453 u63 63) u127 127),(R u80 (R u76 Z590 76) 80)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R u56 Z2683 56),Z6022,(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1726,Z3120,Z1726,Z1726⟩⟩,⟨⟨(R u65 Z67 65),(R Z2082 u120 120),(R (R Z5094 u20 20) u84 84),(R u65 Z67 65)⟩,⟨Z703,Z2401,Z5564,Z703⟩,⟨(R Z1203 u20 20),(R u56 (R u53 Z2826 53) 56),Z6374,(R Z1203 u20 20)⟩,⟨Z1822,(R u126 Z3302 126),Z1822,Z1822⟩⟩,⟨⟨(R u71 Z322 71),Z2185,(R (R Z5132 u20 20) u84 84),(R u71 Z322 71)⟩,⟨(R u80 (R u76 Z802 76) 80),(R u57 (R u53 Z2524 53) 57),(R (R Z5686 u63 63) u127 127),(R u80 (R u76 Z802 76) 80)⟩,⟨(R Z1391 u75 75),(R u57 Z2946 57),Z6514,(R Z1391 u75 75)⟩,⟨Z1861,Z3386,Z1861,Z1861⟩⟩,⟨⟨(R Z436 u75 75),Z2254,(R (R (R (R Z5177 u20 20) u63 63) u84 84) u127 127),(R Z436 u75 75)⟩,⟨(R u26 Z882 26),Z2632,(R (R Z5837 u63 63) u127 127),(R u26 Z882 26)⟩,⟨(R u126 Z1546 126),(R u126 (R u121 Z2997 121) 126),Z6650,(R u126 Z1546 126)⟩,⟨(R Z1971 u98 98),Z3649,(R Z1971 u98 98),(R Z1971 u98 98)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2030,(R (R Z5020 u63 63) u127 127),(R u65 Z32 65)⟩,⟨Z609,Z2342,(R (R Z5493 u63 63) u127 127),Z609⟩,⟨Z1124,Z2706,Z6074,Z1124⟩,⟨(R (R Z1787 u3 3) u43 43),(R u126 Z3195 126),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩⟩,⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),(R u121 Z2115 121),(R (R Z5100 u20 20) u84 84),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨(R u7 Z723 7),(R u107 Z2434 107),(R (R Z5607 u63 63) u127 127),(R u7 Z723 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z2876 u87 87) u120 120) u127 127),Z6406,(R u57 (R u26 Z1242 26) 57)⟩,⟨Z1829,Z3321,Z1829,Z1829⟩⟩,⟨⟨(R u7 Z340 7),(R u107 Z2217 107),(R (R Z5141 u20 20) u84 84),(R u7 Z340 7)⟩,⟨(R u1 Z823 1),(R u121 Z2542 121),(R (R Z5716 u63 63) u127 127),(R u1 Z823 1)⟩,⟨(R u76 Z1439 76),(R u121 Z2951 121),(R Z6542 u28 28),(R u76 Z1439 76)⟩,⟨(R Z1868 u98 98),Z3445,(R Z1868 u98 98),(R Z1868 u98 98)⟩⟩,⟨⟨(R u76 Z467 76),(R u107 Z2271 107),(R (R Z5185 u20 20) u84 84),(R u76 Z467 76)⟩,⟨(R (R Z914 u84 84) u90 90),Z2658,Z5954,(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1604 u87 87) u127 127),(R u121 Z3046 121),Z6694,(R (R Z1604 u87 87) u127 127)⟩,⟨(R u7 Z1984 7),Z3866,(R u7 Z1984 7),(R u7 Z1984 7)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2057,(R (R Z5056 u63 63) u127 127),(R u1 Z36 1)⟩,⟨Z632,(R u126 Z2380 126),Z5509,Z632⟩,⟨(R u7 Z1135 7),(R (R Z2718 u84 84) u120 120),Z6150,(R u7 Z1135 7)⟩,⟨(R u107 Z1796 107),(R u126 Z3203 126),(R u107 Z1796 107),(R u107 Z1796 107)⟩⟩,⟨⟨(R Z268 u5 5),(R u121 Z2126 121),(R (R Z5113 u20 20) u84 84),(R Z268 u5 5)⟩,⟨(R u80 (R u71 Z740 71) 80),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R Z5631 u63 63) u127 127),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u26 Z1296 26),(R u56 Z2897 56),Z6442,(R u26 Z1296 26)⟩,⟨Z1833,Z3351,Z1833,Z1833⟩⟩,⟨⟨(R u71 Z366 71),(R u107 Z2236 107),(R (R Z5149 u20 20) u84 84),(R u71 Z366 71)⟩,⟨(R u65 Z840 65),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z5752 u63 63) u127 127),(R u65 Z840 65)⟩,⟨Z1487,(R u121 Z2956 121),Z6594,Z1487⟩,⟨(R u53 Z1879 53),Z3505,(R u53 Z1879 53),(R u53 Z1879 53)⟩⟩,⟨⟨(R Z491 u90 90),(R u107 Z2276 107),(R (R Z5267 u63 63) u127 127),(R Z491 u90 90)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z2665,Z5974,(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R u121 Z3059 121),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u7 Z1996 7),(R (R Z4909 u20 20) u84 84),(R u7 Z1996 7),(R u7 Z1996 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u71 Z2013 71),(R (R Z4919 u20 20) u84 84),(R u1 Z16 1)⟩,⟨(R u76 Z586 76),(R u76 Z2283 76),(R (R Z5306 u63 63) u127 127),(R u76 Z586 76)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R u56 Z2672 56),Z6002,(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z1717,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z1717,Z1717⟩⟩,⟨⟨(R u1 Z43 1),(R Z2079 u120 120),(R (R Z5088 u20 20) u84 84),(R u1 Z43 1)⟩,⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R u126 Z2391 126),(R (R Z5531 u63 63) u127 127),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u7 Z1149 7),(R u126 Z2815 126),Z6350,(R u7 Z1149 7)⟩,⟨Z1819,(R u126 Z3208 126),Z1819,Z1819⟩⟩,⟨⟨(R Z294 u69 69),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z5127 u20 20) u84 84),(R Z294 u69 69)⟩,⟨(R u80 (R u76 Z795 76) 80),(R u57 Z2509 57),(R (R Z5652 u63 63) u127 127),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1341,(R u57 Z2939 57),Z6498,Z1341⟩,⟨Z1849,Z3375,Z1849,Z1849⟩⟩,⟨⟨(R u1 Z389 1),(R u107 (R Z2241 u75 75) 107),(R (R (R (R Z5171 u20 20) u63 63) u84 84) u127 127),(R u1 Z389 1)⟩,⟨(R u65 Z856 65),(R Z2611 u98 98),(R (R Z5788 u63 63) u127 127),(R u65 Z856 65)⟩,⟨(R u126 Z1535 126),(R u121 Z2964 121),(R Z6626 u98 98),(R u126 Z1535 126)⟩,⟨Z1937,Z3642,Z1937,Z1937⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u71 Z2021 71),Z4984,(R u65 Z22 65)⟩,⟨(R u80 (R u76 Z591 76) 80),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z5463 u63 63) u127 127),(R u80 (R u76 Z591 76) 80)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z2694,Z6026,(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1729,Z3121,Z1729,Z1729⟩⟩,⟨⟨(R u65 Z69 65),Z2083,(R (R Z5095 u20 20) u84 84),(R u65 Z69 65)⟩,⟨(R u7 Z716 7),Z2405,Z5566,(R u7 Z716 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6382,(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z1825,(R u126 Z3303 126),Z1825,Z1825⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R Z2186 u98 98),(R (R Z5136 u20 20) u84 84),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,⟨(R u80 Z808 80),(R u57 (R u53 Z2525 53) 57),(R (R Z5692 u63 63) u127 127),(R u80 Z808 80)⟩,⟨(R Z1393 u75 75),(R u57 Z2947 57),Z6526,(R Z1393 u75 75)⟩,⟨Z1864,Z3422,Z1864,Z1864⟩⟩,⟨⟨Z440,Z2256,(R (R Z5178 u20 20) u84 84),Z440⟩,⟨Z897,Z2645,(R (R Z5842 u63 63) u127 127),Z897⟩,⟨Z1553,(R u57 Z3020 57),Z6666,Z1553⟩,⟨(R Z1972 u98 98),Z3651,(R Z1972 u98 98),(R Z1972 u98 98)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u56 Z2042 56),(R (R Z5041 u63 63) u127 127),(R u65 Z33 65)⟩,⟨(R Z620 u5 5),Z2344,(R (R Z5498 u63 63) u127 127),(R Z620 u5 5)⟩,⟨Z1125,(R Z2713 u120 120),Z6082,Z1125⟩,⟨(R Z1788 u3 3),(R u126 Z3200 126),(R Z1788 u3 3),(R Z1788 u3 3)⟩⟩,⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),(R u121 Z2117 121),(R (R (R (R Z5101 u20 20) u63 63) u84 84) u127 127),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨(R u7 Z725 7),(R u107 Z2440 107),Z5610,(R u7 Z725 7)⟩,⟨(R u121 Z1274 121),(R u56 Z2884 56),(R Z6418 u98 98),(R u121 Z1274 121)⟩,⟨Z1830,Z3322,Z1830,Z1830⟩⟩,⟨⟨(R u7 Z341 7),(R u107 Z2220 107),(R (R Z5142 u20 20) u84 84),(R u7 Z341 7)⟩,⟨(R u1 Z825 1),Z2560,(R (R Z5731 u63 63) u127 127),(R u1 Z825 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R u121 Z2952 121),(R Z6550 u28 28),(R (R Z1442 u84 84) u90 90)⟩,⟨Z1869,Z3446,Z1869,Z1869⟩⟩,⟨⟨(R u76 Z470 76),(R u107 (R u76 Z2272 76) 107),(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127),(R u76 Z470 76)⟩,⟨(R (R Z916 u84 84) u90 90),Z2660,Z5958,(R (R Z916 u84 84) u90 90)⟩,⟨Z1606,(R u121 (R u107 Z3047 107) 121),Z6702,Z1606⟩,⟨(R u7 Z1990 7),Z3868,(R u7 Z1990 7),(R u7 Z1990 7)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2061,(R (R Z5067 u20 20) u84 84),(R u1 Z37 1)⟩,⟨Z635,(R u126 Z2382 126),Z5514,Z635⟩,⟨(R u7 Z1137 7),(R u53 Z2735 53),Z6162,(R u7 Z1137 7)⟩,⟨(R u107 Z1799 107),(R u126 Z3204 126),(R u107 Z1799 107),(R u107 Z1799 107)⟩⟩,⟨⟨(R Z270 u5 5),(R u121 Z2128 121),(R (R (R (R Z5114 u20 20) u63 63) u84 84) u127 127),(R Z270 u5 5)⟩,⟨(R u71 Z746 71),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),Z5636,(R u71 Z746 71)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184),Z6446,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1834,Z3352,Z1834,Z1834⟩⟩,⟨⟨(R u71 Z367 71),(R u107 (R Z2237 u75 75) 107),(R (R Z5151 u20 20) u84 84),(R u71 Z367 71)⟩,⟨(R u65 Z843 65),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z5767 u63 63) u127 127),(R u65 Z843 65)⟩,⟨Z1495,(R u121 Z2957 121),(R Z6602 u98 98),Z1495⟩,⟨Z1902,Z3506,Z1902,Z1902⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u43 43),(R u107 (R u76 Z2277 76) 107),(R (R Z5276 u63 63) u127 127),(R (R (R Z515 u3 3) u12 12) u43 43)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z2666,Z5978,(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1637,(R u121 (R u107 Z3060 107) 121),Z1637,Z1637⟩,⟨(R u7 Z1997 7),(R (R Z4911 u20 20) u84 84),(R u7 Z1997 7),(R u7 Z1997 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u71 Z2016 71),(R (R (R (R Z4920 u20 20) u63 63) u84 84) u127 127),(R u1 Z17 1)⟩,⟨(R u76 Z588 76),(R u76 Z2287 76),Z5418,(R u76 Z588 76)⟩,⟨Z1076,(R u56 Z2677 56),Z6010,Z1076⟩,⟨Z1723,Z3118,Z1723,Z1723⟩⟩,⟨⟨(R u1 Z45 1),(R Z2080 u120 120),(R (R Z5091 u20 20) u84 84),(R u1 Z45 1)⟩,⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R u126 Z2393 126),Z5544,(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1182,(R u126 Z2816 126),Z6358,Z1182⟩,⟨Z1820,(R u126 Z3209 126),Z1820,Z1820⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z5128 u20 20) u84 84),(R Z296 u69 69)⟩,⟨(R u80 (R u76 Z796 76) 80),(R u57 (R u53 Z2512 53) 57),(R (R Z5662 u63 63) u127 127),(R u80 (R u76 Z796 76) 80)⟩,⟨(R (R Z1365 u28 28) u155 155),(R u57 Z2940 57),(R Z6502 u98 98),(R (R Z1365 u28 28) u155 155)⟩,⟨Z1850,Z3382,Z1850,Z1850⟩⟩,⟨⟨(R u1 Z392 1),Z2242,(R (R Z5172 u20 20) u84 84),(R u1 Z392 1)⟩,⟨Z864,(R Z2612 u98 98),(R (R Z5822 u63 63) u127 127),Z864⟩,⟨(R u126 Z1536 126),(R u126 (R u121 Z2992 121) 126),Z6634,(R u126 Z1536 126)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z3645,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u71 Z2022 71),(R (R Z4990 u63 63) u127 127),(R u65 Z23 65)⟩,⟨(R u76 (R Z596 u75 75) 76),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z5472 u63 63) u127 127),(R u76 (R Z596 u75 75) 76)⟩,⟨Z1108,Z2695,Z6058,Z1108⟩,⟨Z1730,(R u126 (R u121 Z3156 121) 126),Z1730,Z1730⟩⟩,⟨⟨(R (R Z163 u3 3) u12 12),(R u57 Z2089 57),(R (R Z5096 u20 20) u84 84),(R (R Z163 u3 3) u12 12)⟩,⟨(R u7 Z720 7),(R u107 Z2428 107),(R (R Z5571 u63 63) u127 127),(R u7 Z720 7)⟩,⟨Z1235,(R (R (R Z2874 u87 87) u117 117) u120 120),Z6394,Z1235⟩,⟨Z1827,(R (R Z3315 u120 120) u127 127),Z1827,Z1827⟩⟩,⟨⟨(R u7 Z335 7),(R Z2187 u98 98),(R (R (R (R Z5137 u20 20) u63 63) u84 84) u127 127),(R u7 Z335 7)⟩,⟨Z811,(R u121 Z2535 121),(R (R Z5701 u63 63) u127 127),Z811⟩,⟨(R u76 Z1426 76),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6530,(R u76 Z1426 76)⟩,⟨(R Z1865 u98 98),Z3425,(R Z1865 u98 98),(R Z1865 u98 98)⟩⟩,⟨⟨(R u26 Z450 26),Z2259,(R (R Z5181 u20 20) u84 84),(R u26 Z450 26)⟩,⟨(R (R Z911 u84 84) u90 90),Z2646,(R (R Z5852 u63 63) u127 127),(R (R Z911 u84 84) u90 90)⟩,⟨Z1554,(R u57 Z3022 57),Z6682,Z1554⟩,⟨(R Z1975 u98 98),Z3823,(R Z1975 u98 98),(R Z1975 u98 98)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u56 Z2044 56),(R (R Z5046 u63 63) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z628,Z2346,(R (R Z5502 u63 63) u127 127),Z628⟩,⟨Z1126,(R (R Z2714 u84 84) u120 120),Z6094,Z1126⟩,⟨(R (R Z1789 u3 3) u43 43),(R u126 Z3201 126),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩⟩,⟨⟨(R u76 Z185 76),(R u121 Z2119 121),(R (R Z5105 u20 20) u84 84),(R u76 Z185 76)⟩,⟨(R u80 (R u71 Z733 71) 80),(R Z2451 u127 127),Z5615,(R u80 (R u71 Z733 71) 80)⟩,⟨(R u121 Z1279 121),(R u56 Z2885 56),Z6422,(R u121 Z1279 121)⟩,⟨Z1831,Z3323,Z1831,Z1831⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R u107 Z2226 107),(R (R Z5146 u20 20) u84 84),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u1 Z827 1),Z2576,(R (R Z5737 u63 63) u127 127),(R u1 Z827 1)⟩,⟨Z1447,(R u121 Z2953 121),(R Z6554 u28 28),Z1447⟩,⟨(R Z1870 u98 98),Z3498,(R Z1870 u98 98),(R Z1870 u98 98)⟩⟩,⟨⟨(R u76 Z479 76),(R u107 Z2274 107),(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127),(R u76 Z479 76)⟩,⟨(R (R Z940 u3 3) u20 20),Z2661,(R Z5962 u75 75),(R (R Z940 u3 3) u20 20)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u121 Z3048 121),Z6710,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u7 Z1992 7),(R (R Z4906 u20 20) u84 84),(R u7 Z1992 7),(R u7 Z1992 7)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2067,(R (R Z5068 u20 20) u84 84),(R u1 Z38 1)⟩,⟨(R Z646 u69 69),(R u126 Z2384 126),Z5515,(R Z646 u69 69)⟩,⟨(R u7 Z1139 7),(R (R (R (R u53 Z2740 53) u54 54) u61 61) u181 181),Z6164,(R u7 Z1139 7)⟩,⟨(R u107 Z1808 107),(R u126 Z3205 126),(R u107 Z1808 107),(R u107 Z1808 107)⟩⟩,⟨⟨Z288,Z2136,(R (R Z5117 u20 20) u84 84),Z288⟩,⟨(R u71 Z751 71),(R u80 Z2489 80),(R (R Z5637 u63 63) u127 127),(R u71 Z751 71)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R u56 (R Z2900 u54 54) 56) u64 64) u184 184),Z6450,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1836,Z3353,Z1836,Z1836⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R u107 (R Z2238 u75 75) 107),(R (R Z5152 u20 20) u84 84),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u65 Z845 65),(R Z2607 u98 98),(R (R Z5773 u63 63) u127 127),(R u65 Z845 65)⟩,⟨Z1496,(R u121 Z2961 121),(R Z6610 u98 98),Z1496⟩,⟨(R (R Z1920 u69 69) u117 117),Z3545,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩⟩,⟨⟨(R (R (R Z517 u3 3) u12 12) u43 43),(R u107 (R u76 Z2278 76) 107),(R (R Z5291 u63 63) u127 127),(R (R (R Z517 u3 3) u12 12) u43 43)⟩,⟨(R (R Z967 u67 67) u84 84),(R u56 Z2667 56),Z5986,(R (R Z967 u67 67) u84 84)⟩,⟨(R u80 Z1638 80),Z3071,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u71 Z2007 71),(R (R Z4914 u20 20) u84 84),(R u71 Z2007 71),(R u71 Z2007 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11007 ok11007)
