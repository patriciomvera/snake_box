import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s25154 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12885426183) (lf 155653) (lf 155653)) (node (lf 11544076450) (lf 11543429164) (lf 11544076450) (lf 11544076450)) (node (lf 12249124497688531337228) (lf 9371864826031473524794) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8121147447) (lf 7453160222693544607756) (lf 8121147447) (lf 8121147447))) (node (node (lf 1138699) (lf 105557411676171) (lf 1138699) (lf 1138699)) (node (lf 11745452199) (lf 13691027532) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038389123694614) (lf 9150593976835685220424) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3211529) (lf 82473304375316) (lf 3211529) (lf 3211529))) (node (node (lf 1204243) (lf 1144034161448697946) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 8265060173910305767468) (lf 1564735) (lf 1564735)) (node (lf 1144037465621381278) (lf 1103490769484300296) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3350935) (lf 909828290133966874) (lf 3350935) (lf 3350935))) (node (node (lf 120407194837147) (lf 126454307012636) (lf 120407194837147) (lf 120407194837147)) (node (lf 98531217821732469624815622) (lf 1008926169741606964) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15839543466) (lf 101166881873968) (lf 15839543466) (lf 15839543466)) (node (lf 3187075) (lf 7453340383171314171946) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 15033491552) (lf 1335435) (lf 1335435)) (node (lf 10994520702000933650442) (lf 819252) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465227) (lf 9371981919621785370682) (lf 5436465227) (lf 5436465227)) (node (lf 1153058410315284664) (lf 90169349013516) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 112710479126669) (lf 102260353220619) (lf 112710479126669) (lf 112710479126669)) (node (lf 105564995944592) (lf 17046683734) (lf 105564995944592) (lf 105564995944592)) (node (lf 8120868889) (lf 9372062994310682837068) (lf 8120868889) (lf 8120868889)) (node (lf 3277079) (lf 891813891221798932) (lf 3277079) (lf 3277079))) (node (node (lf 29139004465171) (lf 102264782405656) (lf 29139004465171) (lf 29139004465171)) (node (lf 864796144299262110) (lf 105557411676212) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6913024035) (lf 134702523645972) (lf 6913024035) (lf 6913024035)) (node (lf 3440973) (lf 11812061232) (lf 3440973) (lf 3440973))) (node (node (lf 1279038238836817932) (lf 900805692213346332) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 44535120453641) (lf 1035930175722176566) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523735087) (lf 1103509465208782916) (lf 8523735087) (lf 8523735087)) (node (lf 702645114081869848) (lf 999903583229689918) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 9463472261) (lf 94561490010123) (lf 9463472261) (lf 9463472261)) (node (lf 11068532859376786292748) (lf 105565599039546) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6510223437) (lf 981890278594658368) (lf 6510223437) (lf 6510223437)) (node (lf 1941693) (lf 8560036924712169029644) (lf 1941693) (lf 1941693))) (node (node (lf 385035) (lf 981896878281670732) (lf 385035) (lf 385035)) (node (lf 11437512784544503578646) (lf 94561624293420) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245066955) (lf 119853479051350) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309863) (lf 7674584207470803320854) (lf 3309863) (lf 3309863))) (node (node (lf 85772108734596) (lf 83568521281560) (lf 85772108734596) (lf 85772108734596)) (node (lf 1153027620096901296) (lf 1144016568389681204) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 65428391780423) (lf 2007224) (lf 65428391780423) (lf 65428391780423)) (node (lf 3408225) (lf 114362765934666) (lf 3408225) (lf 3408225))) (node (node (lf 6375596059) (lf 9371783744745506291740) (lf 6375596059) (lf 6375596059)) (node (lf 110514274869385) (lf 1035940071326974006) (lf 110514274869385) (lf 110514274869385)) (node (lf 1007735) (lf 7453151213295266594824) (lf 1007735) (lf 1007735)) (node (lf 774704900767711243) (lf 127555697754216) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 1368199) (lf 1144008871808172043) (lf 1368199) (lf 1368199)) (node (lf 8707655931444491223180) (lf 12885721152) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107603027) (lf 981894675970031688) (lf 6107603027) (lf 6107603027)) (node (lf 17249067233) (lf 7453340366678639755276) (lf 17249067233) (lf 17249067233))) (node (node (lf 1695919) (lf 139646433132555) (lf 1695919) (lf 1695919)) (node (lf 105016045559979) (lf 8043618180232095678508) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690034775) (lf 1144037459110953056) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375413) (lf 107762474844186) (lf 3375413) (lf 3375413))) (node (node (lf 84122774184073) (lf 1008889885857857560) (lf 84122774184073) (lf 84122774184073)) (node (lf 55530505183301) (lf 112155823800372) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273498697) (lf 1103496268921569316) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375473) (lf 7453340379872779288612) (lf 3375473) (lf 3375473))) (node (node (lf 11476967587) (lf 85768618557468) (lf 11476967587) (lf 11476967587)) (node (lf 120410416455883) (lf 7527136375461634375738) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023635) (lf 936849886690279432) (lf 2023635) (lf 2023635)) (lf 1008892087766876188)))) (node (node (node (node (lf 548883) (lf 13422878792) (lf 548883) (lf 548883)) (node (lf 10846928735012479320070) (lf 126455380754476) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 121509793849485) (lf 102261292957754) (lf 121509793849485) (lf 121509793849485)) (node (lf 7986798679) (lf 6051225687487578062860) (lf 7986798679) (lf 7986798679))) (node (node (lf 614411) (lf 9328836662) (lf 614411) (lf 614411)) (node (lf 4362477615) (lf 704596) (lf 4362477615) (lf 4362477615)) (node (lf 5839167513) (lf 9372062992111659581512) (lf 5839167513) (lf 5839167513)) (node (lf 3326217) (lf 6125012668180596998164) (lf 3326217) (lf 3326217))) (node (node (lf 5570224147) (lf 1144037459110920203) (lf 5570224147) (lf 5570224147)) (node (lf 35738356211743) (lf 1008900880974118956) (lf 35738356211743) (lf 35738356211743)) (node (lf 193520556818512) (lf 134699302109192) (lf 193520556818512) (lf 193520556818512)) (node (lf 3473729) (lf 8560172040397571784730) (lf 3473729) (lf 3473729))) (node (node (lf 102815008776339) (lf 8043555121041219354652) (lf 102815008776339) (lf 102815008776339)) (node (lf 927851487757353094) (lf 1144037459110920244) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1941613) (lf 1103490772168654896) (lf 1941613) (lf 1941613)) (node (lf 3416479) (lf 882806693846089776) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597603) (lf 819211) (lf 1597603) (lf 1597603)) (node (lf 11611234467) (lf 12482723894) (lf 11611234467) (lf 11611234467)) (node (lf 5302214727) (lf 8043699256020504772672) (lf 5302214727) (lf 5302214727)) (node (lf 1007707) (lf 12349177868) (lf 1007707) (lf 1007707))) (node (node (lf 112711552835717) (lf 900825483422728203) (lf 112711552835717) (lf 112711552835717)) (node (lf 3557187603) (lf 136354072559706) (lf 3557187603) (lf 3557187603)) (node (lf 8120770585) (lf 139646433149012) (lf 8120770585) (lf 8120770585)) (node (lf 3277083) (lf 7453340371076686266388) (lf 3277083) (lf 3277083))) (node (node (lf 46732801155093) (lf 10201251864) (lf 46732801155093) (lf 46732801155093)) (node (lf 1144019871287591070) (lf 119852807667764) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1859747) (lf 16442900502) (lf 1859747) (lf 1859747)) (node (lf 3178833) (lf 13557497930) (lf 3178833) (lf 3178833))) (node (node (lf 103914386186381) (lf 981870486713974812) (lf 103914386186381) (lf 103914386186381)) (node (lf 5436416069) (lf 105558888153142) (lf 5436416069) (lf 5436416069)) (node (lf 7449976881) (lf 134703462858822) (lf 7449976881) (lf 7449976881)) (node (lf 83572212269080) (lf 936856486981271620) (lf 83572212269080) (lf 83572212269080)))) (node (node (node (lf 10000375941) (lf 864785690750451723) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 119859250413626) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573325) (lf 1035933474257403968) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826438225983) (lf 7453250294686092181516) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1187979) (lf 112159514984524) (lf 1187979) (lf 1187979)) (node (lf 16644571321) (lf 981879282806980652) (lf 16644571321) (lf 16644571321)) (node (lf 999920078253867210) (lf 1144037459110920278) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260715) (lf 855785094336987158) (lf 3260715) (lf 3260715))) (node (node (lf 84023517438318590189256710) (lf 83568655515672) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 13356277955) (lf 105558888153140) (lf 13356277955) (lf 13356277955)) (node (lf 128108608643271) (lf 13556949066) (lf 128108608643271) (lf 128108608643271)) (node (lf 3375461) (lf 127557308317776) (lf 3375461) (lf 3375461))) (node (node (lf 10671579287) (lf 7527172387765978988572) (lf 10671579287) (lf 10671579287)) (node (lf 128107132035269) (lf 6711574582) (lf 128107132035269) (lf 128107132035269)) (node (lf 1007715) (lf 84671522357256) (lf 1007715) (lf 1007715)) (node (lf 85765531074571) (lf 8560181070686570725444) (lf 85765531074571) (lf 85765531074571)))) (node (node (node (lf 9739988966106397196292) (lf 109955995041803) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719403) (lf 112163608428616) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 1117002666804412488) (lf 14698569923) (lf 14698569923)) (node (lf 17248821441) (lf 7453376395475658784780) (lf 17248821441) (lf 17248821441))) (node (node (lf 3288473613) (lf 123151745466379) (lf 3288473613) (lf 3288473613)) (node (lf 102816351084699) (lf 864785693166534700) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364451407) (lf 16443179131) (lf 69825364451407) (lf 69825364451407)) (node (lf 3506485) (lf 6272631660065350516762) (lf 3506485) (lf 3506485))) (node (node (lf 84122707067016) (lf 94568469331996) (lf 84122707067016) (lf 84122707067016)) (node (lf 112713432342661) (lf 1144026463994478644) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258185) (lf 1103478676869480486) (lf 7047258185) (lf 7047258185)) (node (lf 3482023) (lf 7453376408669798318116) (lf 3482023) (lf 3482023))) (node (node (lf 12013854883) (lf 9150593952646429409308) (lf 12013854883) (lf 12013854883)) (node (lf 13893198019) (lf 8265006138411358617658) (lf 13893198019) (lf 13893198019)) (node (lf 1728691) (lf 7453340364479616499720) (lf 1728691) (lf 1728691)) (lf 1144000075715018763)))) (node (node (node (node (lf 1138821) (lf 688139) (lf 1138821) (lf 1138821)) (node (lf 95668720124038) (lf 12482723892) (lf 95668720124038) (lf 95668720124038)) (node (lf 130305886822541) (lf 102261292974138) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712130791) (lf 828747003226963980) (lf 16712130791) (lf 16712130791))) (node (node (lf 1663115) (lf 123154631229494) (lf 1663115) (lf 1663115)) (node (lf 11215908654132681342992) (lf 15435874388) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8120885321) (lf 112156897607756) (lf 8120885321) (lf 8120885321)) (node (lf 3162383) (lf 12349243412) (lf 3162383) (lf 3162383))) (node (node (lf 14161191059) (lf 1117019160754192486) (lf 14161191059) (lf 14161191059)) (node (lf 96114251527134608856825886) (lf 1008900880974135340) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 140752589668572) (lf 1103496267310956556) (lf 140752589668572) (lf 140752589668572)) (node (lf 3162439) (lf 999883787054333978) (lf 3162439) (lf 3162439))) (node (node (lf 6862900449933387776138) (lf 85765531271196) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1035941177349128326) (lf 1117019159478976564) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315693645) (lf 134703329247300) (lf 7315693645) (lf 7315693645)) (node (lf 3539325) (lf 7453340386469849055280) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1409359877) (lf 15436177510) (lf 1409359877) (lf 1409359877)) (node (lf 12550758563) (lf 688182) (lf 12550758563) (lf 12550758563)) (node (lf 14027448523) (lf 981890277923520576) (lf 14027448523) (lf 14027448523)) (node (lf 2105589) (lf 111060070252556) (lf 2105589) (lf 2105589))) (node (node (lf 7527046280383705464964) (lf 981890277923356683) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 102266595197074) (lf 136354475212896) (lf 102266595197074) (lf 102266595197074)) (node (lf 50033349713947) (lf 123152013983828) (lf 50033349713947) (lf 50033349713947)) (node (lf 3473693) (lf 84672461881366) (lf 3473693) (lf 3473693))) (node (node (lf 83418980732527781374738436) (lf 126454038577176) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 21475369022) (lf 139646432886836) (lf 21475369022) (lf 21475369022)) (node (lf 107598678076771388835266596) (lf 16442933274) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277145) (lf 111063425695806) (lf 3277145) (lf 3277145))) (node (node (lf 846763051944411276) (lf 1144000075715231772) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4899512329) (lf 1035933474257109046) (lf 4899512329) (lf 4899512329)) (node (lf 7315726385) (lf 134704133947472) (lf 7315726385) (lf 7315726385)) (node (lf 83572212531224) (lf 936857586492899398) (lf 83572212531224) (lf 83572212531224)))) (node (node (node (lf 13221666949) (lf 94563771711499) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125901) (lf 136351925076026) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085524113) (lf 918844280784126024) (lf 123709085524113) (lf 123709085524113)) (node (lf 141304358756543) (lf 8191147079233580695564) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1695889) (lf 9328836692) (lf 1695889) (lf 1695889)) (node (lf 1531963) (lf 837764092583657516) (lf 1531963) (lf 1531963)) (node (lf 999919527894007962) (lf 1144050653250650198) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3440941) (lf 101165136986134) (lf 3440941) (lf 3440941))) (node (node (lf 83573018345606) (lf 900803493995544600) (lf 83573018345606) (lf 83573018345606)) (node (lf 13624729795) (lf 918844280247222324) (lf 13624729795) (lf 13624729795)) (node (lf 1108013067185963174) (lf 14899126366) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3506533) (lf 7010555471708161441828) (lf 3506533) (lf 3506533))) (node (node (lf 14966579351) (lf 8265042150715703230492) (lf 14966579351) (lf 14966579351)) (node (lf 1044949476249747652) (lf 6711590966) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 811059) (lf 111059801817096) (lf 811059) (lf 811059)) (node (lf 918820095219302428) (lf 1044942873072304196) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 9740205143287027277830) (lf 5771788299) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3154468903) (lf 123158724870216) (lf 3154468903) (lf 3154468903)) (node (lf 12544308434414017740820) (lf 1035937872303800392) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3227907) (lf 7674755338759085572108) (lf 3227907) (lf 3227907))) (node (node (lf 5436219409) (lf 139646433148939) (lf 5436219409) (lf 5436219409)) (node (lf 846779546229620890) (lf 900814489111822380) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 140202833862863) (lf 1103466580228128776) (lf 140202833862863) (lf 140202833862863)) (node (lf 3424567) (lf 6494019610548032061466) (lf 3424567) (lf 3424567))) (node (node (lf 1269787) (lf 105563585773596) (lf 1269787) (lf 1269787)) (node (lf 109964384813188) (lf 6711574580) (lf 109964384813188) (lf 109964384813188)) (node (lf 136355080093896) (lf 1103509463195516966) (lf 136355080093896) (lf 136355080093896)) (node (lf 3252619) (lf 999900283486847014) (lf 3252619) (lf 3252619))) (node (node (lf 8338730055520019054755) (lf 9372062967922403770396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 900822185693216826) (lf 1679437) (lf 1679437)) (node (lf 958565) (lf 7674737322161552801800) (lf 958565) (lf 958565)) (lf 1105972)))) (node (node (node (node (lf 1138823) (lf 704523) (lf 1138823) (lf 1138823)) (node (lf 1035923583015338118) (lf 688180) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898132620) (lf 981886980059775034) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 141303956300009) (lf 7453178237092054122508) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 80999653353768227677749252) (lf 900822184887795723) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105564995961004) (lf 15033172054) (lf 105564995961004) (lf 105564995961004)) (node (lf 8120967253) (lf 112156897624140) (lf 8120967253) (lf 8120967253)) (node (lf 3326223) (lf 111060607123476) (lf 3326223) (lf 3326223))) (node (node (lf 12013756563) (lf 702645110525100056) (lf 12013756563) (lf 12013756563)) (node (lf 140200686117039) (lf 9150593961442522431532) (lf 140200686117039) (lf 140200686117039)) (node (lf 1859683) (lf 675621316220600340) (lf 1859683) (lf 1859683)) (node (lf 3293511) (lf 111062083518506) (lf 3293511) (lf 3293511))) (node (node (lf 1286173) (lf 85768618278940) (lf 1286173) (lf 1286173)) (node (lf 57729259987013) (lf 102260219002934) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941677) (lf 16443179118) (lf 1941677) (lf 1941677)) (node (lf 3441023) (lf 8560289146082511536176) (lf 3441023) (lf 3441023)))) (node (node (node (lf 2483134469) (lf 16644137080) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 819254) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 1144019866924777536) (lf 14966972619) (lf 14966972619)) (node (lf 2007277) (lf 828753600296828940) (lf 2007277) (lf 2007277))) (node (node (lf 253969) (lf 112155823800331) (lf 253969) (lf 253969)) (node (lf 11363716796102272647188) (lf 17046683748) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12765696388194831515674) (lf 136347495727188) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162407) (lf 114359276273686) (lf 3162407) (lf 3162407))) (node (node (lf 702645114753925252) (lf 774702704428941336) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 141300197744817) (lf 981886979388424244) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029942616135) (lf 1103509462390210586) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473755) (lf 12751585342) (lf 3473755) (lf 3473755))) (node (node (lf 8117414155484147122316) (lf 8043618171436002656284) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729796874249) (lf 109956934729782) (lf 57729796874249) (lf 57729796874249)) (node (lf 1657385143260479536) (lf 7453115184498247565320) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 1008889888743620632) (lf 936859785516154954) (lf 1008889888743620632) (lf 1008889888743620632)))) (node (node (node (lf 319495) (lf 1008900883859898412) (lf 319495) (lf 319495)) (node (lf 103915460010125) (lf 12885590080) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229322158224) (lf 918844281857867848) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1153061708849987774) (lf 936849886958714892) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1302663) (lf 123154631229524) (lf 1302663) (lf 1302663)) (node (lf 11585104751532957909034) (lf 981879282806997036) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101305037) (lf 1117012562409193562) (lf 15101305037) (lf 15101305037)) (node (lf 3178801) (lf 91269800181786) (lf 3178801) (lf 3178801))) (node (node (lf 13745439023113) (lf 83568655761432) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235375299) (lf 1008916274136809524) (lf 15235375299) (lf 15235375299)) (node (lf 1108012517094375590) (lf 134702523777060) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3424615) (lf 855785095276511268) (lf 3424615) (lf 3424615))) (node (node (lf 2885984291) (lf 85767679016988) (lf 2885984291) (lf 2885984291)) (node (lf 1044949476249747592) (lf 126450683117622) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2007267) (lf 855785093397463048) (lf 2007267) (lf 2007267)) (node (lf 85771235803164) (lf 8560289163674697580624) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 7379382255801213173892) (lf 123154631229492) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449468967) (lf 13690896460) (lf 7449468967) (lf 7449468967)) (node (lf 5839052823) (lf 8486484168583169130568) (lf 5839052823) (lf 5839052823)) (node (lf 3449251) (lf 8560289126291302236172) (lf 3449251) (lf 3449251))) (node (node (lf 11879456905) (lf 119853479051275) (lf 11879456905) (lf 11879456905)) (node (lf 12953559213) (lf 8486403088396713525292) (lf 12953559213) (lf 12953559213)) (node (lf 1144037465621479630) (lf 1103478674856214536) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3473723) (lf 765696606430642202) (lf 3473723) (lf 3473723))) (node (node (lf 85231410240267290920763402) (lf 10469687324) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 56630151028807) (lf 119852807929908) (lf 56630151028807) (lf 56630151028807)) (node (lf 16644907208) (lf 1103490771766001706) (lf 16644907208) (lf 16644907208)) (node (lf 3449251) (lf 8560289140584953397286) (lf 3449251) (lf 3449251))) (node (node (lf 55528894275589) (lf 105564659515436) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535388872717) (lf 8486403096093294919738) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023543) (lf 7453151215494289850380) (lf 2023543) (lf 2023543)) (lf 442379))))) (node (node (node (node (node (lf 286725) (lf 12886007872) (lf 286725) (lf 286725)) (node (lf 11074289796) (lf 119858310889516) (lf 11074289796) (lf 11074289796)) (node (lf 114912724082885) (lf 102260353433658) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523800679) (lf 8191029985643268849676) (lf 8523800679) (lf 8523800679))) (node (node (lf 106507) (lf 5637586955) (lf 106507) (lf 106507)) (node (lf 12819226795) (lf 126457528238156) (lf 12819226795) (lf 12819226795)) (node (lf 6510272597) (lf 1035937872303915080) (lf 6510272597) (lf 6510272597)) (node (lf 3227913) (lf 6272568606372032331796) (lf 3227913) (lf 3227913))) (node (node (lf 1543675923) (lf 123152013983755) (lf 1543675923) (lf 1543675923)) (node (lf 35738356244535) (lf 918828888695078956) (lf 35738356244535) (lf 35738356244535)) (node (lf 1144036915530023070) (lf 1103496267042521096) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3375425) (lf 936849887898239002) (lf 3375425) (lf 3375425))) (node (node (lf 102814874558611) (lf 136349911810076) (lf 102814874558611) (lf 102814874558611)) (node (lf 98531217821735768226848774) (lf 119853479051316) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15839346858) (lf 134702523875376) (lf 15839346858) (lf 15839346858)) (node (lf 3219847) (lf 8191210146121038413866) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597579) (lf 15033171979) (lf 1597579) (lf 1597579)) (node (lf 102816082665643) (lf 15435874356) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465223) (lf 9372062984415078187066) (lf 5436465223) (lf 5436465223)) (node (lf 1121531563521933496) (lf 91268860657676) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 112711552868493) (lf 981886979388424203) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 123159932829786) (lf 1466419) (lf 1466419)) (node (lf 8120967241) (lf 123151745466452) (lf 8120967241) (lf 8120967241)) (node (lf 3293463) (lf 909828289731313684) (lf 3293463) (lf 3293463))) (node (node (lf 46732801122323) (lf 109961363914776) (lf 46732801122323) (lf 46732801122323)) (node (lf 1144019871287689390) (lf 112155286749236) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1892579) (lf 1103496267847827476) (lf 1892579) (lf 1892579)) (node (lf 3457357) (lf 12752191550) (lf 3457357) (lf 3457357))) (node (node (lf 156132597465100) (lf 918820090991263772) (lf 156132597465100) (lf 156132597465100)) (node (lf 7047028807) (lf 1144016568389681206) (lf 7047028807) (lf 7047028807)) (node (lf 13503584176538181550126) (lf 134703328641092) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 10201653272) (lf 104465953570878) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 10000343173) (lf 94567328546860) (lf 10000343173) (lf 10000343173)) (node (lf 11068532857727317475340) (lf 109963645616186) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436448785) (lf 8486484164185122619456) (lf 5436448785) (lf 5436448785)) (node (lf 1810621) (lf 747674511339733004) (lf 1810621) (lf 1810621))) (node (node (lf 647199) (lf 1008918473160097803) (lf 647199) (lf 647199)) (node (lf 11437512780695877238806) (lf 837764092583641132) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245066907) (lf 1117012562409111638) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162411) (lf 828759098526138390) (lf 3162411) (lf 3162411))) (node (node (lf 1237015) (lf 83568655499288) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 900825483422728244) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 16443228222) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490145) (lf 122059347443786) (lf 3490145) (lf 3490145))) (node (node (lf 4228112407) (lf 864776897073512476) (lf 4228112407) (lf 4228112407)) (node (lf 128107132035271) (lf 1144026463994478646) (lf 128107132035271) (lf 128107132035271)) (node (lf 974947) (lf 82472499068936) (lf 974947) (lf 974947)) (node (lf 774704907143184412) (lf 7674728344649111994430) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1630343) (lf 3624304651) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488486540) (lf 126456722931776) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5704933443) (lf 1008916274136907848) (lf 5704933443) (lf 5704933443)) (node (lf 17249067201) (lf 7674701295563557027852) (lf 17249067201) (lf 17249067201))) (node (node (lf 7600842271574581133446) (lf 139647305891924) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015911276715) (lf 9150422824656682041388) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825498701915) (lf 9372063005305799114848) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391797) (lf 108861986488346) (lf 3391797) (lf 3391797))) (node (node (lf 101715094462613) (lf 83569595301912) (lf 101715094462613) (lf 101715094462613)) (node (lf 55531042054213) (lf 1008918473160097844) (lf 55531042054213) (lf 55531042054213)) (node (lf 8121032807) (lf 1103509463061299236) (lf 8121032807) (lf 8121032807)) (node (lf 3408241) (lf 7305793448880598712356) (lf 3408241) (lf 3408241))) (node (node (lf 12013838499) (lf 1116978477548617756) (lf 12013838499) (lf 12013838499)) (node (lf 13893214411) (lf 864793388674187322) (lf 13893214411) (lf 13893214411)) (node (lf 2023603) (lf 999900281473581064) (lf 2023603) (lf 2023603)) (lf 85768618082315)))) (node (node (node (node (lf 548899) (lf 13691314252) (lf 548899) (lf 548899)) (node (lf 10847144907794593103878) (lf 136350985551916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130306155323589) (lf 1116994970223018042) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986798647) (lf 6125012663782550487052) (lf 7986798647) (lf 7986798647))) (node (node (lf 1155211) (lf 119852807667723) (lf 1155211) (lf 1155211)) (node (lf 4362477613) (lf 14630469716) (lf 4362477613) (lf 4362477613)) (node (lf 6510272585) (lf 112155958083660) (lf 6510272585) (lf 6510272585)) (node (lf 3195149) (lf 90169885884436) (lf 3195149) (lf 3195149))) (node (node (lf 10134659219) (lf 1144037459983581280) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956087) (lf 94564711563308) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025212113) (lf 1103478675124649996) (lf 123710025212113) (lf 123710025212113)) (node (lf 3506497) (lf 8191291202118238208026) (lf 3506497) (lf 3506497))) (node (node (lf 120407194820755) (lf 774704904525938716) (lf 120407194820755) (lf 120407194820755)) (node (lf 8486430125394151096454) (lf 126450683117620) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893029) (lf 1103496269726875696) (lf 893029) (lf 893029)) (node (lf 3441021) (lf 891813893100847152) (lf 3441021) (lf 3441021)))) (node (node (node (lf 7158066364012550996100) (lf 1138788) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550774955) (lf 12885426230) (lf 12550774955) (lf 12550774955)) (node (lf 6375989319) (lf 918839883811356736) (lf 6375989319) (lf 6375989319)) (node (lf 1007675) (lf 104463000387596) (lf 1007675) (lf 1007675))) (node (node (lf 112711552966797) (lf 918839882200645643) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959873587) (lf 139652607492186) (lf 3959873587) (lf 3959873587)) (node (lf 12691900407449786056728) (lf 119853479051348) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3375389) (lf 8560145015501272629268) (lf 3375389) (lf 3375389))) (node (node (lf 46732801187861) (lf 119856968712216) (lf 46732801187861) (lf 46732801187861)) (node (lf 1144019321196232862) (lf 123151745204276) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 57731139018789) (lf 1103478675795738646) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490133) (lf 13960151120) (lf 3490133) (lf 3490133))) (node (node (lf 121506572230797) (lf 1008892084880850972) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729796874309) (lf 981890277923356726) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944145) (lf 1103496271471706186) (lf 7449944145) (lf 7449944145)) (node (lf 83572212285464) (lf 999906881764573252) (lf 83572212285464) (lf 83572212285464)))) (node (node (node (lf 11074117765) (lf 918828887084204043) (lf 11074117765) (lf 11074117765)) (node (lf 103915460059301) (lf 123157785346106) (lf 103915460059301) (lf 103915460059301)) (node (lf 123709085573321) (lf 1116998268758032448) (lf 123709085573321) (lf 123709085573321)) (node (lf 14093884496544902529118) (lf 8191120057635816423436) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1187975) (lf 1117004867103031372) (lf 1187975) (lf 1187975)) (node (lf 136352328261784) (lf 1008900880973856812) (lf 136352328261784) (lf 136352328261784)) (node (lf 999920078253867162) (lf 126450683117654) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3309867) (lf 909828289865531414) (lf 3309867) (lf 3309867))) (node (node (lf 84023517546408279781031942) (lf 1008889885857595416) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13624713411) (lf 981890277923356724) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288199) (lf 13556998218) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391845) (lf 13959544912) (lf 3391845) (lf 3391845))) (node (node (lf 12819095707) (lf 900805693018800156) (lf 12819095707) (lf 12819095707)) (node (lf 114912455598217) (lf 126450682986550) (lf 114912455598217) (lf 114912455598217)) (node (lf 1007699) (lf 12349145096) (lf 1007699) (lf 1007699)) (node (lf 837755296490422283) (lf 8560199085085080240196) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 79791760533807327459983364) (lf 112155286732811) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719399) (lf 13422461000) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 1144024264971288648) (lf 14698569875) (lf 14698569875)) (node (lf 1157564758855778496) (lf 8191246158425383026700) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 5435957261) (lf 123154631229526) (lf 5435957261) (lf 5435957261)) (node (lf 855787295844221098) (lf 8486367059599694495788) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123710025195727) (lf 134705744666728) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522869) (lf 6493992588950267789338) (lf 3522869) (lf 3522869))) (node (node (lf 101165338640532) (lf 10469408796) (lf 101165338640532) (lf 101165338640532)) (node (lf 112163609419970) (lf 5772050484) (lf 112163609419970) (lf 112163609419970)) (node (lf 66527500738633) (lf 1103489671985922086) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539313) (lf 7674737337554715590692) (lf 3539313) (lf 3539313))) (node (node (lf 15235080355) (lf 1035913683048103964) (lf 15235080355) (lf 15235080355)) (node (lf 14698537163) (lf 864793389747929146) (lf 14698537163) (lf 14698537163)) (node (lf 1108019663920054450) (lf 7305793433487435923464) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1144000076588236828)))) (node (node (node (node (lf 1204357) (lf 1138772) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 12885426228) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898132676) (lf 1116994970223034426) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114783975) (lf 7010456379322219577356) (lf 17114783975) (lf 17114783975))) (node (node (lf 1155085) (lf 6711328779) (lf 1155085) (lf 1155085)) (node (lf 106114751783085) (lf 16643981396) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839069209) (lf 1035940071327039564) (lf 5839069209) (lf 5839069209)) (node (lf 3211535) (lf 104463537258516) (lf 3211535) (lf 3211535))) (node (node (lf 10403111059) (lf 1144050654123114616) (lf 10403111059) (lf 10403111059)) (node (lf 106115691405487) (lf 94564711579692) (lf 106115691405487) (lf 106115691405487)) (node (lf 1153045214564942032) (lf 936825696562053132) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211591) (lf 111061680865316) (lf 3211591) (lf 3211591))) (node (node (lf 8043492070650799079562) (lf 864776894657495068) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1646665) (lf 1144050653250650164) (lf 1646665) (lf 1646665)) (node (lf 7315693613) (lf 134703463465030) (lf 7315693613) (lf 7315693613)) (node (lf 3359103) (lf 8560145030894435418160) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2483101701) (lf 16643981319) (lf 2483101701) (lf 2483101701)) (node (lf 6862972516324592599178) (lf 704566) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448519) (lf 1008911876090396736) (lf 14027448519) (lf 14027448519)) (node (lf 2105581) (lf 114358605185036) (lf 2105581) (lf 2105581))) (node (node (lf 7527046286980976582794) (lf 1008911876090232843) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 29140480991253) (lf 139653010145376) (lf 29140480991253) (lf 29140480991253)) (node (lf 12765696389844703002698) (lf 1117015860944044116) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3490077) (lf 828747003898052630) (lf 3490077) (lf 3490077))) (node (node (lf 86321931657363) (lf 136349643374616) (lf 86321931657363) (lf 86321931657363)) (node (lf 21475369008) (lf 864793387331960884) (lf 21475369008) (lf 21475369008)) (node (lf 107598678076773038304034852) (lf 765696606900404250) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3359067) (lf 114361960628286) (lf 3359067) (lf 3359067))) (node (node (lf 990878240020267148) (lf 7084387479601361141788) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729259970569) (lf 1144019866924613686) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315529777) (lf 1103509466953613406) (lf 7315529777) (lf 7315529777)) (node (lf 83571944112152) (lf 999907981276201030) (lf 83571944112152) (lf 83571944112152)))) (node (node (node (lf 13221798021) (lf 94567328825388) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 139650460008506) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322191048) (lf 918844280918343752) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140204310257855) (lf 855785093665898508) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1302667) (lf 119852807913483) (lf 1302667) (lf 1302667)) (node (lf 34638576115739) (lf 864785690750533676) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305051) (lf 1008926170010091610) (lf 15101305051) (lf 15101305051)) (node (lf 3457325) (lf 7305766419586253045782) (lf 3457325) (lf 3457325))) (node (node (lf 86871620378758) (lf 900803494129762328) (lf 86871620378758) (lf 86871620378758)) (node (lf 14161600707) (lf 109956800512052) (lf 14161600707) (lf 14161600707)) (node (lf 1044962122311188646) (lf 16443572328) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3539301) (lf 7231916400593078714404) (lf 3539301) (lf 3539301))) (node (node (lf 14966841503) (lf 900805694092541980) (lf 14966841503) (lf 14966841503)) (node (lf 936859236700815496) (lf 139646433148982) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 679987) (lf 828759097586614280) (lf 679987) (lf 679987)) (node (lf 85767544340491) (lf 8560226107782356140102) (lf 85767544340491) (lf 85767544340491)))) (node (node (node (lf 110511187370117) (lf 9328836660) (lf 110511187370117) (lf 110511187370117)) (node (lf 4228243499) (lf 13422592072) (lf 4228243499) (lf 4228243499)) (node (lf 6376054855) (lf 1117002666804428872) (lf 6376054855) (lf 6376054855)) (node (lf 3260675) (lf 8191264172823892541452) (lf 3260675) (lf 3260675))) (node (node (lf 9731940489) (lf 139647305891926) (lf 9731940489) (lf 9731940489)) (node (lf 12953559227) (lf 900814489246040108) (lf 12953559227) (lf 12953559227)) (node (lf 140202833862815) (lf 16442785800) (lf 140202833862815) (lf 140202833862815)) (node (lf 3359035) (lf 7305676349792728727578) (lf 3359035) (lf 3359035))) (node (node (lf 32437673631771) (lf 109961632350236) (lf 32437673631771) (lf 32437673631771)) (node (lf 112163408068740) (lf 126450682986548) (lf 112163408068740) (lf 112163408068740)) (node (lf 16644907238) (lf 134701315375142) (lf 16644907238) (lf 16644907238)) (node (lf 3375481) (lf 1044936279760633894) (lf 3375481) (lf 3375481))) (node (node (lf 1351717) (lf 11543150636) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 900822185827434554) (lf 44535388921925) (lf 44535388921925)) (node (lf 958549) (lf 8560181037701221892104) (lf 958549) (lf 958549)) (lf 425995)))) (node (node (node (node (lf 1204359) (lf 14630838362) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 704564) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 9371927876426256826426) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905775456441) (lf 8191048000041778364428) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 81000834017446539126980612) (lf 918836583665713163) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318457409680) (lf 819286) (lf 97318457409680) (lf 97318457409680)) (node (lf 6510256153) (lf 1008918473428697164) (lf 6510256153) (lf 6510256153)) (node (lf 3195157) (lf 114359142055956) (lf 3195157) (lf 3195157))) (node (node (lf 14161240211) (lf 94568200896536) (lf 14161240211) (lf 14161240211)) (node (lf 140200686117023) (lf 1035922479141126188) (lf 140200686117023) (lf 140200686117023)) (node (lf 6913040483) (lf 16442884116) (lf 6913040483) (lf 6913040483)) (node (lf 3342663) (lf 12349472816) (lf 3342663) (lf 3342663))) (node (node (lf 15944730714125) (lf 1116978477548339228) (lf 15944730714125) (lf 15944730714125)) (node (lf 40136939708425) (lf 102260353220662) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906480301) (lf 1103509464806129726) (lf 15906480301) (lf 15906480301)) (node (lf 3473791) (lf 882809992917844030) (lf 3473791) (lf 3473791)))) (node (node (node (lf 4630618117) (lf 17046757502) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 15435874358) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 1008911876090413120) (lf 14966972615) (lf 14966972615)) (node (lf 2007261) (lf 7305658327697637818380) (lf 2007261) (lf 2007261))) (node (node (lf 385041) (lf 112159514853452) (lf 385041) (lf 385041)) (node (lf 1387172460461588500) (lf 136354877866086) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 104576584825607806998102042) (lf 139646433263700) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211559) (lf 122055857782806) (lf 3211559) (lf 3211559))) (node (node (lf 85772108734610) (lf 774702704563159064) (lf 85772108734610) (lf 85772108734610)) (node (lf 9445602264933595545776) (lf 1008908577555300404) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029942616103) (lf 16443015204) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490139) (lf 108864805060676) (lf 3490139) (lf 3490139))) (node (node (lf 990895282651824268) (lf 8264979100320919928860) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 7047028745) (lf 109957874253878) (lf 7047028745) (lf 7047028745)) (node (lf 1657384043480219696) (lf 7674476113383164837896) (lf 1657384043480219696) (lf 1657384043480219696)) (node (lf 1116976279532273688) (lf 999910180299456586) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 581639) (lf 94564711235595) (lf 581639) (lf 581639)) (node (lf 130303739076749) (lf 12885606464) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229187940496) (lf 8486421118188385828936) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 140754602934462) (lf 1044936278015803404) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 1433735) (lf 6711574539) (lf 1433735) (lf 1433735)) (node (lf 11585104751532957909018) (lf 94564711317548) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101304989) (lf 1144034160576069722) (lf 15101304989) (lf 15101304989)) (node (lf 3211569) (lf 93468823470106) (lf 3211569) (lf 3211569))) (node (node (lf 1677910037) (lf 1008889885857841176) (lf 1677910037) (lf 1677910037)) (node (lf 1613893) (lf 109957874253876) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 101166076616740) (lf 1908841) (lf 1908841)) (node (lf 3457383) (lf 909828290805055524) (lf 3457383) (lf 3457383))) (node (node (lf 2886000675) (lf 981870486714220572) (lf 2886000675) (lf 2886000675)) (node (lf 1044949476249731208) (lf 136347495727158) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2007251) (lf 882806691161735176) (lf 2007251) (lf 2007251)) (node (lf 981870486713761803) (lf 1044957166723465310) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 900799099506311300) (lf 6711312395) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702699) (lf 13690912844) (lf 11879702699) (lf 11879702699)) (node (lf 52232641470535) (lf 9150566955237920948296) (lf 52232641470535) (lf 52232641470535)) (node (lf 3482023) (lf 999876090472939532) (lf 3482023) (lf 3482023))) (node (node (lf 14026940553) (lf 119856096378970) (lf 14026940553) (lf 14026940553)) (node (lf 12953559197) (lf 9150485875051465343020) (lf 12953559197) (lf 12953559197)) (node (lf 1008928926708908190) (lf 134702523547656) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3506491) (lf 7674638252865355120666) (lf 3506491) (lf 3506491))) (node (node (lf 85232590957989897410068490) (lf 119857237147676) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 56630687899719) (lf 126450683002932) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906463915) (lf 909820591472197674) (lf 15906463915) (lf 15906463915)) (node (lf 3473785) (lf 999890384124100646) (lf 3473785) (lf 3473785))) (node (node (lf 10773132750418740527108) (lf 109962706092076) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12249124497688531386436) (lf 9150485882748046737466) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523817079) (lf 828744804203675660) (lf 8523817079) (lf 8523817079)) (lf 1138742))))) (node (node (node (node (node (lf 548869) (lf 12885426187) (lf 548869) (lf 548869)) (node (lf 11544076420) (lf 123156845821996) (lf 11544076420) (lf 11544076420)) (node (lf 114912724082829) (lf 981886979388637242) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800663) (lf 675616917301673996) (lf 8523800663) (lf 8523800663))) (node (node (lf 221195) (lf 9328820278) (lf 221195) (lf 221195)) (node (lf 12819226791) (lf 136353133035596) (lf 12819226791) (lf 12819226791)) (node (lf 5839167561) (lf 1117002666804543560) (lf 5839167561) (lf 5839167561)) (node (lf 3260681) (lf 7010438369321756573716) (lf 3260681) (lf 3260681))) (node (node (lf 1812111379) (lf 123154631262304) (lf 1812111379) (lf 1812111379)) (node (lf 69823350956091) (lf 94563772039212) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843297) (lf 1103503963624030216) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 999900282681540634) (lf 3408193) (lf 3408193))) (node (node (lf 120407060603027) (lf 139648446742556) (lf 120407060603027) (lf 120407060603027)) (node (lf 98531217821735768159698950) (lf 1144034160575987764) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129757540335786) (lf 101166881923120) (lf 129757540335786) (lf 129757540335786)) (node (lf 3375485) (lf 8560172049193664806954) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1335443) (lf 15033524320) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 16643981364) (lf 11745468587) (lf 11745468587)) (node (lf 6376005711) (lf 8043681241621995257920) (lf 6376005711) (lf 6376005711)) (node (lf 1153058410180968632) (lf 93467883945996) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 95118293049477) (lf 102261292744715) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691421747) (lf 14630551642) (lf 3691421747) (lf 3691421747)) (node (lf 6510157849) (lf 6711590996) (lf 6510157849) (lf 6510157849)) (node (lf 3162395) (lf 999900282278887444) (lf 3162395) (lf 3162395))) (node (node (lf 29139004497941) (lf 112160387203096) (lf 29139004497941) (lf 29139004497941)) (node (lf 1144019871287689374) (lf 5637586996) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15504007331) (lf 1103509461987557396) (lf 15504007331) (lf 15504007331)) (node (lf 3490125) (lf 13154844740) (lf 3490125) (lf 3490125))) (node (node (lf 86322065875085) (lf 85767544553500) (lf 86322065875085) (lf 86322065875085)) (node (lf 4899528713) (lf 918839882200645686) (lf 4899528713) (lf 4899528713)) (node (lf 7449976937) (lf 1103496271203270726) (lf 7449976937) (lf 7449976937)) (node (lf 10201686040) (lf 891820490707484740) (lf 10201686040) (lf 10201686040)))) (node (node (node (lf 11074084997) (lf 94561624227851) (lf 11074084997) (lf 11074084997)) (node (lf 11068532859376786243596) (lf 112162668904506) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6510223433) (lf 1008911876358930496) (lf 6510223433) (lf 6510223433)) (node (lf 1153055660864929980) (lf 7010528436916257636364) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 647215) (lf 1008918476045942860) (lf 647215) (lf 647215)) (node (lf 136902151184537) (lf 864785690750517292) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245001371) (lf 123152013983830) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195179) (lf 7010555464011580047382) (lf 3195179) (lf 3195179))) (node (node (lf 47832447000599) (lf 918817891968008216) (lf 47832447000599) (lf 47832447000599)) (node (lf 4765294659) (lf 918839882200645684) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 16443277380) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3514795) (lf 127556905664586) (lf 3514795) (lf 3514795))) (node (node (lf 6375596055) (lf 8486367050803601473564) (lf 6375596055) (lf 6375596055)) (node (lf 114912455614601) (lf 5772050486) (lf 114912455614601) (lf 114912455614601)) (node (lf 974931) (lf 7231799291609604079624) (lf 974931) (lf 974931)) (node (lf 85765396856843) (lf 8191246185913173721150) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 1122313) (lf 102258474123275) (lf 1122313) (lf 1122313)) (node (lf 8707709974640019669132) (lf 136352327729216) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107619411) (lf 109957874352200) (lf 6107619411) (lf 6107619411)) (node (lf 17249018081) (lf 8191210129628363997196) (lf 17249018081) (lf 17249018081))) (node (node (lf 1187857) (lf 119852807929867) (lf 1187857) (lf 1187857)) (node (lf 105015911276699) (lf 9371783753541599313964) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701911) (lf 1117019159478976612) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424565) (lf 111061009776666) (lf 3424565) (lf 3424565))) (node (node (lf 101715094462601) (lf 1116976278525362200) (lf 101715094462601) (lf 101715094462601)) (node (lf 55531042086981) (lf 112156897542196) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274569) (lf 134701181157412) (lf 7047274569) (lf 7047274569)) (node (lf 3441009) (lf 7453367401470543560740) (lf 3441009) (lf 3441009))) (node (node (lf 15235063971) (lf 981870487385358364) (lf 15235063971) (lf 15235063971)) (node (lf 13758980291) (lf 864793388808405050) (lf 13758980291) (lf 13758980291)) (node (lf 1859795) (lf 1044936277747367944) (lf 1859795) (lf 1859795)) (lf 85771235917852)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13690830859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912193109417990) (lf 139649520484396) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724033677) (lf 1144016568389894202) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986667575) (lf 6272586616372495335436) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269899) (lf 119856096297014) (lf 1269899) (lf 1269899)) (node (lf 3288702993) (lf 15033172052) (lf 3288702993) (lf 3288702993)) (node (lf 8120967255) (lf 981896874993287244) (lf 8120967255) (lf 8120967255)) (node (lf 3244301) (lf 91269397528596) (lf 3244301) (lf 3244301))) (node (node (lf 10403094675) (lf 136348770959460) (lf 10403094675) (lf 10403094675)) (node (lf 69823216705591) (lf 1035922479140995116) (lf 69823216705591) (lf 69823216705591)) (node (lf 1153045214564942032) (lf 1103490769752735756) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522881) (lf 8560226083593100328986) (lf 3522881) (lf 3522881))) (node (node (lf 120409073901723) (lf 8486276978811053899804) (lf 120409073901723) (lf 120409073901723)) (node (lf 1035937878814244998) (lf 136347495727156) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 893005) (lf 1103509463866605616) (lf 893005) (lf 893005)) (node (lf 3473789) (lf 1044936280431722544) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1089541) (lf 15436144742) (lf 1089541) (lf 1089541)) (node (lf 11745452195) (lf 13422362678) (lf 11745452195) (lf 11745452195)) (node (lf 7449731143) (lf 9371864829330008408128) (lf 7449731143) (lf 7449731143)) (node (lf 1007725) (lf 107761535320076) (lf 1007725) (lf 1007725))) (node (node (lf 6346382602072256233604) (lf 105558753935371) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550824099) (lf 15033204832) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 1035947767908483156) (lf 1794139) (lf 1794139)) (node (lf 3391773) (lf 8191264177221939052564) (lf 3391773) (lf 3391773))) (node (node (lf 46732801122309) (lf 123155503644696) (lf 46732801122309) (lf 46732801122309)) (node (lf 1581121) (lf 6711328820) (lf 1581121) (lf 1581121)) (node (lf 107598678076773038304280644) (lf 1103489670912180246) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3539285) (lf 14899675230) (lf 3539285) (lf 3539285))) (node (node (lf 103914386137229) (lf 85768618295324) (lf 103914386137229) (lf 103914386137229)) (node (lf 44535120437257) (lf 1008911876090232886) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944113) (lf 134703731294282) (lf 7449944113) (lf 7449944113)) (node (lf 837753097467133963) (lf 1044942878038360132) (lf 837753097467133963) (lf 837753097467133963)))) (node (node (node (lf 13221601413) (lf 94563637493771) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 12483067962) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556937) (lf 1144019866924908608) (lf 123709085556937) (lf 123709085556937)) (node (lf 14093884496544902529086) (lf 765688909849247756) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1302673) (lf 1144026463994478603) (lf 1302673) (lf 1302673)) (node (lf 16644513944) (lf 94564711301164) (lf 16644513944) (lf 16644513944)) (node (lf 999920078253801626) (lf 136347495727190) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3375405) (lf 936849887629803542) (lf 3375405) (lf 3375405))) (node (node (lf 711652314142883974) (lf 1035911484024471576) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 14161584323) (lf 105559827677236) (lf 14161584323) (lf 14161584323)) (node (lf 128108608413863) (lf 13959602256) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424613) (lf 127558247841886) (lf 3424613) (lf 3424613))) (node (node (lf 14966579355) (lf 900805693153017884) (lf 14966579355) (lf 14966579355)) (node (lf 128106595131529) (lf 139646433132598) (lf 128106595131529) (lf 128106595131529)) (node (lf 1007667) (lf 107761266884616) (lf 1007667) (lf 1007667)) (node (lf 864776894657298443) (lf 8560226106682844512324) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 9740205138888510980100) (lf 5637570571) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228259887) (lf 13422477384) (lf 4228259887) (lf 4228259887)) (node (lf 119860928987282) (lf 1008916274136924232) (lf 119860928987282) (lf 119860928987282)) (node (lf 3162371) (lf 8560181039900245147660) (lf 3162371) (lf 3162371))) (node (node (lf 3288473609) (lf 6711590923) (lf 3288473609) (lf 3288473609)) (node (lf 855787295844221082) (lf 9371810775139363586092) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202833862875) (lf 1103463281693196296) (lf 140202833862875) (lf 140202833862875)) (node (lf 3359031) (lf 7453223280784909303834) (lf 3359031) (lf 3359031))) (node (node (lf 101165338640520) (lf 10469425180) (lf 101165338640520) (lf 101165338640520)) (node (lf 918844288368394372) (lf 119852807913524) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8121032777) (lf 1103490771497566246) (lf 8121032777) (lf 8121032777)) (node (lf 3359091) (lf 855785095410728998) (lf 3359091) (lf 3359091))) (node (node (lf 12013887651) (lf 1116978477548732444) (lf 12013887651) (lf 12013887651)) (node (lf 14698504387) (lf 8486367067296275890234) (lf 14698504387) (lf 14698504387)) (node (lf 2007157) (lf 7674728314962298044424) (lf 2007157) (lf 2007157)) (lf 11543830572)))) (node (node (node (node (lf 1335429) (lf 704519) (lf 1335429) (lf 1335429)) (node (lf 126455045701766) (lf 13422362676) (lf 126455045701766) (lf 126455045701766)) (node (lf 8117504253868195217548) (lf 1144016568389910586) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2039929) (lf 7231817308207136849932) (lf 2039929) (lf 2039929))) (node (node (lf 42333143965709) (lf 139646432886795) (lf 42333143965709) (lf 42333143965709)) (node (lf 106114751766673) (lf 17046683732) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120885273) (lf 1117004865827668044) (lf 8120885273) (lf 8120885273)) (node (lf 3244303) (lf 107762072190996) (lf 3244303) (lf 3244303))) (node (node (lf 12013723795) (lf 85772107743256) (lf 12013723795) (lf 12013723795)) (node (lf 106115691405471) (lf 1035922479141011500) (lf 106115691405471) (lf 106115691405471)) (node (lf 140752589668560) (lf 1103509461450686476) (lf 140752589668560) (lf 140752589668560)) (node (lf 3227975) (lf 12349390886) (lf 3227975) (lf 3227975))) (node (node (lf 8043618172539944263818) (lf 900805692213329948) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 44535120453701) (lf 864793387331960886) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315497005) (lf 134704134553680) (lf 7315497005) (lf 7315497005)) (node (lf 3383707) (lf 7305793455477668479024) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630585349) (lf 16644104312) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 14630469686) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 105559827841088) (lf 14966989007) (lf 14966989007)) (node (lf 2105565) (lf 9396142092) (lf 2105565) (lf 2105565))) (node (node (lf 7527046286980775231620) (lf 105559827677195) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1387172460461703204) (lf 15435874404) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12765696389844703002650) (lf 1144037459110920276) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3522845) (lf 12349259798) (lf 3522845) (lf 3522845))) (node (node (lf 86321931657349) (lf 139648178307096) (lf 86321931657349) (lf 86321931657349)) (node (lf 106115691421873) (lf 102260219002932) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892455) (lf 765696607303057434) (lf 1892455) (lf 1892455)) (node (lf 3391835) (lf 122058542137406) (lf 3391835) (lf 3391835))) (node (node (lf 990895282651873428) (lf 7379535384781250838556) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 7047094345) (lf 918844280247222326) (lf 7047094345) (lf 7047094345)) (node (lf 7047094321) (lf 134705744560232) (lf 7047094321) (lf 7047094321)) (node (lf 83572212547608) (lf 1044943977549987910) (lf 83572212547608) (lf 83572212547608)))) (node (node (node (lf 73735) (lf 981879282806915083) (lf 73735) (lf 73735)) (node (lf 103915728511117) (lf 109964048269376) (lf 103915728511117) (lf 103915728511117)) (node (lf 941365585509941392) (lf 8043699260418551283784) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140754603131102) (lf 882806691430170636) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 1433739) (lf 119856096297044) (lf 1433739) (lf 1433739)) (node (lf 34638576050203) (lf 94563637575724) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853197) (lf 9150593986731289870426) (lf 14832853197) (lf 14832853197)) (node (lf 3506477) (lf 8191210135125922136086) (lf 3506477) (lf 3506477))) (node (node (lf 86871553228934) (lf 8265042148516679974936) (lf 86871553228934) (lf 86871553228934)) (node (lf 15235342531) (lf 109956934729780) (lf 15235342531) (lf 15235342531)) (node (lf 9076843046387410583718) (lf 1103478676735262756) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359079) (lf 7674638258362913259556) (lf 3359079) (lf 3359079))) (node (node (lf 1335331) (lf 8486403079600620503068) (lf 1335331) (lf 1335331)) (node (lf 8560226109437932765320) (lf 1144034160575987766) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 111830139851395718072385586) (lf 7231916385199915925512) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 85771235786780) (lf 8560289158177139441734) (lf 85771235786780) (lf 85771235786780)))) (node (node (node (lf 110511187435657) (lf 119852807651339) (lf 110511187435657) (lf 110511187435657)) (node (lf 7449468971) (lf 136352864600136) (lf 7449468971) (lf 7449468971)) (node (lf 6376054807) (lf 1144024264971305032) (lf 6376054807) (lf 6376054807)) (node (lf 3293443) (lf 909804097925365772) (lf 3293443) (lf 3293443))) (node (node (lf 11879456909) (lf 1008926169741606923) (lf 11879456909) (lf 11879456909)) (node (lf 12685107373) (lf 8043681230626878980140) (lf 12685107373) (lf 12685107373)) (node (lf 140202699612367) (lf 1103472077786349576) (lf 140202699612367) (lf 140202699612367)) (node (lf 3391803) (lf 7453250302382673575962) (lf 3391803) (lf 3391803))) (node (node (lf 50031738724379) (lf 112160655638556) (lf 50031738724379) (lf 50031738724379)) (node (lf 112163609419908) (lf 136347495596084) (lf 112163609419908) (lf 112163609419908)) (node (lf 15638249672) (lf 1103478677137915946) (lf 15638249672) (lf 15638249672)) (node (lf 3408249) (lf 101166210727974) (lf 3408249) (lf 3408249))) (node (node (lf 55528894275619) (lf 11543167020) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535388921869) (lf 8265042167208377647162) (lf 44535388921869) (lf 44535388921869)) (node (lf 958517) (lf 8560226073697495678984) (lf 958517) (lf 958517)) (lf 1138740)))) (node (node (node (node (lf 1597575) (lf 14630469643) (lf 1597575) (lf 1597575)) (node (lf 32438747504683) (lf 14630469684) (lf 32438747504683) (lf 32438747504683)) (node (lf 8707854109071898083468) (lf 9371954898024021098554) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 141303956185273) (lf 8559982881516640485388) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 95117487743109) (lf 102260219002891) (lf 95117487743109) (lf 95117487743109)) (node (lf 864788446912544912) (lf 15435874390) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120868937) (lf 1035940071327170636) (lf 8120868937) (lf 8120868937)) (node (lf 3162391) (lf 7453223277486374420500) (lf 3162391) (lf 3162391))) (node (node (lf 7748434236364146507923) (lf 10200973336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200551866543) (lf 1116987273641754668) (lf 140200551866543) (lf 140200551866543)) (node (lf 6778806339) (lf 1103473178103300116) (lf 6778806339) (lf 6778806339)) (node (lf 3375437) (lf 111062486171696) (lf 3375437) (lf 3375437))) (node (node (lf 156132597514260) (lf 837755296490635292) (lf 156132597514260) (lf 156132597514260)) (node (lf 5436416071) (lf 1008908577555300406) (lf 5436416071) (lf 5436416071)) (node (lf 8523735143) (lf 1103490773510832196) (lf 8523735143) (lf 8523735143)) (node (lf 3506559) (lf 891817192172601406) (lf 3506559) (lf 3506559)))) (node (node (node (lf 2483200005) (lf 17046683659) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 16643981366) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 105559827857472) (lf 1712209) (lf 1712209)) (node (lf 2007229) (lf 7453232280287582666764) (lf 2007229) (lf 2007229))) (node (node (lf 90119) (lf 112155958018059) (lf 90119) (lf 90119)) (node (lf 34638307581975) (lf 139653412798566) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610379350219) (lf 1117019159478976596) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227943) (lf 7231862349700968775702) (lf 3227943) (lf 3227943))) (node (node (lf 83572884127876) (lf 8486276976612030644248) (lf 83572884127876) (lf 83572884127876)) (node (lf 1153027620231151800) (lf 102261292744756) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 57731273252903) (lf 16443031590) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539291) (lf 111063828348996) (lf 3539291) (lf 3539291))) (node (node (lf 2080595991) (lf 837755299309240348) (lf 2080595991) (lf 2080595991)) (node (lf 114912455614661) (lf 1117002666804314166) (lf 114912455614661) (lf 114912455614661)) (node (lf 958547) (lf 81372987424776) (lf 958547) (lf 958547)) (node (lf 10469212171) (lf 1044946176573243466) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1122439) (lf 1116987273641295883) (lf 1122439) (lf 1122439)) (node (lf 6936768500368374268044) (lf 119859653066816) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728595) (lf 9150503904843137646664) (lf 1728595) (lf 1728595)) (node (lf 140204243140798) (lf 7231979437793722482700) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1433759) (lf 9328951380) (lf 1433759) (lf 1433759)) (node (lf 11585104751532957843482) (lf 1144008871808253996) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832738461) (lf 9372063002007264231514) (lf 14832738461) (lf 14832738461)) (node (lf 3244337) (lf 12349292570) (lf 3244337) (lf 3244337))) (node (node (lf 1677910025) (lf 83569595285528) (lf 1677910025) (lf 1677910025)) (node (lf 55530505150531) (lf 1035937872303685684) (lf 55530505150531) (lf 55530505150531)) (node (lf 7047274597) (lf 1103489671851704356) (lf 7047274597) (lf 7047274597)) (node (lf 3285391) (lf 999900283352629284) (lf 3285391) (lf 3285391))) (node (node (lf 3422904355) (lf 981870486714236956) (lf 3422904355) (lf 3422904355)) (node (lf 1663051) (lf 139646433263670) (lf 1663051) (lf 1663051)) (node (lf 2007219) (lf 891813890416492552) (lf 2007219) (lf 2007219)) (lf 981870490002604060))) (node (node (node (lf 900803497552822404) (lf 139646432870411) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11879702695) (lf 119860458373196) (lf 11879702695) (lf 11879702695)) (node (lf 52232641470487) (lf 1008916274405441608) (lf 52232641470487) (lf 52232641470487)) (node (lf 3383707) (lf 1044912086746726412) (lf 3383707) (lf 3383707))) (node (node (lf 14027202705) (lf 1117012563684425818) (lf 14027202705) (lf 14027202705)) (node (lf 12684992669) (lf 918828887621337132) (lf 12684992669) (lf 12684992669)) (node (lf 1144037465621479582) (lf 1103486371437723656) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3522875) (lf 8191147086930162090010) (lf 3522875) (lf 3522875))) (node (node (lf 87421711769747) (lf 123155772080156) (lf 87421711769747) (lf 87421711769747)) (node (lf 98530627489893313900199942) (lf 136347495612468) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15235375275) (lf 1103509463463952426) (lf 15235375275) (lf 15235375275)) (node (lf 3506553) (lf 999900283755282474) (lf 3506553) (lf 3506553))) (node (node (lf 10773348923200854310916) (lf 112161729380396) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12249124497688531386380) (lf 8043699252721969889338) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8121147495) (lf 7010438364923710062604) (lf 8121147495) (lf 8121147495)) (lf 12482723851))))) (node (node (node (node (node (lf 286739) (lf 12886040640) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 11543543852) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 1008908577555513402) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800631) (lf 84671790792716) (lf 8523800631) (lf 8523800631))) (node (node (lf 352267) (lf 5771804683) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 139651667968076) (lf 1450033) (lf 1450033)) (node (lf 8120885333) (lf 9150620998433449492552) (lf 8120885333) (lf 8120885333)) (node (lf 3293449) (lf 7453160227091591118868) (lf 3293449) (lf 3293449))) (node (node (lf 1812127763) (lf 1117015862219309152) (lf 1812127763) (lf 1812127763)) (node (lf 35738356211759) (lf 981879282807242796) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510338129) (lf 1103509461182251016) (lf 6510338129) (lf 6510338129)) (node (lf 3440961) (lf 7674701303260138422298) (lf 3440961) (lf 3440961))) (node (node (lf 120409073885339) (lf 774704901438930972) (lf 120409073885339) (lf 120409073885339)) (node (lf 127007486189767) (lf 1117015860944044084) (lf 127007486189767) (lf 127007486189767)) (node (lf 15168258218) (lf 1103489672657010736) (lf 15168258218) (lf 15168258218)) (node (lf 3391869) (lf 855785096081817648) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1597587) (lf 1106020) (lf 1597587) (lf 1597587)) (node (lf 102815948431523) (lf 17046683700) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449747535) (lf 900825485301841984) (lf 7449747535) (lf 7449747535)) (node (lf 1040507) (lf 96766418878476) (lf 1040507) (lf 1040507))) (node (node (lf 112710479093893) (lf 1144016568389681163) (lf 112710479093893) (lf 112710479093893)) (node (lf 3959857203) (lf 126458467762266) (lf 3959857203) (lf 3959857203)) (node (lf 8120967193) (lf 136347495612500) (lf 8120967193) (lf 8120967193)) (node (lf 3244315) (lf 101165002768404) (lf 3244315) (lf 3244315))) (node (node (lf 46731190542357) (lf 10201235480) (lf 46731190542357) (lf 46731190542357)) (node (lf 9371810785588751483038) (lf 5771804724) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1859779) (lf 134700107415572) (lf 1859779) (lf 1859779)) (node (lf 3539277) (lf 13289062470) (lf 3539277) (lf 3539277))) (node (node (lf 103914386186389) (lf 85767678771228) (lf 103914386186389) (lf 103914386186389)) (node (lf 57729259986953) (lf 105558753935414) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976913) (lf 1103509465343000646) (lf 7449976913) (lf 7449976913)) (node (lf 774702701744422923) (lf 909834889216999492) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 13221568645) (lf 837764092583575563) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 12482936890) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553310987325458780586000) (lf 9371954901322555981888) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2089087) (lf 7231889365801174908940) (lf 2089087) (lf 2089087))) (node (node (lf 81605370723245044590002182) (lf 112156897542155) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12886417560) (lf 94563637559340) (lf 12886417560) (lf 12886417560)) (node (lf 120410684874907) (lf 1117015860944044118) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244331) (lf 792716005171658774) (lf 3244331) (lf 3244331))) (node (node (lf 84022336846697872777953286) (lf 83568521297944) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5033746499) (lf 105558753935412) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798886) (lf 16443293766) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539297) (lf 13556891722) (lf 3539297) (lf 3539297))) (node (node (lf 6375858207) (lf 9371810766343270563868) (lf 6375858207) (lf 6375858207)) (node (lf 128106595147913) (lf 119852807913526) (lf 128106595147913) (lf 128106595147913)) (node (lf 974899) (lf 7453160220494521352200) (lf 974899) (lf 974899)) (node (lf 85771235524636) (lf 7674737355146901635140) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 13745036271621) (lf 105557411659787) (lf 13745036271621) (lf 13745036271621)) (node (lf 8707709976289488437388) (lf 139650862661696) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839151171) (lf 1035937872303784008) (lf 5839151171) (lf 5839151171)) (node (lf 17249018049) (lf 7453367388276404027404) (lf 17249018049) (lf 17249018049))) (node (node (lf 1140957193) (lf 119856096297046) (lf 1140957193) (lf 1140957193)) (node (lf 105015911211163) (lf 7379562415175108132908) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451415) (lf 1144040757645852772) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473717) (lf 114359544709146) (lf 3473717) (lf 3473717))) (node (node (lf 101715094446217) (lf 9150593950447406153752) (lf 101715094446217) (lf 101715094446217)) (node (lf 112713432342723) (lf 1035940071326974004) (lf 112713432342723) (lf 112713432342723)) (node (lf 8121032805) (lf 1103475378334548006) (lf 8121032805) (lf 8121032805)) (node (lf 3457393) (lf 7674728330355460833316) (lf 3457393) (lf 3457393))) (node (node (lf 11476983971) (lf 9371927859933582409756) (lf 11476983971) (lf 11476983971)) (node (lf 14698520779) (lf 8043645209526441345082) (lf 14698520779) (lf 14698520779)) (node (lf 1859763) (lf 101164197462024) (lf 1859763) (lf 1859763)) (lf 1116978478823964700)))) (node (node (node (node (lf 1106053) (lf 1106004) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 442420) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323533) (lf 1008908577555529786) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114800375) (lf 6493947545257412608012) (lf 17114800375) (lf 17114800375))) (node (node (lf 1400971) (lf 123151745204235) (lf 1400971) (lf 1400971)) (node (lf 4362477585) (lf 819284) (lf 4362477585) (lf 4362477585)) (node (lf 6510272537) (lf 1008918473160163404) (lf 6510272537) (lf 6510272537)) (node (lf 3293453) (lf 93468420816916) (lf 3293453) (lf 3293453))) (node (node (lf 12013707411) (lf 139646433263627) (lf 12013707411) (lf 12013707411)) (node (lf 69823216672815) (lf 1144008871808499756) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709958095056) (lf 909804098797781004) (lf 123709958095056) (lf 123709958095056)) (node (lf 3547567) (lf 936833392271032346) (lf 3547567) (lf 3547567))) (node (node (lf 120409073868947) (lf 9371720694350722990108) (lf 120409073868947) (lf 120409073868947)) (node (lf 1035941177416278150) (lf 139646433263668) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 892973) (lf 134701986463792) (lf 892973) (lf 892973)) (node (lf 3506557) (lf 7305766433879904206896) (lf 3506557) (lf 3506557)))) (node (node (node (lf 872488965) (lf 15435874315) (lf 872488965) (lf 872488965)) (node (lf 12550791339) (lf 13690830902) (lf 12550791339) (lf 12550791339)) (node (lf 7449862223) (lf 105558888316992) (lf 7449862223) (lf 7449862223)) (node (lf 208915397509228) (lf 108861046964236) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 7526974222789667537028) (lf 105558888153099) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550824083) (lf 126458870415456) (lf 12550824083) (lf 12550824083)) (node (lf 52232909840411) (lf 1117012562409111636) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440925) (lf 909808495971876884) (lf 3440925) (lf 3440925))) (node (node (lf 83417800140907063963435012) (lf 10201366552) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 175926223028272) (lf 136347495350324) (lf 175926223028272) (lf 175926223028272)) (node (lf 107598678076773038304280612) (lf 1103509462121775126) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359063) (lf 15570763880) (lf 3359063) (lf 3359063))) (node (node (lf 121506572181645) (lf 1035913683047727132) (lf 121506572181645) (lf 121506572181645)) (node (lf 7047028805) (lf 105559827677238) (lf 7047028805) (lf 7047028805)) (node (lf 7449747505) (lf 1103509466014089296) (lf 7449747505) (lf 7449747505)) (node (lf 864774695634010123) (lf 107764488454212) (lf 864774695634010123) (lf 864774695634010123)))) (node (node (node (lf 11074183301) (lf 94567328809004) (lf 11074183301) (lf 11074183301)) (node (lf 103915460059277) (lf 126456320278586) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085556881) (lf 9371981922920320254016) (lf 123709085556881) (lf 123709085556881)) (node (lf 14093884496544902398014) (lf 7674638245168773726220) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1433745) (lf 5772050443) (lf 1433745) (lf 1433745)) (node (lf 136352328261784) (lf 1144008871808237612) (lf 136352328261784) (lf 136352328261784)) (node (lf 990912328639266970) (lf 139646433263702) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3391789) (lf 999900282413105174) (lf 3391789) (lf 3391789))) (node (node (lf 711652314142883974) (lf 1143997876691976216) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 15235326147) (lf 1144019866924613684) (lf 15235326147) (lf 15235326147)) (node (lf 1108013067185963206) (lf 13959651408) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3457381) (lf 828759099465662500) (lf 3457381) (lf 3457381))) (node (node (lf 12819095703) (lf 8043681221830785957916) (lf 12819095703) (lf 12819095703)) (node (lf 128107132035209) (lf 119852807929910) (lf 128107132035209) (lf 128107132035209)) (node (lf 811091) (lf 108860778528776) (lf 811091) (lf 811091)) (node (lf 918820090991050763) (lf 8560289157077627813956) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 9740205143286557491204) (lf 9328820276) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7449485359) (lf 119860189937736) (lf 7449485359) (lf 7449485359)) (node (lf 5704818709) (lf 109957874368584) (lf 5704818709) (lf 5704818709)) (node (lf 3187075) (lf 891789699415851020) (lf 3187075) (lf 3187075))) (node (node (lf 5435957257) (lf 9328951382) (lf 5435957257) (lf 5435957257)) (node (lf 855787295844155546) (lf 7527172396562072010796) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123710025195679) (lf 1103464381204840456) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408183) (lf 6272640667264605274138) (lf 3408183) (lf 3408183))) (node (node (lf 101165338624136) (lf 102265050841116) (lf 101165338624136) (lf 101165338624136)) (node (lf 918844288368394372) (lf 123151745450036) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136904835915977) (lf 1103496269055787046) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391859) (lf 891813892429758502) (lf 3391859) (lf 3391859))) (node (node (lf 15235113123) (lf 1144000075715608604) (lf 15235113123) (lf 15235113123)) (node (lf 8043708269824413548682) (lf 7527172404258653405242) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 991349) (lf 8560172030501967134728) (lf 991349) (lf 991349)) (lf 11543085067)))) (node (node (node (node (lf 1597573) (lf 1106006) (lf 1597573) (lf 1597573)) (node (lf 126455515504774) (lf 13690830900) (lf 126455515504774) (lf 126455515504774)) (node (lf 8707800064226900869260) (lf 8265123232001670463546) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1693419988264583272) (lf 7305604284502109274124) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 42334217805837) (lf 864793387331960843) (lf 42334217805837) (lf 42334217805837)) (node (lf 864788446912544912) (lf 14630469718) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510256201) (lf 1008918473160179788) (lf 6510256201) (lf 6510256201)) (node (lf 3293455) (lf 108861583835156) (lf 3293455) (lf 3293455))) (node (node (lf 14161207443) (lf 702645110390882328) (lf 14161207443) (lf 14161207443)) (node (lf 140200686117051) (lf 1116987273641639980) (lf 140200686117051) (lf 140200686117051)) (node (lf 140752589652176) (lf 134699570544652) (lf 140752589652176) (lf 140752589652176)) (node (lf 3260743) (lf 111061815083046) (lf 3260743) (lf 3260743))) (node (node (lf 8043618172539877081226) (lf 85767678754844) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4899528773) (lf 918836583665713206) (lf 4899528773) (lf 4899528773)) (node (lf 1941709) (lf 134705745166440) (lf 1941709) (lf 1941709)) (node (lf 3408255) (lf 891809490625151024) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1409392645) (lf 16643981323) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131685) (lf 15033172022) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 1035933474257272896) (lf 13893198023) (lf 13893198023)) (node (lf 2105533) (lf 7453223273088327909388) (lf 2105533) (lf 2105533))) (node (node (lf 139275) (lf 1144019866924613643) (lf 139275) (lf 139275)) (node (lf 1387172460461703188) (lf 16643981412) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12765696389844702937114) (lf 126450683117652) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227941) (lf 111060741341206) (lf 3227941) (lf 3227941))) (node (node (lf 702645114753925252) (lf 7379472332187444281368) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 106115691389105) (lf 102260353220660) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731273482279) (lf 909811795379175450) (lf 57731273482279) (lf 57731273482279)) (node (lf 3440987) (lf 127556100358206) (lf 3440987) (lf 3440987))) (node (node (lf 990895282651873420) (lf 837755298369716252) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5436416009) (lf 109956800512054) (lf 5436416009) (lf 5436416009)) (node (lf 1657385143260479568) (lf 76974940848136) (lf 1657385143260479568) (lf 1657385143260479568)) (node (lf 981868290979348504) (lf 108864000081990) (lf 981868290979348504) (lf 981868290979348504)))) (node (node (node (lf 188423) (lf 1008900880973791243) (lf 188423) (lf 188423)) (node (lf 130304007577741) (lf 112163071557696) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229322190992) (lf 8265060189303468556360) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140754603131070) (lf 909828289194442764) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 1695883) (lf 123151745449995) (lf 1695883) (lf 1695883)) (node (lf 32439015923739) (lf 94563771793452) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853149) (lf 1035947767908565082) (lf 14832853149) (lf 14832853149)) (node (lf 3522861) (lf 90170288537626) (lf 3522861) (lf 3522861))) (node (node (lf 1253401) (lf 918817893578801176) (lf 1253401) (lf 1253401)) (node (lf 14161633475) (lf 981894675969933364) (lf 14161633475) (lf 14161633475)) (node (lf 1108013067185733798) (lf 792723702625468452) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3408231) (lf 8560081973902582349860) (lf 3408231) (lf 3408231))) (node (node (lf 2617548835) (lf 9150485866255372320796) (lf 2617548835) (lf 2617548835)) (node (lf 1044945627757707400) (lf 1144037459110920246) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2023669) (lf 7305703361494888349704) (lf 2023669) (lf 2023669)) (node (lf 85767678558219) (lf 999907976310145094) (lf 85767678558219) (lf 85767678558219)))) (node (node (node (lf 684626317392527492) (lf 119856096297012) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4228243495) (lf 139651399532616) (lf 4228243495) (lf 4228243495)) (node (lf 7986667591) (lf 981894676641169480) (lf 7986667591) (lf 7986667591)) (node (lf 3318163) (lf 8191291194421656813580) (lf 3318163) (lf 3318163))) (node (node (lf 14026940557) (lf 1008926172627337306) (lf 14026940557) (lf 14026940557)) (node (lf 12685107357) (lf 900814490185564204) (lf 12685107357) (lf 12685107357)) (node (lf 140202699612319) (lf 1103473177297993736) (lf 140202699612319) (lf 140202699612319)) (node (lf 3440955) (lf 7674611231267590848538) (lf 3440955) (lf 3440955))) (node (node (lf 32437673615379) (lf 10469670940) (lf 32437673615379) (lf 32437673615379)) (node (lf 56629748359235) (lf 139646433132596) (lf 56629748359235) (lf 56629748359235)) (node (lf 136355080093896) (lf 1103489672254357546) (lf 136355080093896) (lf 136355080093896)) (node (lf 3424633) (lf 8191246172719034187814) (lf 3424633) (lf 3424633))) (node (node (lf 55528894341157) (lf 102266124582956) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 900822186766958650) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040053) (lf 81373255860236) (lf 2040053) (lf 2040053)) (lf 1105974)))) (node (node (node (node (lf 1204363) (lf 14630871130) (lf 1204363) (lf 1204363)) (node (lf 10994466657705893576714) (lf 15033172020) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695823) (lf 1144016568390025274) (lf 1695823) (lf 1695823)) (node (lf 1153058410315284712) (lf 693631315811188748) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 95118293082253) (lf 102263910203450) (lf 95118293082253) (lf 95118293082253)) (node (lf 105564995960976) (lf 16643981398) (lf 105564995960976) (lf 105564995960976)) (node (lf 5704851481) (lf 1117004865827799116) (lf 5704851481) (lf 5704851481)) (node (lf 3227927) (lf 855785094202769428) (lf 3227927) (lf 3227927))) (node (node (lf 1220629) (lf 10200989720) (lf 1220629) (lf 1220629)) (node (lf 140200551866527) (lf 102258474139700) (lf 140200551866527) (lf 140200551866527)) (node (lf 6913024067) (lf 1103478675661520916) (lf 6913024067) (lf 6913024067)) (node (lf 3391821) (lf 114361021104176) (lf 3391821) (lf 3391821))) (node (node (lf 156132597514252) (lf 864776894657511452) (lf 156132597514252) (lf 156132597514252)) (node (lf 57729796874311) (lf 102261292744758) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927759) (lf 1103496271069052996) (lf 7449927759) (lf 7449927759)) (node (lf 3539327) (lf 909831590682116158) (lf 3539327) (lf 3539327)))) (node (node (node (lf 4630814725) (lf 17046790270) (lf 4630814725) (lf 4630814725)) (node (lf 11068532859376786292772) (lf 17046683702) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436448841) (lf 1144019866924793920) (lf 5436448841) (lf 5436448841)) (node (lf 1941725) (lf 8191102043237306908684) (lf 1941725) (lf 1941725))) (node (node (lf 253963) (lf 981896874993221643) (lf 253963) (lf 253963)) (node (lf 11437512784544503578662) (lf 139654620758136) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610379350171) (lf 1144050653250650196) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260711) (lf 7453223278585886048278) (lf 3260711) (lf 3260711))) (node (node (lf 85771907383428) (lf 9150359763266782461976) (lf 85771907383428) (lf 85771907383428)) (node (lf 1153027620231151792) (lf 1035930175722176564) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 56631493189671) (lf 16443113520) (lf 56631493189671) (lf 56631493189671)) (node (lf 3318163) (lf 111063962566726) (lf 3318163) (lf 3318163))) (node (node (lf 4228112411) (lf 9150422815860589019164) (lf 4228112411) (lf 4228112411)) (node (lf 128106595147973) (lf 112156897542198) (lf 128106595147973) (lf 128106595147973)) (node (lf 958515) (lf 7010429355525432049672) (lf 958515) (lf 958515)) (node (lf 10470121500) (lf 122058139615326) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1237127) (lf 1116987274916986924) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486564) (lf 123158187999296) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839167571) (lf 109956934828104) (lf 5839167571) (lf 5839167571)) (node (lf 17249067257) (lf 7305766414088694906892) (lf 17249067257) (lf 17249067257))) (node (node (lf 1695903) (lf 136348770959444) (lf 1695903) (lf 1695903)) (node (lf 11585104749883086422042) (lf 7084387488397454164012) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1826911) (lf 1117015860944076896) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 104463939911706) (lf 3309873) (lf 3309873))) (node (node (lf 1677893641) (lf 1116976278525345816) (lf 1677893641) (lf 1677893641)) (node (lf 46734412161093) (lf 1117002666804314164) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755045) (lf 1103490771363348516) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309935) (lf 101166076510244) (lf 3309935) (lf 3309935))) (node (node (lf 11208532131) (lf 1008892084881113116) (lf 11208532131) (lf 11208532131)) (node (lf 50033081294923) (lf 1144040757645852726) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023651) (lf 909828288926007304) (lf 2023651) (lf 2023651)) (lf 1008892084880637963))) (node (node (node (lf 900803498022609030) (lf 102258474139659) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12819243183) (lf 123158993305676) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 8486511190180933402696) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 5682272796012252938260) (lf 3178761) (lf 3178761))) (node (node (lf 936845489248239752) (lf 1144034160575987723) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 864795044787617948) (lf 918828887755554860) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9371954918371161129118) (lf 1103489669972656136) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3277119) (lf 882806692369694746) (lf 3277119) (lf 3277119))) (node (node (lf 102815008792731) (lf 10469802012) (lf 102815008792731) (lf 102815008792731)) (node (lf 98531217785703672605851654) (lf 139646433148980) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15839543498) (lf 134701583810602) (lf 15839543498) (lf 15839543498)) (node (lf 3539321) (lf 1044936280029069354) (lf 3539321) (lf 3539321))) (node (node (lf 94569074278532) (lf 11543412780) (lf 94569074278532) (lf 94569074278532)) (node (lf 12249124496039062568972) (lf 9150503897146556252218) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8121147479) (lf 7231799293808627335180) (lf 8121147479) (lf 8121147479)) (lf 12483387450))))))
set_option maxRecDepth 524288 in
private def p25154 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17c85a511d858e3ca2846c04101e601748464147837e016415e8146a0ef41dc79850d7810a435a83bcf17223a41da890c049026d41de83b8ee4a23f055c163439180c60e4283bc27700b2021478c82d503b6088436387710d7a41da86bc17b0d53088486b86a8a23b0af475b503b808a40ea03bc04300ed1a963c086a4a237099488cc0f5053d445e0138372a22b02340e6910aa22700a41b95111819a03442815081a1020882887c05d008a01ea85ac16521691a9e02c86a6a21b03f421980e2a21703f421a80e2a213267418589b280ef058403b510784fe0caa882c9f913ee0c1450651038e2219fa3b5c76b0e1e1c34199510184e241da87fc08f04f6038a848c0c72122052287ec0f500c209f407150af837e021485750fb81a2038414d50f9886a140a34ec2bd0d3942be08382bd215d085e0308216a1ef00bc04d50f581a20a7a879d0b10d8d43c62108055068e0e841bf46998d32031a84cc0cd01ba0a6a169c2d31fe11a4634880c68edf1e243b785d48d830c1451446a380aa1a8a038c05500e11a8e01980688d3b0154351873f0d82082400380030d391a8e02a86870d46426237fc75d0dfd43be11a82968d4f041c0de808705aa0af40bc81470d3e1a9a876c73f0d9543ae0f082628e37042c0a6415180be0542380c7010e3543a619b829ea1cf012c12681e103fd439634980c6a1c703d414b468da1621a320a3c107028d438623284e10969437e2708ce0a0e7018483950dd84fe0c9a86ac0dd21a9430e2f790c2a1b70c1419750d98f2e1bd63c486f4a1af1d7436450d5819a0a7a1c4c06308660d241c450d3809e04f2868c6cb0e7e1a3a129c0f504a60a5a850c08b01ea094c85050cf8eee1c1a866c2530535084613e8210a197185c864c62f0eea1e243c35095819a036484a50c780be43160858150a0e709f483950c38bf6185a860c7970e6b1e2439a50618d3e1b1a3bbc7790eed1a5e34b80c6a06f17d415382b68d871b0c81b82908de70cbc83086f28c9f1814272864ea17f0a9c15a50bd8abe3fb285dc2ab061a0b6a3c9c7950f2641b2337c0f30cdd053602f81cf029942e610f9081818e420436250b78f021b0a85ac0f300ed42ce3b886bca1631dc434150a980b242a2857c057018e42440a550ad8f2a1bca855c5f5056a41ac30b50a9806201a2345c7830d153fc62ea862f1fe21db2853c67d0c9d42962f7867d20d9428e7f28748a0f7175483d8748a143012c056509f810e01640ed909b043e427635d86b98f061b1233bc059213519be04580410159001635c86c10cde19dc33f871900091a5634a80c6800b001403647158ee21c5284dc1db041542660348001028d425e02290128db70264148868b0f061b6a84ac04300ed424e048843101c51a7e3b8869ea1231a7c3b88694a11f0f142a746df8cee1b7a002c00506fd42360ab8076a1170a14844c0610421421e3ae86a8a0fb41f435c50858f021ae2841c05d00ed1c463c08710a1031e0c3494195811a065283fc32b04fe0d0235fc0cd052d1a86350875d0d7d1a760a380690d3a41f63c0867e8d371e0c34d507b8f2a1db283cc6770d81081602080768403080400a8204832f02340cb507783b608220cbc113032d1b6614880c70db21e04348507580c20a14839c1df042101f602e807c8ecf16e433dc67b0ecd41c603183490719401e0239006a0b3193433ec7930cfa1e163c2862e9fcf02340cb43258bf63f9a191c32501ba0c8a0f5d0590de507a60f481eb0bd5412617d9048a0df028420e419d82ea0672836c5fb0dc941ae3ba86e38f121b8a834c707065d419e143832ea0cb074c193906381c214023a0c62f0a121d043c350618cfa1c0a82fc6070c9d417638186ed8f2a1bb23a0c7890e811b96313864e8cf31b9419886790e0d416e3c990598f2a1b8282bc2b7204718bc81186e4a0ab051416047338e661e5435550538c1e195a828c73b0e8a1bea827c7950e65413633c86f105811cbe3ca872ea0971de4372504989ba02840db4ff98bb23fe2823c2fb0c8941161418232a087165c26a83e70825116e313864b0b6e1e4c3ca876088a7114c068845aa083181c18582bea07f004c013836ca07b0c5c176503b80ba03e403b44fd86a213f2312c6650c4940e68178df5074637c281bc7810db140d617a82f0a067198c818c2f90c8940be1da839d1be540b603183888a971d7435045498a92152c2f5502b83a20552814c58b204f17c429990258c5e1d34811c7790f1540860f181e50bd5407e03184370711407630784f8a037018c30f86110721406626c8418a02f18443115015804e04fa09cc10b0271404e02e83cf00f540462fb8624a01f17dc3078620a01b10d422c500b80ba03e403d472980ba0f3403d4447888e1c443c08728a013183c309857089fb024421b83ee89f313f406f84f8a00310cc800500780ba03ec1e5807aa00b017421983c50715400e21983c5071140061e284589fff18bc19787870f121c127fec4dd05fa19127fdc5db1ff30bec7fbc4dd0c893fd62598ff38c5e1ccc7f8c7950f093fbe0f382329fdb17bc30b852f0eea1d2e3c4874a9fd718bc36987690f193fa6225845101c53f9e30b864d0ee63f963ca87929fc7163c14585ba9fc318ac155830305b108660f3828104313f7e31484e108ca12ca7eec58d07f508fe145858f047d) (q (ReplayFast.packedGroup 6 0x96e2a5867284b3096c12c86448b3f0d2481640379e3a3c6401b8ee488c7059c841412f83a613ea063c349072100de78b81db04d2021c0638301006e03b40978d491a9638c411c821f0d2643b434787810b1a42520d9c1db216e08841688320825f3ca40638037025e06cc74c871b0413057475b41b382ae05648578eb6825f00dc78b80c7025e3ca42cf8f13009603b402c8269010e1c6c75b81bd036608d423180f704123d02231c71b1d6e02c408381bd03b6016404382091e82103479e803500d219fc7a390850d2219b42168677083e0d0c79f8535072108260de83b700e219fc23186908367076c02c80870ef2087c29a86c70d7242c48728071083e0e4c1d2838f1e7d04be01b859f1e26012c6a58d4901da3c5c0ed805904d2021c74c8105036600c433f8681210a42dc336869b041219dc10f82210a3e182c11a82d7025e06640b980ad0d2203dc7a08463884e3d1a098c349071504be09784630261167e0768269046e429a231d01708c6175437040379e2e076c043803702ae167c718823901d21a4c196911c8d2f0114841459f806e42346e840b9a0361b1a01bc03701d202e4718428d868a0dfa05cc03701e202e40728f171ba23d042cf8f130d2e0a343bc46978d863d1429e86968b3f076c1348087046e087c3638f290d3e016480f816702ca3a6475b8105007a0524338847906863fbc79f426188660e420fec59904bd00de78b81db04d2021c0fe8e311ba208e410f869321da0cb434780370b3e447201bce310d963a6401b809884bb0984320825c83fb07f46e8901f0b3f059c79441fd9e2e031c6e8804101e63a646a58d490602407c0fe8f130b3e19bc05884dd036a19040ff81e50b09167e0ed805904d2021c11a8779043e43b42cf46979e7e0f14887459f8b3e1a5c0de8eb702ca3ca22cfc59f1e8d07f60ed8269046e00f484b81fd043d42fe2c5871ea177165c32250b5a04a14c2857c1cf02a542a61a48370a14f0764019821f21e601a2852c59904c5427e01c81d921370264868821ea12f021c11b81d90d2507f636386b703fa162c84ac62f20ef1c34198505f869e0d342f5500f8cbe403a33ec67d0c9541160219082a02b066c80a5039a12a053a817c7250f1540ae085814ea03742cc8225015820a1aa2349c2690d253f7600b90148db7020c36d47958c4e429a002c05b00091aa613986a88f2309dc857478f8c4e4292192c62706491e362fb901a8f13156c81c420581f208123c3c06322191e0604190f68ef309c484f47718c5642ea3b4c62720bd1d7e1db902e8ebb017c815406d80aa01b2034c05500d101be02a806e80d7015403544bb8c5212ea25bc629096d12ce31484b28a6317c42984179810a05e2104c0590411026e041809a843f021c10f417b810a05ea1c0c05b07010dfe02d837e8133020c04c437d80b60df21c2c05b07090e0e02d8382841f0164107420b80b2082a106c0590419052e02b814a8293015c0a4475988823f7215cc5f505710ade2fa82b6857717d415d44718be611c215ac5f50569088604382208c2f17bc30b464b8c4e192a16cc62b05b112e631484b8896b18a425a42df8c560b7a16ec62b05b90b6e31582da8c9b189c32645338be214ca296c5f10a5914be2f8852e80ef017c03b474d8ef21d62378c7790de11d163bc874c8e3f1e243c3470f8f121c7a367c7890d9d1ab63c486ac8ce31dc433846b78ee21ada348c7810d2119b63c0866c8e1b1c3c38646fd8e1e1bf2375c70f0dd51b5e38786d68d6b1c3c35a47438e8a1d0a39dc7450e751cae3a2872a8e4b1d1439246b38e8a1aca3adc7690eb51c8e3b487228e9f1da43a745d58f2a17523aac7950ea91cfe39f875e8e631d74398462f8f2218ba3c5c78f0c5d1e1e3c3862e8edb1e3431746758f1618ba2eac76d0ba9003633a800c8ce719cc00646718ce20032336c66d0019411602c9100a03f03cc02090828423018410850178bea42fa805c62921c1193e313864ea007023c82246258bee1892800c5f7202d3fbe03190029b8303ec80043ef81220fba05ac08b016902c604580b0842b018410a421380c2084a119c08f04651e0e0478fee8c3f17dc30f438b80c60e2a0aac05f02a901e602e807880ff017403f40af811602ba056c08b015902ce04580b2829f017c0a7407b80ba01ea311c5f70c4518862fb8620832702340c94191811a06421c6c06307190e3e031838e8e37058c38d46d386a2407a362c04520151b0e07d90968433018410c46bd8cc21912063c0c71e611a4e361821e8d07055c86340c79e3a031c78c426d8a4e00aa09cc7690da5031e09c907704da3c5c772805f018e3a640b18f2884db3c5c772805f018e43146e040c784da021c0ed82d504421b143c186930d8e1dc435e86830ce206fc02c81051ba203b401880c721360034036841f0a6a0d0c1bb839307163cfa6e0c26d010e076c16a82210d8a1e0c34986c70ee21af40df80591b8203b4063909b0b3e3aba0d9c0ed2151054e02f815282733c7483b8f1702723c620d8c1b30c8606c209cd0b51dca04e479451238202042c35486cb9c62066c74c413983b604e411c8e30827305941368e3101d21b2c0cd813900863a62365c08705aa0884365873f0d1e1aa4000809882730664718819b02723a6285ad0b51e511aa604381bf05aa1aa40bc50b58082) (ReplayFast.packedGroup 6 0xb72756c083010e1b2a754c6271d33163433a4e878b1a1a0a738c2a506160b0237bc6f7209640da734c22b206938c62b386169bf313541f384c89bd31acc3c54ddf89c612da6e8c5d305bd371e14183268e731104394c58d07f91c4e17a86448dff433c19846cb85160902364c12b03411afe85686aa8d6f08ac2c046a98e7612e2353c785054e42b416f46a584560baa351c7230e711a6e15382de8d070224041844107f919be0428083033d145623084b88a1f137482482fb01c6022c0db442789aa133a20fc04d015d0de6027820286ef1a2c389436d81de039c0768e4e86ab0dfc1a1d10300d90c46291857e852f136c0dd426d806a0e6c1bf910300d5094e1d283b11f29088673a85431cd1081602080ae83f7023427884ed01c6006c0c941798b36106a0bbc5150c6a143a082c0f90173011c394403b81d600ec1fc809a80df06440ca811b099100060008f1880cf0a6c0708454806f012409e4001800200dc78b806f01ca05dc077806701ce3d047188f291dca09c40ed8157020a02e48638eb6817302e40e08f30817309c40ed82d5057a02e2082cee502ae094c74c81051e62053475f8013022a40d417882f701590416082815705aa1aa41108199024a1b1c85086b71e2607ec11a80ad002605420bbcee500de3c5c000803702ee05e46ef806f01ca0d0c000417783b63744794815700ba039410286cb21da05da037c06f1dc9051e019806c80df00dc0008f1700de051a104c52904d906fe21a850080df01bc341820880df01640ed827100de447c794406f9e52094c0ab832d066e43cc79882d500de0a5c11081d10d921bfc18881bf020a435c2748f42852f017c037841f029e007c009810122461aa407a819901c60a4c05642539d6e056474c41bf9d523abc75681bf085e01ba0a3cdd11e2e000401b8ee502ae03e48228157207609c40ed829702ae40ec07c805d040a1b2c0a390ed04a50d0e0ab9044852f42343658e571e3a3d6a129ce611e3a3d820a3c6a906f2041478e8df880ef0d541a985ea80df021c13982d52101000678c8ee5000201dc0738e31000201dc077803704a601bc0008f1703b602ec79882d504421b1c34f81471d6e042c7948163224206b4177892080df000403b803700de03bc129cf411e52070613f8337036504c682f836c80df000403b80ef1e2e076c05b80bb00b23cc474c8f4105aa041401882210d8e42c48598671068601bc33b839306ee14d479f80c388660e2a03bcee5000200dc03b8f2904fe0394874407780023c5c01b813100ee3cc46e8846301ca1a9c79e4077806e3c5c000813102f2377c05d80e5084e066403b80c282f3118c6e841319e2e076c00080bb006e04c40bbce99020a1aa4798413183b61b2c79882d504421b1c34f81471d6e39c46e840c383b6030c0ed8de91b8e0b540a39061044102e605c82208187395c3378235043e1b1c7cf86a51d95000678c8f17006e05e400080c3026205dc70c41b381fa0a7a0bbc02f00d219fc78081db04e242dc10f823504fe0cdc35f81b28263030c78080f504fe0cdc1298eed04fe09c487790a6818704c40e0827103b6021c02c80c31c623d0c01780690cfe421485b8677044214d40bb866d06863d1c2a190131e7d030e09880f501160704061827f04e23a1c7a1805f1d3a431421d8f471e823cfc2a183a1000a19da098c6a31e52076c1388131043e08d411082d104fe0cdc34d82968d471a8c7944e9d80be073c07146a38d4619fc13881db216e087c11a80f504fe0cdc14b46a381ea09fc3519119066e43347ad46b9805e01a2000c0011dc90de671b90151d3900068798f1702f209c40ed80010262088416a8f30826309c404380590d8e1ae485890b321ca01a40388677083e00d4017839306f214d473381311cd1000601b8f1702f200047984ea38b2e16126dcd05d065d000613881db010e016416a80010442066436386b9214242c485990e50d4601a40388677083e00d41c983790a6a3d940988f6882f300dc6dc817888c703e42314db99b723a8a87bc01321053afe0e7827f066e0c82738ce711e51118e02184629d4743b47944e87837a3ada0bcc03702f236e607c8dd082f33b9478b803702f2109c6e88f3104e23c740ed90150d4e36e403b8ea31d3a059481d4db99d0e3afc81d81671d95109e049827103b61b2c6e88f3105aa0884363869f028e01dc75b417982f2374478b81db1b723c5c01b8f3103b61aa43538105084e39c403b8ea29ce301740b28204884f3a1c2138eca9b73398435486a7020a380403b8df8884f01740b3820482f33c5c01b81791b7243dc2134179a1e609c40ed808700b205e48808e611cea1b2c16a804304421b1c35c869f21ca051c2168e011cd205841e2807882f309c40ed8059220205e47385101833219bc87bc2570b0543ce0df8f308d4b1a7c0a34427833219bc6e84179810e398473a82d5037e109c840400783a60c82000c0070cfe01a400080030d51001e16a82730d4a42dc0bc8007044105e616a81bf02f143b619b90e184fe0a7a868c31501c5431613f81d32215427e2918584a1370d141be50978216055280dd05f06e1404e21d83909fdf10ec1c74f45887640b279ec0771d953c7611d909e9a9700bc073909a8e370a9c16c469b819a0c82349c0fb20251a4601482028d1f0ad43718705065d))) (q (q (ReplayFast.packedGroup 6 0x13ec32a47e185f6022c04684d7036d1f7617d81370cce035406984208fab1fec09b80d701aa034c04684b109f61e3c307832b0faa3c147d0830d111a05d43f547d58faa23dc27289008fab1384273890a8f6b05d4782478f826e110a287c021211112c6333813703fe1882221c6670c4107fe06b80d3012202342f0860f0a021342000c001110a121c444400183fe1ed42f7862b000224142c9862f0dd61f9443c400183fe1ed409b850f09621efc048808b011a00043d488dd1176164c04b8e1102ea23543dc84cd0f1e238a10ec44d0a2d00060ff87b5026e143c25887bf0c0217bc31587a900021624320871f0eea087471888c8843b008c00887a906e619a409b80d501a6022c04680971c2205d410e87b908430cac19e421d812e17bc315878b0e4a024404791490116020404688fb06ca391c6ff84011cce38542508487043a041c210844302e64202000c091011e02342c285e5099e00023e1cfe50c991ea6048808b004600442cb8824896307fc3da81370a1e1f8426c84d30c7e0aac30085ef0c560004048808f0f861f543ee84610b0a14647f84001855618ac30085ef01aa0244045808f004202342c285190a46084c00087a90b2a025c33a8ff11c221d1425888d511f6159c1b2852c8f531ea445d8ff108c223023f0c63f055618042f7862b0122023c46c87e109aa23dc2308585120a14642c98ff08fc304dc3f088c5012e23640458023002224141b983651ca9143e3d8850f11211f960fb90168f87164c3f247a589ba1062287c2ab0bde18ac06b80d501a60064045808d0362143c08f87a5056e1bac31785950f511ed624c848d11a11e8627d865a83ff04dc42781ff0f86007c0088843027e04ac74841ff8f62126442c4137a29204dc41c81ff0ffe1e843da48258836106422683708f6b213c24388528f431fec43b80d50042422419b808b011a1ed40d887a10f7d1ed608f913501ae03540698019011a1ec42878edf226220923d0c7b51c560b543d048778116023c89d825c90e714bc437c74f0dcd207e1528125056d1f4615282b68f8f022c04681b083ff07fc3ff47b185f644b20d0c1a10c5d1e860468eb11c5507fe0ff863f0477024404785828473408c80b41ff826e20e43d081ff046a03540649147053608e4048808f0f6208ec3d5c5970b0508ee3e88175118108e6048808f011a133c2f2858683ff08d400880210f8e1eac11d81ff04711f1e06a82350192022c047808d1c1a451c774823d05363bc211dc08b011a08ec11b8e0e8f73024404684ed09991ed6047913d0f6a066c74747b58116023c71247b1903e1efc045808f011a05d404b82391c1e08dc70647ab846a44aa3d4c59311911e8617d80d701aa034c00c808b011a44b40d8850f023e1e9481b86eb225e18ac2f787a08f4b21e424c886e826f0b1470481368f4316543174137858a1e8409b87ab110a122444447a18f421e943d4812b0f611e96093812510dd1e863d087c702521f5209bc7a5003e0b1400881372292023c04687b1113e21bc15582b70dc21bb4468860d028a21dc16047a58f7e1ffc00f82c5002204dc06a8021211245243d287b50556023c0468873056e1b843dc8877028a0af447381751d1121de74182d51cfd21ce046887710e605d40a28e7e8f730aac37690ad05b605d447387b78c1a41523dac2ab011a1ea43db82b702ea1b8473f8e89215a0af416d47a5803e0b14008813701aa0324841914901a6024404687b9099a1ed4276832b0f4a1224479830d1d0a05746df47b989a61ed63da87b9091223aa3dac48309361ed2396c6eb0e593826045801f0022023409e81b08473022c047808d1c123ba411c8eeaa28f004401081fe9d63451c15e8eb0a293034c00f8154a28f023476c51458eda19ec2db514385f2022c008808f0042450610182648ecf1d9c3b6513f8eda1d3c296513d811e023476d488d92020c34446513b802200841014edf8b1a162c4644e938c561c7a715c08b011a3b7c749819b1c5541368268798a27316343c551258dd6449289bc2a720ad1e3e26f830d0f1d44d600f8011027d44ce27184b4a2630aac2f7862b0932415c437512f918a126445d512d8116023426d81b6a2570354064829aa253190c1a051278e961c7c2e4852ea24b1dfc30b511f84fa447a891ca8f14f20d84535512183da07bc2f5511f83be084a88ec501221f033422b510d81fa115a880c04921e703d412480b0a1df180c32650ed84f60a6a874c58b1e8d1e4e3c98772a1cb4284071808d05e1435e1458ffea19f16e4866c67b0ef5431686084b4a16f161c2cb83eea14f0b1c310434388460e841a1838281331a3404c50a1811e0a0c07150918b2e1602846c1191fcd420602b9090a0c3014c10150498cc21952822c1c92077044c0aa4f13886e3c4a80ac30104360baa150c25701ea02c214cc2a1019e0a627cfd04b0e0d3e5626e80ab03753da65128f658ace28827b0c341039e441a7adc341218a145a7a3c51b0a5d1d563aa87489e87136c28841418cce191209dc141002604ea7a0c58b0f093cfe1828f3d8c5e1bf416e4f318be61db278ec0f708ad3c663338f17858a1882789c3510715068635a81a086eb17d43b6436b86d6005c1ba4f018eda19ec2dd4eed81ee02c2765c2a50dd60ad275fc72b0f153ade1b283fe8977139c25d4eaf860a) (ReplayFast.packedGroup 6 0x12de89d85f50b120224041914b0b3212dc317876d0dae1c8c75683ff22a6453225bc5892276452c25b85990d9a235c04480830c4e18a489a83ff227a243c1b288e0a27b13b48a8913ca26b1c9c39186d722aa3ab48a346cd8d061c9c35a86d70cde3ab43e043fd87fa44d446b44b78b32452c89d85f50b12022404184b71d5a4534366876d0e460ffc8a9c36510991b362c486290c5634d442a818722a512de26f913b0bea1624042808901061b3436a86d70272413c392862f22ba12dc34183ff0c4e235c69a8d3711f245461b288d29a6f13b40c388a69a6b021404480871a6e15ec69a514b89be44ec2fa8589010a02242cc915f0d9a1b5409c904f0e4a12dc34188b111ae13b445b885d8c4e1db2120c7f322a20902390c7270e461b5c8ad4241a27618fc31985890112020c120914b0b3218cc2c487210e4e1c8c3bb86d722be4554756885d0ca9457e04180871092453c45a42418b3244ec31985890106021c46b86830e421c9c39187770dae45541208654a2b3189c31488fe848321741208243051607dc45a51518fe644ec2c4915111ae1a0c39387230dae45628aac5f50eda189c8aa515b8b32456a8aec5f50c561db28adc5f50b121db43159152a2b317d431985890eda189c315859922a6455418b865aa2af178c17551558106021c430914f121d454e0418087114a453c42351518c7e18cc288514f83ee090a8a6c59910b5452e1fe9149887a144a46bd13b0b12022404180870b32215c48181f704861b5439283ff06ca235a8a3c4ed10a921762fc86130c1e20bc42e85630c2d45063bb8616a27b44f4481513ba276165c463513d89da23e289dd13b0fde166c406513b8b12021c04181f704861b4482586d70bea0ad42e6862ea26b10f428b513184fa085a897c0250026080a88bc1df042942de2c5852ca13f42dc2c05097868a0e021aac153212e05ba002c355000922160ed8884a103198432c5055809e04fa818c0fd02ed3f5e2b48fd699cb15a42b2856d19c938261d083b28f1338243c4502381f20a7a3afce090ebe37d27fbcb5b18ca04ac4e94e09874a38227edca731faf15b455b4fd586ca0d8c5344c838aba15a42b38c86898732142b18c828237046c261420581e608127d8c32b06520bcc1784f958236131c7f34f7b8872131427f4f798b2e149c1f2857e9eef25a44bf81f712d53c160e783289de308ac12f40ad809a02b2775c489091e12546594ee98b2214b2771c2a51fe13b7e26e81ba9d63162c2994e8fa0f2082a744c4c503253a16124829a9d070a2c19943b39d060eb41d98fd29d073f1c1dc8fc88aaf039c2ab4e7f876636722abc1c30aad399e2c5862e8d3b0e7c34e409b847a026a72ec59d0a89391e2ce830b21dd38c637582ba9c5f185c83582b69c4b0e8c1d78dea9c2b0e941db8fb09bff0ec41dd8fc8920324041d28dfe8cef09c433b4dff92020ec40318dff1e751e4e3c990c29bc337741ce8de09baf37cc1cb8dee9b8b0e5c6eb49019bfe018c02e8dcf00be01741cb89011b893846307861e9bff0e4c6ff4e0f8b8e0ada704c3b707763f4a34ec3991bd9155e13b869c8aa7155c2ef85529bff007400783709b933b8c0cd8e2e9b7f0f9c2bf4db78b3602ac20e49138dc60ad2488cdbd1b6e066c6e4490d83ee164c299490b8036003c0ab813d02b10d56005800306a9237617b88dc8d1f0a94347426d868a09b2483d0e9120b21bc15a4821902e2084241880e920311e440b415980be056402e8dca82b33a440ac8eb491fb006c007813c91f723ec7bc8f770a723dea47dc8fb1faa14ec7eb48fb8a7a150c7ed48f79f66150c7df48f38b3a192a475c30b0ed2239e19788e38e1a1e7a46fc2fd1f29237626b818703692366179833e91ab135c32248d18c7a4502002c0050415232e1a2839706f923260eb8279041503161bf80c50415231629185869183148c2a748bb86960fba261c4c31fcd227e0f4908891230bdc7fb414b837a041c0a5488d86b217aa444c0cb01920d2c028802a910b09c41074117822e055243cc0f300f5217e227851290b30bf40db8297021a3f9a429c733033d213e17986449087184c32a43db8cd240c2130c3d704c20f6a03ec04300f920ae2e882b8904b136c28947ff87ce106a3f3c7250ea11f863b6872308011f6627184b28eb340bc3ac47d585fa166c05582628f73004c88b47b586160cc205ac04d01691ea6048808f213d0cee19d82870b7108e62fa82388f1f00043b2c091011e10862cc858283ff1d143b241378ace20aa000c7ff026e07fc33480010c42024404785df0b0d00060ff87b10ff6000409b885f0fce1084221c4d90f511086045808d1196025c221842111f9110e48688cb01aa034c04580230022134c3dc88df06e60cac4898365061a3972210c1751c2107fe00081ff10be1fec155862b11be17cc21084430b1e024404785970b0a14642918ff10c162442258c3010cad110e048808d08ba118421388fc8843035c0648457026e00040ff89071196237c0118011088224341b983651f5107fe0ff82fb0cce04dc06a80d30c42183c21041ff8faa1f640ff87d5026e12c406b80d3011a239c27d87b483ff04dc3c781ff08851e3e3ea87e10f1d1fae28d85f11fe11f8630788e711d6138c47947dd8122023426b84cc8fab1f5433380d701a61f7430787e10fcb)) (q (ReplayFast.packedGroup 6 0x121c5795255960a12445785253819e0334194525188be2a5a927c27f06514936185832ea48b0d94922524ba4121e12924c6110cca43162b7861e8c9718142738465218a192a923c66504393c5e3328f16a48b0d8c62e523f86ca48fa921c6612483136c28b523f86c631528dbc461236d46ce23091b2a47b0c7432b523b889e11240715015a02a0cba482c9050a5d48e6246849916092f3e2ff8601179d48de3678704a46b138c89990c10ed148ce24c8a8e92c3128424389608e5b1cb42384873a4121b823e1c8730d051d863e18760a4631d4c386922fa4220cba916c60508ca139c86286e4a457029c76f52298e8a1c9a913c1f7141946ee0fb91baa44b07dc85352238e3e1c14741505ba0b64652910c6050c0e2c9a90fc28b11d51dae3b585baa43b0a2c7f18709065d486e0ff85baa433484486b4f9f9f3e0ada903c43909f521ce15a855b10e5429e152890698db197c30790a6806f06d401b81b692b3256462f848f12a125569038c6d09122552384c67b0e11485e2ad8682a42b137c8cd47a18cc61e82909c6130cad484618084b6a41f0a2c52c520d85162972905c28b0ecd482682784b4a40f121424f896092b3122c2528958a40b13944795203851616e2900c025005211b28ffca050516297a8cfc499233d47f60688500a3ef1dec3ad8546a3eb0a9482b519d89be196264bc487192d44ce23091329b6f18042fe8bca970f0a9430082be8947128c5af91f5170d128e8ce8db709462d4a8cecb59093a2dba89ec08d003247b2639d19d18e644f48fb51fb80ba05b28fcd1eb05d546768fd919d23f147ee6518cb30922318a8fccc81090a331a8fbcca7091631a28fac48b16f947ce2468b78a3e310e48cd51ef8c0217fc59351ed85da0bbc04791ea9e6b023404782ee9e673cd42838f32a3d70ab4157802aa3d318042ff8ba8a0af17d482b51e781ee11628f2c6330cad478e15182b4a19f433c86148e7a2c20c2c47351e18e3e1c1419951df83ee409a8eec1f70ace17ec8ee519b8cbe466a8eed0c312273fb43ba85d1122524162e38904a3b716443c551d98bea1abc35a904b0c5e475e2e682b6a3a3164c8e8517589c645d28eac30b0c9d474e0fb8a049057412c41551d183ee46fa8e7c5250bd547360fb8a0aa397139c2718cc6a39307dc50151c7876a0ebc1d18fc6a38b179c17551c38da6154a8e0c873057546fe2fa8ecaa37b0c2c7ff51bba09646528dcc5f50e3d46de2328b04a36b07dc547468f86161a3a8d9c465194d46c62c9871ea35f190c26d819305e146b622f8cc2a35707dc4fc506f89ba41ba8d4c5f30e3d1cfe39f87189fe717cc7f951a789ce3312664c487199146961b28ebea347175c2ec854e831b063418f84cb0bc2196285ec51b0bfa42f2305c2a50c161752833c30120cd458e8b18cb0a34321bc15d519f891a2daa8cec487093a31b28cdc60f0ca914c61ff87e70a6146662438bd0a30717f48c1519783ee465615282b4911b0d5c4464e319c6218ba8c9c487093233128c8c187036d3b2e765862ea31f012c0574c8b891a322a8c6c30b2129462e143825ea3130c2c8a8518786ca04ac3c58e09056e1cac2e98470a30b03dc05751838abe185a704c6e90dd61cac31785cb08e1337e7048470999b333466f5181a0ee1e7a8abd1570cb145fe2328ff0a2fb0bac0e58192a2f7409429751798c2215628bbc0df065145d62728cc0a2e70be40a04e898cbe3a228b8c28322df072c193516d81f601ea8b5c027002e04f28b4c0251fcd459e15282b8a2cb17dc3328644a2c712346524ccd890633328b0c607061619328afc6630ca945760f5871aa2b718ac89bc5f5226d4556238872b0ea141ae81b906b2185454e3098558a2a319e43e850e9862e43a2778c6271de1383e38f86750eea412c7078616a29b1cac238514b8a3615742c5913e9d7f3afc23848f38c0623ca8a3c6110a9d254e24d8952a27b12342518c5e8f1304ac89e475f8f121d7a89ec7d11f3e0cca89dc4e71f4144d600b8202a23b175c322435586aa05b2877c29504cd43a6331865a828317dc0a050538ab215442b7902ca07b11342864ea78ade1542752c05308393a7e74f8ea70c923a925bac5ef0be62dd2817c59d21dd3dee82587d09de31c7c3ba90c29d5b0f0c2ac85729d13183c32c4c73892e12642418c7292a7125c24189529cbb12344ac4e11a1b21932704c5d3056d1a9e31586a6834317cc09581a09bff17ec3008b309b6f125c24c8b5e920f1574483485989b6216236dc0e90db5234631c88d09af7180c72e4d37886a44721a1c0ef068507ee0e681fa9a6b10f4704409b8b323bc201cc03901351a761d3869c9a1f0e946ff47ff89aa1ffa25dc4650975235e0b382c6864b17bc1924879839a3dea3c1c1cd1d111e0626e8db68e4f1574874472186161da2366c0e70f011a6e179903c8237073408d46838cbe38422c4c04110f112de32f905287fb0a043c140058a860012121c085010e1a6a120c7f3227616240448083010e166436686290482215447c88d303ee0d94121872707fd09063f982410d9a34d431586270b3212dc89d83f10c8218cc0448083010e13143418d7b1a1e0ff4059872101ea0b9c19f47278dae1c9a341d13b0b12061c69b87210d06235a366c7f30bea162481783fd8b1218cc31f87f32276020c044868307f9) (ReplayFast.packedGroup 6 0x4d3418b8fb10bce4d3a711c19b1c4537266e48e9680030354069800106414d461868794a69f02440478586a69b023c046934b85e60bba9a4c61311814d1e14f825c856300a401382b0a39f184c8e749c5938e40bc4e2534585ea092413f82f10396038a1f0c59b05264abc91d83e120314d0e11582f501360994154c0f5015d04861548121056d4c8e68393231b5d1b3634686cca66f0e841d69336a6830f8c2bf533f825625b299bd3371b4d4c8e1d08da69717159c2b18b8aa64303bc0768d8aa24b10e42bf4bed8c0244948ca47e78fce286a348c0530d220dc23f3d321023e4c8c0b487e7208a2fb28e9d1d315591f9e544812b12f110062c884010fce14ca99dc5d1056946d68da89fea6474c8c544846f26754cf62fb8578a67718ec31885f71aa635141e690070a2e31ca99cc58b12090df6881837ca61f164c987507ba0f614b299bcda100a642a213cc27904d6363a99ac1d7266709ac1055331880e0dca20fc40d083d4cbe2c5932d8a3644fa995c58b0b1a32624ebc12b13ad32ce31d863103a6144237fc6010dfd27a64f4812b19654ca602390a8a64f159c6324cbd9972157465e53258ac6159c65b47e18b221f82991c5f7153e159c54d49638942258a990c5f712522a242508a9ea63f11bc544531d8c7618c498dc4510a2d4c663038627061a416298bc599262b148c2c0518b86063f84197821b23154c4e3158ffea62312c4197530f83ee2412986c55926170a1444f53098c5219d290dd21b0a654c1e21c8310a51b073494653058c261542575caed205e2baa981c63f0c8206da980c1df06f127ae2b389eaa5ff134c26d8192a5fb18fc3218262a543010495042d9861a0aac16c47838b3208ac17782eb0bce04643c18584a5e74bcc7144c4f8aba1674301845a97db18f431d81b49763313c5f6830d176100162168004a5f7039c03652f988660e3a379cfe106061bca97bc66325561962770c3611dd1238e47187b49c5b3b840cd8e2ca5eb005c03d52f383363b72978d2ed156e157455d52ef956e473451250cda19a16ea976c5670ac62ad2287c50f01c54bae019806a820f041c0a452e9845a1602973c2fb036d4b96890823280df072c173806e917710e445d52e3a242400a214c3bd07110d1e1a3842906fd4b86017806a95ef163c2c58af6a5bf033406f8454a5bb074408b42db85560b6a96dc1d102a54b6604380851c19417e014802720bd4b5e0228202a5ab0bf42cc9270a5a7199428b52d183ce0a048445039821640e266ac04302791a7e21b83510721096e02b80590585070e16181c300ae096a233c69f0ce2119c66a52cf87ce109a489c4d309da132a482c9130b862412489c9130c2d070e15f82c3038605228eec43907dd428e2c791dc8283165c0a0433b86021d8c19d4f1d87da1322187c1c7061e1092778d02f21461c9a36cc5ef1de1109607884250db110162028f1ca59b199430f44b5a0a212d2089c05f23da044c01552cb8a8614ec7da42ed85ee0bb42ee88918b2e2242465c42b11950df6214834706f907be11981ef0afd4676180919ca59303b403652c78a461ada826c605209a193a3acc58d0eb14b162f482eca587238c8d652c19f46150c7ce52bf87ba15fa95ec17520154aee09587d0a3f7017c8fd52b987363f3295bd0251dd143368668616a56b18ac15385d4a5670aac18182be8d4b0bd435252b18d6e08ac8e2503d89b240f2923c4d9248d4996334882481370bd404d403981d200e23ffc5970ffd3b8e3328f429837135c93244178c4e306a20ac5f51dc501a620b863f0829000e0348003041546c62f891b0a24f17c489352af852a0a4c07145138cc2134c2894079808601e2956c12b206d1bfe37f8616a5570c6c18c80e2a553198418c86568a2713b42894f9f9f3e46b2953c4e30ed143be04f90eea54b022c048841aa547023404884cea27b0bdc06980d5065244f2950c0f301614a7e17d8296a53b137c288529b83a60c9a94ccdc7039606da94bc02b030647b294ac07b02d1306e314862b18353d663248f58a527086c38d5291811a023c1785169a2d208ca947cf9b1f5619247d7528d83a60bb2945c30505b54a260df84cca50f0c0c5985265830a4992942c50109994a0e13d8580829f0724089814ea503072c7f351cb8a0e3d2a66ac10302910d5e1ab83ee9987472c66184e519a949fe33c82b496eb17d45ba527d850a084a8d9c1a502dd0e2e21d838a9ce3181c73851ad860a0cc2657d1b3235a32ba533c1810995240651f8a530606299a360c9010d8228aa93dc0cf019a0c9a93cc1d102d92406185830d148120264808808a4ef0c1437290d905b938461828e1105b91a9e2fa86a692b30c141858b9a92a7254c4ac505f8562417a93ac051027949ce5f1830d174d49c626d9164a4df043c08885eaa4db135c264526b86162c8a82dd05b22c149a6182902ea4cf1634317485981c6027c42c4729887e1ca2932c46b0995498e1828a10a4c31634780525f9436121c50c525d94b2121c52d525b890e28c292ccb21061a2cca35bc5990d6d48d61859234a1a30c4c86852578b32136c1ed51c185fa027c14a8262803b003c00e805d00c60dcc1eb4af383ee470249dc44d02ed24de164816a895324dc57984a9127524de2488495126d24e649c8487094224ea49ccb05092a24e292ad255093a)))) (q (q (ReplayFast.packedGroup 6 0x16ee22085ba9c1f17bc7074b81a3e62e0233cc303055619e415b53b7811609729dac21b262d4ece5e78e2e90e705d44399036896b12d416d499d963e26740958b98981b2d044e0812b18194ebe4d8812b179944268848f4b9e964ebc4e353b1a07e4d3a9d7c30d133d1ae607386b8a50f4a1c5a053ad96661dc459053ab8c564ea61819094a74f0c1431387850f2a42b42e3928aa74b0c0c16d53058ace24127a5c305060626c2790cf211e3e16b47a54f218b6a16ac7905137825644da97dc5f30bea2862974c58b1501454609591508aa704ac2a94f7b9ef61aba970c57d0bd52fae3008bc297bb2fac5ee5203822a052a327c30d0c9d1da6186876897a718042fd8bd299bb330c66e4e978b1e480a651c5231945083e215820e873f0e7c74b478385ea1e0a627c58b189d43be17d90ee9e8719a47a152d988a205da75cc4d91d711a8621186a0a1fb022c87e513d8a464c12292c52525d140e607392e082c3058481c402f805e4bea202c4310809232e23988ca8047008c89e485f89b2217a81ec6652079448e33091228393020c96c41978392065a20fc0f7083d4e8e313918c9d5b3ab42bc529785ee4a5a704c5f31c1114c62c88530a0a71844829514f8b26453a8d7c4d3235d44f6008913c843b136410e418d89ee063242fc66910bd0e26369838908313976100820303c24bf20dec4c51cb9041e0de810680f3059c03c436f809a0d2c203836e8673072c8504335866a0ce43224fc79f8e0e941ce83971bd93f1e7e383b1075237c27e3cfc7076e37aa9d0c3cf079a1e029cfc285042d4e76143843d0b754e6e37882bea733139441c535189ca4d423b0c59d0ec14d968068435019a14029b0c58d26c93d6e33484db05f63d6c9b0539789b21af29cac17524954e4e2cd8712a72315bc800538f8a2e401c0b4538d83ee241a9c5c4f72716133426481cb0bc219729c5c63f0c6a3a429c4d38901c613dc97b538989ea457a122c0971fd60912651c3110b0e16641fe495b8be217cc63247618ec216da4aac59d03fd254e4a9895518c6256c2498ca2a173021c85c538780a20dc28d0c23103e11c9e8d08726a70b146c774505da0ba0afa9c1c601219717bc8655261888249829c0c9ff090628029bec5f50eda18bc3a786eb26f94dfe2c981f70e961b8c9bed33b0a5d4dee28c8580a6f3426c9bbc5e5259d4dd6182864ea247184c27886549fab3f548918a80a6e701dc8164007850a001a891d1231faa0d7c5394fd59faa448a80dc04d20354dc627e83d326df10c41f7510f81be443a9b6c1b7009206d26f4c6750b9214b20cecde903394616024918499cb01dc1c64ba992b22ea2671ccc319c5130e67284c2a6d713bc5334dbf8b2e36fa75cc5d71d714da6173811aa6cf166411582f504c94d9622085b6a6c7163436c4eeb8bea3ffa774c3651dd1331e2e48fec92cf0bf40da44a79dd6259c25084a71945259e7758cc71dd6126c65349658c860cf24b0c96112ce257c24189649cbb073490349619cba25844ad4e5d893239729b0c66905f60cf29afc59b08a907fe2c5855d0a3616dc0ff852ca6bb1bac2c7862ea5eb0b0423a8768a5e7074c28050ed8b3208ac2c2509b87ce3a8a83ec2fb067d320e0e581b08987320c261507981ea0924876506187c640162cb83109b97135c6e54c2f82d20b1a1d6c48d093230ba077c035075a03ba75dc1df20c13ae62cd83da872b4b448398264829303ec0a4428d88460e541464e918caa23262ef857e8d430e5484d43838a461542107c47f0705052e0e7815482930f1497a900480170af410786a102950026004800b02921a84105420da0fa083238cd02d01a201ea1c2c3850a861c6483c88c881df03bc03643858a860d14216838485c30b8417e90029b970bf404f81ba989b4bcc7484c21860a291a60fcc35060a30225d8cbb118420c0c5ef4bdd97ba31341818c1e97d7372c5d7830d17d5372e1858305173d2e865d8830b060a2e825f4ceb90a0e3aea0aecdcb02ba3ad25d6cbad061a2fa2740c15d02be3a0248cc2f51231299e26b8a66a6b7137420953599b6a369c2a18d70a6af11e43f3535580a60dca9a9c049027d4cc60269330a69f014409f533186964cc2889c01522254a162fb82cf1a41245648e8927025624528d5c5f723562a342438ab0a35717dc241848d1525447e5478ab721af121c54d50a9a15214ec29e8da8a15335cc29c8d6ca083121c6374ffd8432447c1324f9f8bee0b246cb4b9d809a42a248cd03503960baa3e3c35707de0ac42f544ff860a0c2c5ce419189fe1f1c07141198232064203cc0fb00f1245e48b8485123130fe5e68c0d060630e260acc1517a60c0c61f4ed7942646ac5304e9787420e546f74e8b81f2011e023807a826f17bc7ff4019826e0062715c12b20ad388626d86bc91c717ec82c483f8b223afa41cc8e30e411f1e06b80d30122023494240198032035c01187c7072120c617992908f5316643d447fb8b363ff23fad05109711f1e048808f11891efe2c790d68aa70a9c7cf43b38ab60e9c1d94019803220e2287ce211dae066c74540199d2e035406988070ff6143c3df8019242e0ca441f830b1c55143e3e38019823e1fec403801901a6035c06480d50a1e156c3fa82a5056e1b843418fe50dda20fc8b090410a76154c4184e978f1e034c06a808f011a) (q (ReplayFast.packedGroup 6 0xb4a4e4c80f1a690b4e16984a398ba31442438c5285a707b416984a30c26479418844a38b1a203c26182e109461cfe6348c670d7b17f486544a386ca128a2d1c73f0b45128e4078d35204e2be40fb8b5c85c3265463242d384360b4c5a882d30b320c444078bb70436128a169c599062215c4261895b101e0b8462a8c5d17de314462c89c918b611842c582fd0bfa146c35e8d3905a6366a35ec6bd0932315a5dbcc7718c231e491f8d3485c31664188858d0986256c17085990622203c5db8bf598d2319c2fe880f21952ede2cc857f0a32409477442e198ca32144e982fd05c218c42eb865685c31af424c8c7c83db086c18082e103da17dc30792e30b320c445db8b5198aa2fbc62c93eb16a12ede4ad858d176e31dc5fa8c60976f16344ad8bb717ea2fc49f38b5297eb0d9440787851a6a42b45fc871b16b92ede2c68bf727ce2d6a0f6c2e105060c0410d895b101e3754763823303da2fd45db8e9697eb473c31c8310976f0a0c11985290b1a0dac4ad880f098615c42bf863925ca17e432989b517ea2edc5f88c6518ce317c155851b22fd3b1e4ad83011baa203c2cc831109463a5e63b8c6118f237661b28d34894716344ad84a31bb24f9c5f84dd98b1a203c230812b234a26526eac80f18aa2fbc62c81750b163cf25dac0f708a90b8614182e10c72166497286130c1e4024329880f1baa2bbc62c8b5123a22ed26eac4c312b6203c6ea8c7718c231e491f932e9bab130c1b5880f094626d45fa8c6515e247445db4bf586ca26524dacfcf1f9612bc784499598de121c64244a3905a2d7a170c28303de0c0410d895b101e08a425185f70cbe191417089b51392265438d90ad2291128e25185d90afd128e1148301043637543308311101e128c62a8c5d17de314462d8c5916a2118415385fd2779128e4ad880f094616343c290ad0e362fc45fa849917f5375632282e12782272c24389cc98eb08ac8e290ec94e34a0c8714a6f94de0b9c9674a6f8b2e0f9c2c1480f901e189c53b49d798ea121c635480f901e1fc4485ca7114d6120c536406f89aa0f9c84d806f099907fe1b281fe91fb31a49228c84909f00149f28f1d00551fc626987f09077177c40d4209800a082241ac5ad065d20b65aa848716a5209e4eb8c6890430a2c4fd481b89da412240bc4d521751c2674187091d2d203e3148a6e8fef13542cb884e8fe313b49ee47a38b3219121bbc5230b0218cc42141598aea1a0a031c6291fe9017e23f837680bb148c2cc858707fa45e2002c05d000a017c162806280bf242c8fd87a280bb017c02e88fc80bf01743d18159059a017641a87f1104e017c02e87f702d21804152811f0ace38ba405c567261d202633482fb0681200e26f8f428fdb0fcc25947b38b321602373c6292195036e25683ee819702c40d84005800a018e3d1880f0912205a030c58b0ace432a002c005101100767e28ed480370a948f94005800a203a007c2fd00c1001600d800f0fee0014401805f00ba00742ad87b30bee15bc30e8c2f023e0a2c3f8882d0fda209c3e887fb0a361b9c405874f1dd10186055859b04cd0076031805d07b22084226801c8037205c00787f7000a036c065805f00ba0a7c16487f1054a20849248ee3105a491c0b480611016047c41d858d09da415c314881a801f017c02e801b001e1eee09f81688f670b24002406180c6017c2ce8060851f164428d92b6800b203c485800523f6121c3d94005800a242c02f805d02da1eea06cc6110c410016404900f10761fdc40180db01b20ca4065829f07260c2c00240619d8e11e47cb400580c6018402e8f871f463e746ec8f6d05120a3c0024dc59b8a37528fbc51b23ed4ae62919152a3a736fc2f28df8a297146c2ae852c9d7f08c41784df39cd2179c35b4d358be2452a174c5eb05d24b921cfc39f1bea4ae47e94b118bfa180451d439f9a6a0e7c6f942b79c120adc2e685d31d7d2c2691c8b11090e2c22719d1d3143d066e719819b1d354fb631b81b4a7d7162c9f3c1750d4d42267ed8d968e331c6400a90889fb74f9c2b38fdaa7cf3f5c53a5089a112038481643c1878241c270cc083011238621abc4c108720d5a7c7c2f505d52f4e2ff8bd28fc30d943f0496188f23e3a253c4a712c13f1623a84791f894f8e23c83769d9b4f8c27d4ec39d9a4f9c76153e98cc2484a9f2c46b27c94f9e2d78ed0a7cb11a401553e38a06198432b525d890e126454c4a65a4ba29929f0ca0b051629929efc1df25ad4f360d980e127994f763308510a7b7012c1014c238c4e18ac61153d98b221a9a9ebc1db04e2087a8d3c5990a5208a42c0402f80da00bc0188df6a14b0bd411590a48d4317d40958e3086ef1a841bb803a8233072c1728118a213033406f84589e9744247a589c099c3469c67053d5862e4f4e17982eaa7a3189c8df4f498a0e3d22965c1f70471489e9138a269f8304cc0d84f739f824b2c7b953cf8a4e0fb42c353cd81fa11629e5ce09056d4f2651b8a3d093228c29e3c63f0c66145a9e2c663062e41f28c0d181205d3b4e23984751da502b620c80ad08254f0e21e8512a7830bf44c151498b1a1e121fdc4df22920fea9dfc3e72009417682e8330a77b162c3f54b398c5218ac59c53bb8be2162c74949939696264c0ba8b32a0a341446ef41eb8fa207ac9d253b9a50606ca8f9c6011c5d) (ReplayFast.packedGroup 6 0x98a4b1cbf712c63292056cc550159318e269864498c333846694c5f85f6135c0c08c5da6da02c49734c5b83de160a62cc16b02da010c8b644c98bca132262bd1c91439315606691fc98a7132431d85ea98a32a242468a8c984f14040e684ce9287097c9ed82628833104c80d84189283250c4a0849516d5250e24384a11285309674e816c848b16541224bfb8cc22d442d1c5a30a2d2fe626985170a2213bc2d14bf7892a121c4ae4bf5a2224b625f9c58d26112fc633084db24862d442d14b598e3e3ffc3cb8b5897df13ac1f584c8977b189c82c4bbb854e38ac4bf4b5f85ea4ac2401c4db0cd217ec4018517060210f415c828721992d762d885a511cd256e94e8794904f136428b454187da15fa22ec2fd015613740db435989c61e5215cc66920f90aae02e895b03da32246428bbd17f62d7c2c582ab08ba209c5ae93190dd61bf42ce82b905b2321c9da835888bb01746448bbd061a32142c58c6912b62eec63d8b5d0dfa1dc416c81710436135c02e8c890c0e32142c58c6912b61e5426f84cb099a11742f28c730b020f9c31986410a812eee18682ab0c0e162c40784611fe21e543c2851909be138c8568c8105b2136c10d85110c6616025dcc12b1c5d07b602e81ed18d631949938b5a83db41042b381ec976f162c9c14b5d901e18ba5adc58b0db12d662d6864c93a71ec44e98f429007200c3c94b5785164932460c8c1086e0c420f5c1eb06212d56131902127b52d4e2f8913e96a313cc288485390a612e25a1c519216d2bee2d78de687ef08242c343f587ee2bec1fa83f31ca92bee7d383f91cad0fde72c8fb907ee3ea257cc00113292bde9408fe709e642024fdc9fb14292bd67f392e690b313c4279831910b11e069ce878093f707dc4fd435986b22d7a13ac2fd04e92bc688d825e95df053c0da482585624dca1acc1f715f50a5e41280e301ee0a5a02ec05d06b20c5c25b83de95cf0c5c331865694eb178c9ea473f9e86490c279873e94d313b487440b381ea02ca4eac1f31e8d001600293e48673001419c49d3800a3d6a4e8c0052711273e0029092939b00149a243e1800a0f820c8c0050321272e00292f6939300148fc49b5800a4aba4cac0052555254e002929692a3001486848fd800a48ea42cc00510b120fe00291ea8fc300148f647c7800a43fa3d5c00521411d6600290e48e9f001488a473f800a442a071c00501c5168e0028fe880570014015454198ba136c4ad880f0a82047c14b8517012610f43f0454192b6203c62e88fd107d0d66535835914a9108690a874086b30d644ad842100ba4b1c0ac44f784121ada1c5d3c31fc50b5e2768df883d71b4c2ac405d94d60e2c807838b05ae290c4ad880f03d613dc2c5862f0dd601742a08483139a4ab45aa454196b24ab44e844f783d613da02ec38b0cbe17dc02e87fb03d6290c57b84f70a8217dc3fd8ae7101e4b2c5a145418716256c02e865f0bee1fec21042d7858a0b5a27bcc7d090631ba02ec05d071613dc3078f1912a513de02e838b14d6183c78b82d680bb29ac1c58a7300ba15044ad86830ab615d4534880f0b1619d43a284f709ea3ba428c84b70642001c14193cf20a515068cd838a89470cbc10d82870fa90e2e63981eb8fe201720ced04118c905062cd917280bb01744ad880f07be183c0f5838b18c22fc4632858b033a254478b8c5f18c6119427093950282272a0cecb530b163184407819d25962bc20cec65f0bee203c3fd89cb024a06720a0c2fb09ba05021c5c1eb07be0b5c3078f1885af248c2448a6c83d729ac1ef921707be01744ad8a4303d60e2c63b8c2516ae2bd40fb858b101e1db42cb82d6871711841c58af70842203c5738b4303ee4df2210caf713f6203c90c438b95ee203c5ad838b0f0a0f7485684b70602108438d41eb8bee197c40787fb03d631dc5ab89cf0b1644da0f5c5f70cbe1fec0f5895b0946162c230880f242a4e52251c5f70ff625ca0f5cc271fee2d6c4e9817503d62eea210c21b0f550fee18087be87bf29ac1accfdb14ea07b64ca858b101e4e0c0f642d782721d3c2c5823f0a5e086c9bd42758b3602ac13241ed890e2ee202ec05d04ea056430785f72336148c08d81cd211a17aa02ec1ed0bb617842f285e904ea197c16b835923360c44651805d00ee10ec829435982b209d613a857905c34d2489e84fd194509d640784c315f2130c2c6827517e90b5e2f083570ca909d61708365101e34d4643848718e107b60f6863f04ea0b5c291831109fa0d6216bc15904eb07b431d86350c7e09d430985230622195c27e930c84eb203c2618af9098607b42c68bf50ae2130c1b5880f132a0d9478482d706ca2d440ba89c904e90b5e69a8c7884eb275426d845318fe11047e641ed83da09d430791f105ad0e2e90a806286b317dc3079179261612da16bc3ef06b217dc3e34275894607b427e82750af24d2213ac1ed101e2edc261858d101e1cfc230858d07ba256c40782e106ca1d644e48c7f0cc21e2c031872507f507b60f688c502b207b4462880f0842130c13a8c5d15de316c2c786bc84eb23141b5880f176e16344ad880f098615c4170873f0c8e203c23083651f0a26d47848fcb07be2d4416b85871fa21464293827520f60e2c7e485410b460d1a5a8cbfb090e2fca57ccc5d18b2316c2fe82d38b16432a0f6c1ed096e))) (q (q (ReplayFast.packedGroup 6 0x734071501ba41a280a80cc5c1228140262fd86272186432c3ba9009236216444fe5009940e16545404b1b8b162c6a0f4d20103d1197606480d5053e21da116c08f0116032406a934683df179417083770af20ff432e812f22a608b431984fd03dd3f367e6807c86ef0ddc1ab88c4a00742749eb4e3787f20fcc71b409793062a1404b8a0a83d7148c0f54ff78ab644f49764ff589fa4dbc1cf83d503d93fc611780e2870f198c932845108962be432d412f8c26210c32b8387025d326e2c68c9a854313c42ef8653057241e41508017213d27762c692e893b7198c30985990622210c32b8439063613ea4ecc9dd13b211944ed4cd38bfe334a1c3c523070d328e2c7858b140d0e1e1c384391946454a7f4c46124a133366668cb89fa74b3c2f28dbe9fa317942bf49dd88c2117c4ee428f86ca0a3a7e7c5930b2a32627e6d31b21053f2e6038ab1153e120c5494ee982aa05a2570c6290c562b825fec61721961dd431485c90c5630643a58c051dd22ff25ebc3d107ae10c45eb4fc98c5218ac5244fc5889a4dba190c661262e210c9f482250641001e003913c9f73033c22c4fb78b1e482a7d4c8fd20312c6691486748a5f4e0458c437b86f614ba74ac5f121692f9e314862b17cd38b67168e949f2f49f432b4f85a30a145a190c4f3064107c626b85e12546177c71084ed24da213c2bd81f09eeb477432a465d8466400c06e80e11d9a19727b8c5810b06149c1f74f6f87d215fa7b6c9c900924d9a74ec3d7162e0172712c5c319c5151e28d8546800f148c30983fd06ee160400391e4982f158c5ec4c0fa74a38947f04c039806121c24c8c0e975b18a43158c050932305a41dd2e30cad01be276883b05ae01bc74e4ba98b2e4e5a574c58f0b162ba227fcba909fe2eb2712c21b02e24de26fac71f0c5e1c1437e918a988f137c8e94c1d86ca45547744c15a6d6038a14ec0fd05390bae175832905d6072c1784be58b1e162c58e4be18c8618dc98d429da5060a725d2d27906a92e5e5cb830d06162f825cbcb97060a2e92056c1bf01591f76104808f1e391d563ee800509950d9e1b3859707ca11349ad454581c245da297c51b0a8a1d542974bd781f6115a5d4cc1d188e0c0c5eb495992b230523ccc6070c9a4e6c3cc495997520c344ac8be48cfb189c33e4defa38e37d47e6839d1f910916145824497ab189c3148bd495fb37bc2c8859315f937d61d483971fa50d861a8857e86bf0d841af8cb89bdf2c2c2ca8c90987f30fc610cc2124e50d7e1af8363193d0d861b08363192937b62c6858b193d338e2f8917a983318a43158c1899b7437c66d47618c061d8266ec3e51d452c0e2c7858d0b162c0a661ccc319c633742708cd085570dac1554d0f8a2e144407e843508a924fe49f83bb075e0ed46f64b179a1e389458b493f927e0ec41d48df4927f37bc1db8fcc895312a449f4f5b804e0dc253fc445087e29fa79ec4dd06d50fde96f83f681b3199c06c4f259e4a14ec29e8fb69e4b3dbc29c8f7487ef11544e780d707ed3c762c0858301220822155c39f0555375e7d08ecf057a3dc21d5c10b0679000e076826b05221b7485890b300050e7e1d5839e962f343c6eb493f927e124c58b4e15886a1442033c0fd00cd378670a8de080ff03ec03f4c3d9fde466a0a2ca31028a2a2261acc35090e30f278bcbd30c2d3c2630b8cc78eea1ddc3a58cc69db3137c0bb4ed58c564e0a5dcc08f011609925b1c2a517712d865b0849916c5323e65d8487199d20b6416849d09222daa645cc8b191d31de232860a833b31dc0ce4ec786061bfa5a3d1a9168d3a762f090808f031e040074189a61e2b5200fc01f03112d463308b509d2f17d495a4af9862e2be2654c5c119510ee61c983b88233178c08c4e8d8cd2490272cc58b2295386626d92d298eb0bd463a4de9810a3862233c60525e904260848466998f17c46f449cd81162732654c62d198d0ee61dc9336939316649a1460b8bea182a089cf35022508e6315823892273cd44e441198bd2046448949d793ae124424e8ca89caf185c72ac77f0e1a0a2c98844a78a2e129a3acc28b21b50c7e18f831d0eb138a65e990ca8197136c0654e2389b64a7c08692e69be30bdc0dd4c5f819a317a49bc6330c6e097a065c93702de4114039807512ce032a6f5c1d3220d375623284e72729042e0b6810b0295338690789fe99a7180451949eb8ac627aa664c6690a2d32d6334821c992f467c50f4b2b965612645924c898c2a4f22643d199179132162ff860117a132068818346821705bc085816c98ff159c86b8a8e98fb159c4b1405f9e5a3cac7148f251e4e017c75a4c61a2ea3182619c6010bfa2f625d8d017232a2e7a3f0cc33093233220c4c2f5004e004c4e487e1044606240714ba197422ec263dce8d1c463b62616d19322c5253e094894e9327264c9d64bf7985a0c0c60049018d82240234ec2a502560d949e543b397ee097a0f6c61503d90466276811921010eae1d9869d1bd60eac6f84c7981ee463a213c5fb0c99062e002818b084d31de248849d1949102e205836a98e71efc4f94c718bfe17f45bd4c6f89e2038a635d0130ca931a6025804f0375319e31487be98cb136c334904698a3033c07084569877126464b4c07a4ba3142601cc03091a301a619ccb5091a32a21d6c3ad1876121c6194bf7a31e) (ReplayFast.packedGroup 6 0x19cc4f5812110864fa44c584ed0602319c4f24673812a4e0c30b86290ef6279433d811906120e2c4c546718bde4eaa329c5ef0c4e0c2c233878489d7000404a8c3488cf3f94376846689931dfc38691ac87d31b6465d83e9171d11c61b2847086bb17bc382870720321c7a190c30126250c269b389c91cd21a9404d804d0026072c0c992ff0d6e13ac1f584c8860f1a94833809a833f0d942e0417b895a13f2090d2c7064102562b38095145e18044ba86170eea1b8c50b92bb14f102562b381210b2205ec48281f503f24c3c000861505921b642e083d506ca0d741598977146218049c186170c5218ac67487730dda096c04a8a47151a2a5454589ff0cc2134c2cc871282f700040908a2b000225c43298a58824316442e083651431025630086170efe1c343be87430ef619ec3ba86e30d5a048433783310ce619c41848307210e05ec0cf809507f21a549b0842f0a111a6e18586fe8b8317bc78485c30b8244fa329c5910d39144e313867488c7121c54a445791e611cc6bd43e982560f5670785c10b9a38ba1c3c93912c64c3c4a043778a524682170c4d70ea9062e009818a8557149c7b742a18a4e337214bc629249507c62f8907a821318149a8405780ae04220f7c4db0369062e069818a835f1ec439f411d8c5634d2046c08d109d013607a89cc8003013400081ef023a198c0d7831b108616643d49307136906be026837703de047419b86150ae63cba08ec04d06ee1a6c00081ef03e2185443b8317035e265408e829713b615ca0d7c2fb21de027c31f930303760434940411d85f6185443b86630b3243bc1338995014a0a8421c843b0afe17942f385d90a4e08248198373035606bc1a0811d059a059474e42a1814a16648d382fb0c2a21dc331915f1d2217842f185d707d240cc0158373035606bc1a08ff5023a05941664297a4ae13c42eb915e83e301340f783770d36000418c84d70b3243bc81991430bae27420f7c0010c2a01341bb869b216e1664331907d052a0bec3c786570cb6175c2ef8613206215fc2c0857309fa06f445d8439049206c422b833d08c60f54155406785f6198c83e8657213243ec2eb8e210f41000630a804d06ee1a6c03382a105c2194c000831706362c0c33184fb087207bc58881f083df07bc14b42e1809a0ddc34d80670542198c421915f0bf2013418b8b0306ee07c61708a5303e10b865818c192195000618b800106320c6c57a92a1070e49945f8857905c23fbc155438781ee3bb462e801325010a8617d866320fa195c32d909921f6175c27d8a7515ea0a8471042978622231431c883a80cf01341bb869b0c2a019c60341f18d7a18ac508406789ae317c17d86630f6213b440d8513070e210c32d8c1b0bc2178c2eb8067273e0c645f781f110120a5c09a82cc86ef198c30a92f11fee184c29192d10cae0ddc2c0863926151a6e34d804d161227745348e9319a6432a5fec58b26f92eee3008b2a96131a6c02689dd16120be4331859919a618545fe8bbb09da210c2b94b09862e4d345844bbba1962ff46758c628f1f1e3c584c2f90cc6196c27884f3136a0cfa534c2f90cc61f8618b878384561e0c8ab46bd8d7a288a34dc7e10d36325c4fbd30f16111a6e3f0869b160629a498789f71daa27d2534cb030d36284476a8a0e94a74c3c865862914051a6e30a804d062e4fa42b9869a8fc31f84616486f862e0bcc331833e8fc32c0c3f08a4d0c56321486547e19606013418b8a6927d230cc3738aa48d3729a418b82f30cc6196c32b84f30bc64f4c34d822f032607ec01387b9067e03e48098e9c8e9f30242438c10809b1f842b38c2d0fc221bc30a874f2012159c026474f8b32156c92b90ef2126176c2eb85d925e20a4c3a788c1182a161427e83ef0aaa00a4108404d9c4a01344ee8627149a2eec547404d90de1f8400c861501364d9c4e4804d1eda081400b8fdb210631f23f0d09f0fc2433484f8e2510de294c92b858b150e2a541b284870fce3822529d0b1219a427c712858b14a618ac15389851c562a52858c86f213e389485890d1947e26145b18a94a19b427c55c50b7a6ce42d604580a50d6e179c10481831cd130563d884db17de3052858d2572147176435b50a18b2246e284fc9dd0db142763008bcc96ff12345bf4e25944e18547b48b5b1c491d3e14984db05f209240db8cc90e9e3d0a849d2570b320be415c809b04be0a0c659832aa1070a4c334816f17f24dc419b8c749c4b3d949b18b6498ff32a471290ca96cf2d9c1b28b7290df31fc43750098ace2ae24abc567140d24364ab848f193121be8048a95141a2ae45438a3f144e0d94824886f121942069878b76a0b32c2c566898b25762b6a824ca0d1572465c513407588a201d407f42b1856222324ebc19d24aa275c851882c811b023404884cca0630bec46a4e97a22240c270ace150a2d343e22f8e9686af0d5c2bf4bf5a2560a6c5fc8bf498bb136c17d8c5c95eb136c7118af491c717bc4714b3f96822cfc7238b3294eb343c3d884db278a2fec954827b14e9343e26d86691a1e4f125b1c60116c5411e8f790caa08304ac7074e099c1e38248eb472d82561cb495d4e938c56300a5bcce9316692c062c68a168b7716342dd49b98b1a163c580499796f205d44cb46cd8c5626e235cc6cd0d71409e3218266809b27240269366a04b)) (q (ReplayFast.packedGroup 6 0x165c9a0406f9c82150c73640578ace046402b8173031201bc0c686010c2e2fb40f980a3063e162c00d812b261e1cfc9c1418d8c02185c9878bed0eea07cc3a580a30b1606343738988831b165c1f382d306220d6c72c898c80df0ccc0c4817300ae063408c858b00de0f8c00d8ec70b1604ac9c1862918090f8e300818d17ce432a037c6010c2e1dd400d812b00de0f8c7638c0287c74eec5f1433382e6180402b81190b160ccc36690ca866701bc9c1862b137612344db418982e618040c6861700ae04640c4831f0b16180430b877f0e1a1dd42f88c7f0e3e07cc31480a316963a0c564431f8b161d3c169c3e709aa165c82187ff254a03dc8e9938b0b0613d47f8418982e6015c08c86010b16062459c90ca8313180430b877500de4eec59d8499166905ce0b9930f00ae046416983330b1624140f9841701462b6431490410311028e2cb82f504564d9c05480a30542022c41f8913063e0f8c2c1441782324c3c1ea812b09d62b52199c119130e162c96384eb135e26a42fe86e685a7105c0b983330b1604642cb83d5025626745e3862b02ea432c35382d31b6d105e08c859707ce0c4458886170eea05cc2c593bb133a0f52199c58b07aa170423789a482e7063402b81190be22c842c58173163e0ccc56092c709d631c43738b2886670a2c1ae833282e726442cb862b02e62ca4865878502ea171c63890ad05be0b4e10d931482e701bc5954057831a046402b817305a64c3c20b8bed03e60fa434a441782e6189c5db43e985ea08ac04d93670542022c054883f1226151402642d38c02185c3bb85f116b62d3c2c582d3159e13ac9848b8485a7185c3bd867b0eea1d2c2cb86731fc613541f3843d1b7e1e84209417380ae04640b9930f16b62b742c584eb17aa38a20fac2a303e60c1a0b9cdff1662185c313858b0eea46a45924057831a04643298235082e132400d82d300ae3b1c5ad8c0c80af180430b87750dc64aec3b986ed00362fb40fa81f90be22f8c61c86f5048618ac371881f054a180418683e905b21dc45c382c10a324f5c0b9876f00ae1b1a169c18d0c02185c3b986ed1fca1dd437a823502323d2c5c387550eb2303c7f08779205e0b4a3acc69b13811d5630086170ee63f944e389b30f1e2712264c41709921dd478b44c99e2e1b8c3aa877f0e1a1d643d484c9255a2f323d4cba30b16189c8d48b988f430d6c5a147598eaa06347a583308eab06345d98b95133e41ac0958ba6882f063408c8dff0c2e1dd43b987770dea3f943ac87550f42105c2f8858b0ce91e861f38c0f200a2cfa3aacb4f16664eb43aa83e902e24dda3accdff0c2e1dd49dd8b1e8ca7063408c86710c2e1dcc3bf8fe50e1a194c98791050eb21e847638b5b15c91e865768adf15d61e3e29183e88eb32b7456991ad15a1194e0c686710c2e1dfc386877502321d643c7858b0ca51e3e37a878f181e2b0c5ab8b408f1f2d3c5748627168d1d665908b31163e1d64560477d988e1c823aac993169d1cfe3148b068d3b08c448946718bf618043388dfe8ce7185c3ba930f236218a45c2418d8ace0632169c9b113ce18042c586e6831b063416982f90ce6198c3f0873f0d3a1804644469d8b161cfc33981190be2185c3ba869d175a1c7a34ec69d0e9f0d6c663473f823219cc03784d90b360f6c2c583d51f92432c2ff87e68d9b18a436646ff8b36136485183da8ce72d6c86842d3831a0be433986630fc219cc16981190b1617041ad869d16722eec865469d8cc60be42cd83e7102e1ffc8a185d70bb2028c2c2822513a119ce1698b5b0d790b4e08c859b09b20f6c2ec86b702322d6c169806f1672162c823418d8ce627dc339818d158e1264565418d8ce62d6c08c85930d3a1af459586010b82432c1ad862917020bcc18b8f350cc613540c690e920861ffc3fb84f501ee175c91e80e28d7b2dfc5c4469d8be22cac300861721961dd43158b7909322cea339c1190ce64c3c65a92548d2b2b745878b63131d19ce08c8cb510590b4e6ff8b410c560b4a338d30f15b9194e2f8871f224e2ce40fb8ae089db4afc3ec44eb87ce43b463a85e514dd0fee2f890be87d3430c3ba86f505b2086c848438b804e064a08cc56702320254184c1f32671046650b809503e616449828f650b2202540f98c7e812b046404a8c99090e324208cc09502320c24243848d19610c2604a8119198a1264652411989d6163404a80010ca619c43398695090e04648048309071618a4552438b8bde19d482585ef0ac632dc09093e907f64162184c6610c2a13b442192f0823313ac3298673012a19c434a858d090e1a749c18629195613ac04a858d0ca619c43398695090e1a741f493830c56046404a8c850c2e1dec33d87750dc61d3c184838b20b11a7604a8bc88d2b025400085ef199e198434a85631996048442193e9162613b41808c6719811a5604a858d07aa04ac65246738ce2000404a84eb190a16342f78b2d171e19843398b8b0242210c9f48acd09da0c046338b828ce702549c186170c5218ac3bd8b83167a19ec08c830907162b32338c09509d616342f786270f0a19cc338925b054a0c2c23346718bde189c38f87970e0a1b643388bd08ce717bc313871f0f2e1c1436c8b2d0ce349342d691608ca702542758999012a26b415289e1190a00042c685ef0ca627bc3308671137a) (ReplayFast.packedGroup 6 0x3d72117c22f05fd236618a88d8937b3c947b949bb941e27d40fb8a38936f489c55c436786ce24ba4a8c95127a502a617a8267126e02a4113802a9367431c57749b18be617d45924989836e4db407b898893533dc42a28b5e934b26942c58c86934b162c0ce8c2d089a269461a882702ee198426f8c8f06162d743c949a58b16267e0ce8cb51859113e5c5844e932b16744d74993829605aa131c0a504c5264626c91648db316642bf44959e8e1d4c37582b50b9a4df2223c423088d0efe1df9070833f0a2c50941378196267c09b89930b1631fa065c993092a38cc76b80cb0516267c2c58137033e27fc4f9858b13220d8c4fd844d07aa1b64095922724863dda4c8c58b0b81067e4fe819f13fd125676b80cb051648e44c940cb8196267c4c9813714364c3c50040cb933e162c4c9813713221254065811f07aa497c4c94991826e0a642bc8994892b12541b340cb9326267c14c820113220b24053805701961234719499f8592194c14c8f1a932b0b247c6495789b2136c04a413793262dd49788fdb1ed20b244ab82990ace298432989631b0a159c51c82a50b1e156c317813720ae1bac824811f269205bc1e28f2093270a649f0820125de26461648f4e931f17343e1498d9e923d324c5c04302ce04f24c4c40f26be3bb24b2cc2709f125868d3802a9283141c54c437d874a0df481c468d8d1a00ea49cc5f11e81246e6928644922317dc32f88908413061c6f941fd8b320bf413381fd014a0822482c20105323d5a092c9771432049449348e38f563b3246fc6291d95128e46f811f206e1b8437190ad0e0a128c38d42b78be60ada45dc1712265200e31391bc826f189c51c830b16ba200c2d6813691130b149c84877955a2a6c2418a8e90bf15e4844444f889e2e322fec5fd23ee460a165c61500ce0b2a42cc4ad09f1213e10092ef1ac51afe35f86c8907719c4664482b83a61eaa412c6650c41207e8ae903690374b0c9ba41eb8b324c5c96881ea902f494c87046538ca6298215ec6051465054e6fd82bd1c7104360dd81b7021a33520a8c15302a2033487b48098c6e18cc14c90d50f8e09923c7ccc300ce1e3c6308cce9007189c47140c3927e030c58b47ff8b162c623fbc31716bd1f8673485e721d91f663cf93748f53209481647a58bea38c2123c2470401111e1fc844705191e8690090208f1f318466d476f9d021dbc0ad8dc28edf3a046de407780ee31aa3acc489091e2a323abc9611d890076769801c8eab0894132400b88f2002a3a8ca010516296a3a7c0e121e91cfe968913104b91bfe0098f5a8d9b22341f746bd81f6145a34ec93f1f8e186c672469584fe12da1d0c91103360e846e4442f885e10b47d9467389b619942fb92d5217602c232acfef0ca919c631a91288cbb371c86e82628ca70a2c503419b83363b9a2e8d27d096d173e71683971b91050626a81408b9717dc32f87fa8ad71d8450444c1898213ea2b0c52307fa16022a0c9ef171e04ac65d452d8b321502292c12b15250dde2c983768a33120c24b8a6c89eb180c276c605153913264928365124d0d9e1b3891a893340ac577437b83ee0dea147c5f1051d0dee2b0837a88af167433e44178be2162c20b444f8aba2e4220bc6090b3a105a1c4c6d30712106a224c51b0be214b499687510b96453220bc4e50cf90fde6508365197d0e1e31a896486ef189c194436783ee2472199cc3b19150ca60fb85f10665018e22684d90b2e104c1ee8ed900c50b5e2c991de8527121c24e8a6c850b165c1f390430afe17949678df9039a06fa104c229011901a66e08068835f1d5c3cb84568267023c9db40a780ce165c02b84dd02660bf4055865d001e029c46f81b718d2043410493b905ad029e0078597014e469c10140a789ba029c7524133826631f41c38133980e04cc22681ed092212745444133980e015c413866102660d9c4eb413380ae019c60381770886209c31b81af0cc2137410081330ace05dc26f86710c2e1dcc7f28292826704cc0c4883f251a00ac194828506ed0a4e03383f7090e0a4c61f906c87ef25643c98aa087cb15ac98743e383060bc21f0c3e50055003e05582fd0b2e137413a800f11be06dc11282290366043414f87a5111210721b8c1871fa5023626b8c1b0119019e2b38066866719d44158ce28267060c09981b4865741fc19e42d78faa003c0f083788527420458741af826a48aa033cc0700ae06bc149818d00ae1ec433484dd05f6165c85d8ffb0bae0b5c19584f109e6019c06780a1089e41bc94f8fa900a20f9465a837080cf2be4033432b8f62499442f844913950a4e02b81af06561374055859b0cd23fe49738e230f621bfc7a181cd05263f9c1f082b8865706bc02b8e8d089a07b424e832b261e2c3c2c588028657162c4018b768527074c1958283212106be00081f3035e4ce464b41af8666015c0b9818d831a0a4c0d74333800207cc19983e307ee162c7f685fb17d50fde2c88bd31fd90f8e2e185d121550cce00081f30b1637fc30b87750e9614cc7f687350b9e146485e817300ae0bec5b383330d7a2d842cc836516de13b45b684d7234e31a410143338b320c7c89782fb09b63a3492b8c690bb6080c0f08525238216141fb8c151f890c7e014913485a747044a8418d8f623d0c15c87f1278a21620c4c69d12a505ce10080008233))))) (q (q (q (ReplayFast.packedGroup 6 0x3ae450640d98cce042c08280d92022403c08482350402049c5ef8ce7136e0a942c981ce824f156c1bb8ab48213049c08585f501b2403c5578abd153a28ec55a827f0b16042213fc6670c42036450485df0d6e293a0e7cd5b20ad05be222839a824f03643338621024e16342c7858b039e327406c86670c423ae458a816f091224f20e7cc931d722c32093c0d9201e049c55e416f89b2242a093c6270216041406c812723ea2f2a093c10b020a199c808855b0c4203640b789d31302049c1948a831d7228220b7c10b020a03648fa8bd8824f17d48c3410b821603645b9410b81b22dec2748667021604941ef900f0cce18842ef84d3070e19c474b827f083237aa092c66701b2404428881770c860eac1e785748217122448e4105820a2a24082900f152a199c093833d024e041408f810b033204940e783130cce18842f1816b02de0d0482280f9189a3a1417841cfa01e199c7b0816a824f0dec082811f0216066450c82a5024a190c1798a47061a05ac4858143209a2a32085c10b020a25da085c105023e274c0858a8d091e249a082c417039e274c333811f202225ac093836702de05ac485904509b219c4102810508de38b20e7c417023e04a433386210bbe403c1b3816b1216190c26983870ce23a5c0e7827f0656106635b829a882f105c50d81290256105c4bc811f08310b5e31382d7102a20641874417882e13a62418a1e882f047c0958129082e10660858366882f120c4be437b941e1584518812b134e0dec24189aa86f7105c2b08a0f146204ac33389a701b226542748621083217e44e689a3248e3ae44d0837b130d158608f89d3021615845e28a8d091e251a2b0c9d3023e042c50781291292120c4a544e9941e047c06c8bcb025604a44d7810b1299105e8078b31275e403c08f8b310216253c5e6410b85f6199c31085e3201e13a4085834102d6105c13f80f9208a073c0098fc1053611748798fb088332cb409589ac882f199c4c9833c86d340dc52542df8ace305a142d325197906ce4bf896f023a26020c5cf45233505063178e950dd64cea056c4e50c4e02b42c684410e82191c2828141015a0fc469b84411a9905062728d50815b105c3e1819909ca203c20c81b305be02b444487970ed224345ec40ad8b2e191c28284d507ce0a146df83690bca1f746fc818b015a05042418c3685bf06cc20b862726ea120c3cb83fb196d06ce40d87c3277e203c20c856f0c221f0c830852309ca191c313850509f215840ba92bd0c961cf482786fd1ef24244829821b05020b7c2df87850c3e169c2d485a50cce3e640d98fd88ac315bc308861f0cce31042f8858b02122eaa20cc80f0f86165c1688419122a148c83086111ef2414c0f58560922b105c486848b14e524362f8858b1246120c6564889882e189c39a83fb257a335a20cc80f0bee1f0c2cb86470a0a13541f38dbf0bca179c2ef8df918aa403420c480f8f86105c2468abb09ca4efc40787970ed22f6c2f8858b12462aa2407c48d0c4e1cd41fd92bd19b1105e3e1848d0b3a481420b87970e6a4af4247848319720b4465586470a0a36fc4ae85e50bbe37e478c9065183e3ce23e1c91509ca189c40787c3123e24843b4879707f63274444890c9243123c5e088891289247e16884e50c0a247c5cb86e4923f189c3cb879f07f61c348d68c2a901f0664245880e922b12342418c948f87105c2418c9084a7094c6e2436d86da03c40748dba86f7164c1bd475b8c224312264c2fd0f4511ee2fa8eeb047218bc14381f30dfa4a4c12f4449824a049c094896a82bb05741b3c92706ce24cc243892886cf276c49784c9124e24942c8891d0bee11ec4eb89310a360a3c22486270c5218ac2e68915126a24ac49087c309ae0bdc32f87a306cd11ee49789db124a16442f8855b0d0624d4313871f0f2e249c798875b0f0a11ec4f3892c88f7189c48e892f0c2224c4494891f0a36182c2ae88f308f635ea4edc92f13b6029c49949e78ab64b324ebc92d125249244eb839a93b724b4923839b1252275e242892692a312141cd492d925a249c24189288fdb11942738c4f11e61e5c3a587350fda3962418c83112a1098e17e826290770b1441d47558b321d5239fd1170e7d27463f88af6831700940c549898cd2168a4b9c0431f99248e3148dd48d97163c36543618a4e0d82254c3930951242e33283de83e3146c1b281f087bf18949698511174a0f3c3498c5900261d721cdc90b0736017453b439b873625cc491439b901e0f7c70c8ee3145a137c4e8898905f60bf452a839b11d5262670c8ee3086a136c4c4927093a328b44e88a4307be05c4822877118b21bf4162879f0e4229524e8c80f07be0bdc02e890b09b649c470c8ee3086a2742274c2c509d125ce536848914d5203e5168a15054a25cc4078a6b1c56162c53949d19312061c0bf90f88feb05d43fa8eae92ab162c64d44e98cce0cf20eec6290c5e1bf49d3928b1d5e13a40ee90b8904317d42c7878a8e93164c2fa92228737208452a430f9cb21d2c3b187491fca162c2ce902f12aa23cc723830f0b71039e2ce8563219d01be0378e7c8133341c6d3839b1b4100be0738099005d27361b2851b0aba39643a581ae939718a438f49c989b24e4a4e3d28322312676968907504bd0aee4ce82ba938304ac15b46598cb2480c2f542ff9eb2) (q (ReplayFast.packedGroup 6 0x21c104834b04a2112c77b8f07049a0924141929b03f9112e04280870882233444d8eaf0dfa1e7c9ba88bc84a302ac1288441119a0c1444d425185fa17dc04280871dee094412488d51df63c3c2d68f030c3a3c321a8c405221e4a221a5c085010e22ac44b858d0d4e219a170c09f014a02ac461858d0412242431388b3010a021c5258eaf0dfa1e7c1a582e109be1da4447434b810a021c1148d330c5d027e2258633013e0d2c0c280a50fba15fa1a5c09f0896197c0558235010a0224041808706960d441cf871d0e7222ac466845f913622fc8288eae873f021404390ad06de22c447f8eaf11450dbe856904f010a02240438ddf097237444534351816e02f405f80c1010a022445988c3121223d4525858d1a9207721a5c09f089618cc05281830fba43b208ec0850112020c47f88f10e721a8c805409f813e0934225865f10f218cc052834b06a2112c32f809f03e602ac044808322b20dbc08e88cd121e0d8639c85f106ed0476042811d116a229447c88ed060a48b208ec24d023a4c5c417411d83e6180c0428087023a0d8427288ab24ee226a1b7c0ab258e20bc1b788b511560d8445b436fa5f645641b787ff121d0dbe97d87ff010a224c46d923511f10d8604480830a3614c41b288cf0fda234a1a8c44b0cbe027c12688790c6602940558235016e02f405f80c1010a22cc461890912aa240c2f8834b11ea077452592c7105e1fb4474434b98363c7204fc44b0cbe18cc0558085010e041404f88b3121225544818a4b0c4e17c479f4105814a060c1158f1c813f112c32f8879080a069404f80a501560bf41a8845f080a18cc013836107da0d2c7f38197093e09241e8861d02d604141e94351889610140d2809f014a0dbc247852707da0d440cb84c50b1215d41cf839a898b451c30e8589252a057224fd0d5126d123e225865f10f2101405280ab08bf117c49b91a7011a1d3c1f7445f8cbe08948b789011e65112e0d585f709910f861208644834f4b540d3411d91da228445e88cf06ca04720d6ce3f1cf6150c73541a786f6090424783e109b6199493882f71c32112c28881ad034e073481d845f079e187c34185030bbe13142bf41ad89b6199428882f72492127c0d692a11dda004c3ae845f82d21dbc22f891c893f20bc0428083010e38341fe8e0b1c3e150c29d8e170786387224dc64910c20a2c45b448f8cca08741f0c7f3091e0f82249c083010e1b2a247c2f71dc6137c2478493113a226424288a08927124c45788a9090a22b2249c083010e1122247c0850112021c424884d10a2211c42282430c1a1bec93b873b10c214543f8885489132114303927689031b2c2c78fea88bf020c04387af0f4e1eb4224c243088b1be420cc1390d95105e36592371d050f86120927087bf3fcc28a43d58a2a1ccc36442d38b3208ac16943ada29e46ec368438b8dee090a1c3c085011214547ef88ce86f7012441b406f905e020c037837b1c7614e4721406f905e020c037437b810614ec29e8e6e86ef1c9489c436990962444423435d84822352183c067060e0eb21a0c615026d0cce7f0877925650c1e2b3805706820ccc2c885c118fe0d741b281f306ee18a41b4837b07aa047c18388dd160d0dee563820916d90da62c885c106ca0da21bbd38319110da63158a468667029c199430980ae0c24183c59905ee4d9c1838bb9014a0abc27b436785fa135c0fe8c6901190d064058c96867b348c68f85af1a4d0cee1b48a1e86572d5412f432992260e2c1774313a1d6099a16fc62f21961bac16f919517150c3604883e085f3415c1538a5085af348432242c583be4f6a161c3651d61051670184791cd504a60948f4482774b44898825e80ef17dc3078076825310ec809856f0f190436086813a81b318a463b404981b20b141b381290eb2036416283670092112409d92fb0252124c244839b028a28c450c92490fa218341528a910dc2412c7f286ed05861edc18082d7152a492454888f309be40f47548a7885af28c41b381450fe23a2454584650e5e183426f92db0902346429f860a8093036416283670252199c17d849309120e6c3ac881309b63d0c74684512492137c21e8a9105ae45ac4b99013009206dc71181cd24ea26241eb8a8f0c36313c9548a948093012433942d781b20b1417d84db13664a7c80f876e821b407c086412981b20b141b38a8905ae04a4544924705f104a60948a9a85af126c54c412981b229ec5448a1b058a0d9c519866702522a74308861f0ade0bca094c3650252157428d82d7183a126c5508fe90fe22a6217cc0d9058a0d9c179c49f073509fe29184fd0afd049e3af9071127d049618f935504c1041680f869704cd0366082900f144e0414093891d1436288406c812511e61e6c33d859d020a199c808855b0b16313c2dc843d050e20ec0e7ca1f09062862092c10509be13940928a1e824f041450d810509122862085d12f21a5042621e8de1073504168078109147e042451c81090bea0364082858b02160be44dd8726821703642ce86672022156c31085f90c4e2ef438f833a821304242828105201e21dc2c591f50c4e2a842418a948213036408286672022156c310900f02122acc0858aac8213274c15281090c4e042c4bf8a8f1c56328c75c89dc8217189c2c591f482132a8454a8ab908be146c60e938d150e) (ReplayFast.packedGroup 6 0x1ff2052c085010e1224423409f810e1b3c365408d800a0204052406f81020014052808700de027c040808d112e0c8c43f830b1f0502360028081013e021c0558085023a181493b808c823b22bc0408005013e02ac060c305023902ae04280871092211c2448860813f020400280ab0182027c42b84e510a1027e00280810156030404f8a4b09ca228204fc081000a027c0028081015603042718085010e0b7437c8723023a22c41f38e8711550476042808705ba1be409c80830d9503060428083010e22dc43080c1114d02ae0408005015620f4272809e8183111416e40a58106021c45b8861114e112443e406f814a00141fe857d00de030408e8145023620bc34f88fa828b470c4178f1311f504760d4857b0bee06ac322861d1e590306002806f0182020c73d8e770b5e0a6472840c180de15f42bd80a5086210140418e7b000a0ff408e829d1ca216b473c80c108a6051422c40c18106046c1e181ad105d01be2be857b000a0ff405280810182053c0ad811d053a01ba08ec0050102027c0c0910922b2046c417859d11fe0474487411b8c223a9a037c4310afa0ff42fb8f9500de18442a8856f1f724b92037c57d22e201bc6df819702361a7c0c2406f905e3e542be917107fa17dc0418c5104660ba401281550d3e167403788b710c223c444a861b0516054c3ab415b829e030400280a50532001404091710106056c2d78e2682b7020c727849b1cc5053e060857d0af6001405280810bee06a40d584050c8a027c538814f0a0e3c7c0ad861d0b5a26320adc1a5236605ac9508dbf032d053e0d285071d363c7c0be815b029e2fa20bec7a705161eba0a2c0cf1b7e45a2060c0c1010638d2060c0050102027c20291ca814b02940028085010615ec2be80c11c363c442028f0b14e216bc77e40c18182021404184051c0d03060428ee7014a15f40028081013e11040a280c1116e22ac2718dbf1161051642588611b7e138c42a40c18106021c20b40a5810a021c76d409f810a020c04388b31212292c42b84451d5d02068cd8081096d0236433858f0d4d02060408005011a027c04380851df202941208580814b021404385230a5220bc34f8ef30a8649f4777409fa3e2183c2fb84b703a61304971408d810206f48cd40818cbe00142fb8081011a12dc00280850112021c77a82830482316a046c1a903560f82040c4b70c1e020c04480871c9237a42fb92e326d2466a002c0c12336023404f80811bd2020c04480871c9202940028e6124f60ce2002c0890102020c04f8e75000a0294060811b1ce504761b78938811b0014052809f010203048cd8083011203846f4916f1cc202240418e73023639d2040c0c1014a001404f85f70106020407080df23e210dc193811d011a065c8468f950afa17ac3088185105e08640e481ac8103020408ec0c1014a466c1918083013e021c72680c12336392c052800502363912040c0c1014a001404f8083233602043088323105e1a7c10c808d035a065c0a2408181820294002919b0bee02046e3808d211a3e54970408d8182466c0528005013e02140418e1b1c3e046c7094081818202948cd809f05fa0214041811d09ba4a640408e1b1c3e06e47098649023e0232040c2fd1ef2469c04f808102fa3b7c015804f001d05160e48184823b03048cd80a5000a027c04184fd07de009c08e8197250206140558145039302ac041811b1cde11fc70241858106399472f8dfd08fe23a447884e311c90476060919b014a001404f80850106386c70f811b0646384a08dc6490156242427088fe8183001406081d3096e13e2060c005014a027c903901d0bee37a47f3908d023600942f584fb01060224070843b0a46030441740a5814a04740bf845c823b029422e80a512222d7c173924f0fa90296002809f0bee0474052860f23e21b341158b5f05ca0722052c0a5013e2d7c641924f2149047604f80830112021c1158e48818308841098e3c814b027c9b391a706f1001604f82fd09ae4644002408d914e0e2c43e400585fa17dc00280518cbe0d72002c4d7013e0bf40db8599030a135c04f80a518aa00142f2926d011a15f40604005814a315406880cf0bee135c2cc8185013e0bf4040800524da0fb404680c1045200ac6e5804300a20d9c07e811d0b321a7c7fe806f07a615d208ec611113e414a060c2fd04ca434c0dd408d89ae0bf40dd8135234e0232002c2fd013e06042cc865d09ae02040448083010e131c7248e611ce608a400280ab023a030424c411d8112020c23a8e00815722bc478830511410296040809f09ae02ac17e80a5018304d40dd40ab830a25842cc81850fba14b2052c18509ae027c17e81bb21a616641338755053d027e17e85f7014a197c1ae809f01560304042808703ba047445f88a327b221d208ec085011218a408e851483bb021404388b9113a4f64436411d8be21cec08e91db10d5047639e86fd0e7617c412191db1135030604f80850112229447c887b04861bec39d851511b502fe1bb8e86817b090c43e40b7912e090c43340a5815608d405b80bd017e03040428089010e07f4052809f023a22cc46188f51496163475781dd0df616f4354411d810a02240418087073e1c7439c845f11550296484811d1199027e04f80a51cd2166411582af1e3907f604f80ab09ae0b841a880ab010a))) (q (q (ReplayFast.packedGroup 6 0x156c41e913d0ac620ba043c06f0eea0014043808d0c2d021e0028567112502160378775000a02248618085010e014400285fb1c2201bc38285ad21b502260378775000a014443f90c30f2e458438285ad2499020e05183e88103240c24688ec80df01bc46d806f0102029445c406f8102027c39a8005010a022428a808300de029c47c406f89d61bd400280a700dd020e04480850e6a145437a86ad010622fc43582430d92226c10487ce814b029c002409f9022027c42588410112021439a851510aa1bd4356808304861b2442383710f81027e041809f00a1020636780510106021c04080a50d96216a052c089010a1cd446d851507e21bd405581f3014902ae002809511f2082403740a58dc621ec8ca889281031c3c040881080a300140288067105102362ff88868103022404185911d6d01be43d824311490146433888100de212402888b480df22d400288810c02021404480570ace185c3ba86f50e6a02dc10488b10972119445740518106021c1d64005800a0dec4024005800a1fbc041808700a2106435840518cde02fa002c051000a0214044808300de21d43e2886d08c2214a037c08100de014404688d3151a0e1c399866e811b021404186c9011a1abc445904b25750236042808901060f52040c06f000a1f7c05e87d280df0214044806f0d5e1aac825904f0102014400287db10ea234c09587d1111501be0288005010a020c046806f0fb621d436488d2811b00141bd808501061f34055886680df00143de8085011201bc040c51509721194467406f90221cf437e904f0c5201bc12088370bee021404180870be61b244318fe110ca0bd49cb914910d501be0288005010a0224041806f11fe02043f4406f80de02940468051151a23d404280890106145439e86b50d92287a052c08d00a20dec04280890106029445880ad0a2a1cf435a86c910cd02b61bd88ac814b02340289159027204744678139023a021404480870be61454230873d209e1fd435a80a5229202b209cc8370b32199402880850106234c09c84d9117e16340d088748273014441b85f70e26228c43a812b07150476042808909761cec3ce84e708ca021c3fa8721245a0c045af887e815b166441b80850106264405686c910d502b62cc8837132222e2052c2f511410236046873b014902360288005011a1f6a052c0050b3201bc3ef837b00a220dc37d80a505ea08ac4c889a8811b021404484bb0fad01be028800506f601bc3e687e90fb602343e4406f80a20214044808300de23fc040c85308ca23c2037c051010a0224037866f0d56413c6ef887511a604ac8c4888a80df01441bd80850112020c43388b11bbe1cf435a80aa80a30144037887d00de1fc40408a1e80df0dec0428083017e01bc05688ad0d9204ac7bd40ad817e090441b811d0cbe01bc05685f7010a022433786af0d66412c38592bb06620c04744889d0e2612fc25e8ee4823b01bc05f80510cde1abc82592bb11c101be028811d00de2424470848311e101be0568051114e0bd40378836823b1fc444788830906221a05fc0050f7902b60288005015a1fa43f887df0fa6001405ec4830fad02b60568085010602f43f88a1f023a2a3205ec051010a020c47080bd0df61acc364887c817b014405e40ad8cde1aac8568243010321b4241887080a300141bd8081017e1f3402884eb112e02b44574051817e0dec040862711563a1c2c6872300a1047635f8242817f02140438081017e19bc35590ad1d5e3f9435887230d6a189c04480830e72030446384eb0efa21fa060c5f11ccd02fe0408627000a022404180bf09d61f3c1b087e2817f001404087cb014a1f5c37e87d88103166441b85f7000a0dec042808301021f34459866509a61c4c44b886704861bec35980ab8d9222b2040c5990c4e20dc04082f509d602ac46189030b2217c404480830eda1c8c1ff8365151902ae26991648103001404087cb10ca189c0428083113a06842c588a48103020400287bd0bea02140438eaf0dfa1e7c37d86b3215a189c04186c90156452445c40ab8efa220a040c085010e3abc37e879f24d220bc37c8723106e208c924886901024efc43540a5800a0dec04280870f963abc3e640818112020c394406f89a609048b2405186ea219a002c83706f6069c028881d00de02044888005014a18a40428089108221ac436859507bd02960378081000a20442fa89110c520b4404280890a2a1cec3c580a50b1a0da2052c595101902064118005100a014440e91590106021c040808d10c221f42fa8480810302140448895108a0204431408d861602140448ddf21824a9a028c06f05ee17dc028806f000a0dc4402808d151a242442b888f0be626e41458802811b023443088411096189c2fa80be811b02240418087011a163c36586d50e4a1ce4466886b0bea2172046c083010e1062040c8210e76377a037c06f010200140448083010e0c8c04680a5108e229c43f830b1f0239841458f9104f6438a052c005010202340428083010e029443088950606111416d40a5800a02040468085010e3abc37e879f014a223c9ba8886814b02140438eaf0dfa1e7c37c81390926215c8ea8850811b021444b88b7116622043b886fd0f3e193c457406f810a01bc26f808d014a225c440877121b21da2052c00500de137c04680a50182) (ReplayFast.packedGroup 6 0x176c1f58c5283d317dc3c741a98e0206a20e4c5f7109d06e62fb92f0835b273c2bf418d89b606e20a9d05b0b521a3a0a2c59d0c06144c5de83fb228a19f43a68763038e151c2dc8277035904769088ffe823348443df40e985fe3d7a052c5f527450186074823d052101761568ebe800b001460340078a360722002c07300ba001417e912d00c2198426d84c90242185400385711f3d018603981210c2a130c003c59909b619843f88bfb043a03841128f70800b1fc43238005023a12740524005814a01840028629090e198400390cb0b1a163c08c8afe800f01cc2ad8563000e2a72030c00500e617bc2ff860123d22c4456b8b9b27d2163c1458320800b18a400280610bfe18048f7880b15ad00160528661000a48f402e848711de2fc40ce40a58cc201cc0028a59028a17fc0528bc916162dc41458e570c2a156c142913d27d2081c1808152814b1fc405385670bde185c0528774828b2c145b5880b194902963a5864715fa1c7c31485c9195604747708c8c80bb0174330821d00ae321402e81ed0ada269437387f10c8e2f3c08e856d0c2e12743f880a50cc201cc0028a591caa2c1a02ec0a50fe2017402b809503e601cc2f78b83159a2d344cc8b650c52091202ec14500ae02540f9805d0fe206342438629198106362f791950dd6121c995862e828b015c04a81f3014a1fc42f78bc919562bf446f40a580e61854090805d25e2015c61987f10c2a17bc30b8777014a2e0c5f981f116c9029602b87f118660a945f6814503e618a404a89a52195017602b8c86800b175c3078b75014a1fc433081e9000a01740fa8073042606340fe8b0116721e148568487164e2d2459b89972749084e0fa80a50fe2001402e86130bf22e2c58190cb0c5228720fac60f000a289202ec00500ba183c51241f196ea113c4d280a70c2e2e0c3bb930880bb0294330811903d100160f480a50cc201740028119843a0a4a002c05d03d202943f8860f16ea184c2fc8647093a121c08e8a9d0c52118408c80050abe4c3c1478afe800b121c2508b1317a23f3c20a82a5270647d43c2851f0a4214dc09681230dda001208cc05d03d2121c03980a50cc2175c0c681fd00ae278461a8bd1182204ac33c405d8442046402e848503d104663078a3d045207a405287f10c8e0e4c08e860f195e184c55d86610bf2177c2eb81f109b2110c5d4844d16a22f84920811903e907c615286291bda084c0f88c4b00a238ac38689ed09b613247418b1c83e318a42ae81f0842737b41098c9e845302943f8864707260474314860f195e184c55d81e90bf232d49788ded04520a9455b81f1150908a63078a3c8443183c54f4213854a1faa0f4c60f03d22a4a0fec4db099107a605286610bae084c02b84db099207a492a805d07ca20b20f4c1e9014a198402b84db0bae132457e87f10bf2191c1c981fd0dce0472109c1e9014a19843f885d717922dc4655862903fa2fb49c181f315fa255c264809483fb184c307828483eb038c8488225045d07a60538a8e831b177c35b412f83d23e5a092ca7f0735028e1558f750db1028633181190fc901ce0338c2d00e6063403987b1014605cc097812506320c5c47e8af524ca028463741258c2a01cc0b9812f09b60bec05186630cae196c15c93e90bc644742788573196a01741c78125019e09ec4188af5081e10446f7412f8cc60c6c84c907c824b1ec447e8e8c80e701cc033899e80e702540f98663014607f41098073025e019c3238393023a18a430a85ef18664bc416f8b0117da07d2039c22103fa028c65a8095040216648d3831f04064d54039937106220684092422180ce258a109ca6900ce267c0b941fd80ce06720fac58d177d07762418a1a8393182468741139e0a044a0e1d003110906f6185907683730bdc8b2418985ee0622002c005038506b600284248357001433641a9800a1a62006c0050019069e27888e28277445c09d41a1809215ca05fc647017d065e0e581cd1d11061627981768303047454b8485151502fe54580bf0302047419683931556061434181210ae9061608e84971545060608e8aab0ad20604196901b023a0d8c2c58569155648c462b853283032db4583828b26fe1c14917417d809231b20a7c62d131d051665589e502564eca08ecaab029e04740ad8a1d02fa05145e78060828b18ac52480570b162f3c2b38617198e0d6c65481f30efe1c343bd867b0eea1d2c3c081450612310c6149385186105f665584871981056e0338aa4823b2aac08e8aa882a736e45c3414f9556287408e8aa9154a162c62b9304828b0484183413985ea1e0a08eca1d073602fc196865f0c1e1a0c3ad855b15162a9451a8aa70b160a949c68907140607cc09c862b023a292491e911926cd04e61478e2b14fa172c4bd411d8c56026c52440bf8092297205ec58f244502de1ce839a815b0e5c1cd40ab8506023c61240a58c1e3f2a051c7f1180d027e2928a24811b10d4812408985f60c540bf88d9036a06dc17691012695021e0ca819300260ca2042c005061d020671581f50d4101be291909a80a317cc317400580a200143fc806f0eea180430b8563105e159c04292c710b5014600280510ff201bc3ba86010c2e158c41785670e0a0a2c926832f0602243c9f48080810b02143fe806f0eea1bbc0028051010e18049598617040e)) (q (ReplayFast.packedGroup 6 0x18e42d68d651b4614ac0f4844d0b0215fc27e828117f101be0108011077a156c2ec85d70a9e06e2008c0110041015667a852b19fd00860468099000600840378d53079200fc02a8393011e19fc388908501160e4c005807b1b1235a46c38345018901ee1c9933500f635ac1a2837f085a35ca035c00b1e2a356499a8d8280ab000c04c806b011a00840378d53079200fc02a81e72115015602a867f0726023e00592c91a7d0156005863d0c72097c1e483930e22022c02a8d771af20d141bf842d1afd022e1c98d5f1aba0d1404a40558e2201541c9800b03b2022c6c48d87068a425c0d584790202052c695408b872617dc0768269046e01b434386df05220cb4065406f81160262010c0990116008201ccd630016363431e85f70c72099c68a813725de05cc1f880388043026403783d70a6a01ac0fa844d222649f4010406f8a6a01ba046cd070bb2175c2fb8ead0132000c67a800b0c7a17dc31c81f5089a33ec968825f011e0b2203dc00b1b124cd46b6406b80f614d4001808d01320e4c0838cf51ac6357c1e4803f1aba0d14035867f0e2202561bf842d1ac901ae0058d5501da17dc03581570129050e0e3842b0352232a083ccf3011a351c04c81070792354a083c07b01323514083810b801634fa083c34500660e4c29a843d0bae18c42fb80ed00da19fc38888cb06fe0e042168477235611344ee845b0cae118c55f40c583ae031204cc08d00060e6c04c800319e60e6c005863d0bee18e41d883a51b3a36241b5840d07e2099c686823d0d72055c254409999ea0e946af408d9aa617dc1e1857880f7354c037c5f70ae500fe0468cff007e33d2001c06f0005008685493588007008404c8003023e05a403d4003800617dc97880030ab617642eb855100164c0469385ad1a3d01ee0108cf3021601ec0af8d1a80f717dc49982cb12c5000e03d800301170f0c6a9400380f6022c00183d68177250c1004003804217dc2b98003059a02ec0a18168817717642eb80ba800717dc2b985d90bae000c05dd3010ab1000e2fb80210ae614d41008235001618f431886390176347c16482cd065a055c19f8003133a347205dc5f7004244bc005863d0c6202ec1678107029a0cfa083c5f71a5a11bc0af895f00ce257205dc02102d20266897800b0c7a18c42fb82c902960cfa045c07b072600842fb8d0119fe341c1a2912f0ae614d40458cef013233b43f384730eba341204cc1630215022e8978201001618f431c84790fce0e04676871702160de482a854b02ae0c4c08381a519e101ee1cd933d011610cc18f902c804300846c8806f80a6002c31e863904020c7c1018373081a0c4a010c5d90bae17dc67d80211b2e15e42b983c30a6a364c2ac800b1b0603b431d863d0c6218e49808d9905ae10b40af826c80cb09ac10692c88043002c6c185ad1b31002e032800b073617dc01085770986341c07c8e8b00f6368400b838d072e369a010c02100dd023e0b992ee80df019400585d90bae17dc2a891a300de3f6c683406f81f201ec00b871880cb02640058065267a0e6c214808e80cb002c04c86d30c7618e4032806f07110196010800b00ca0e6c1b5893e814715e46d7409980164cf4005839b01320e946d3409980160eec1cd408f87760ec46d0408d806a00cc6ae408b8132022c73f8d0081170e641d38cfe80df2e74209402180164cf2008c5f71fb5002e0058011011e008404588d12255002e31c85d900164b442c0400b801606b40d0806e801701bc2ec85d700160f1c2ac400b8146002c31e81ad0c620eaa005c06f0a6a07240d680a302ae0e4c31d8631066e07d4282931d1992144414d82250b460f3c1e1808d03a205a48d383791a7602ec67b8d0119fa33bc6788277001502ee0f680bb1a7a351c6a18d291a62002e0eb800a83db4bac34287310956351c23c8d2883d330b466641c9835a01bc31d85d90bae17dc13e8ead046506b60d6827d0bee18f431c813722320e520d6c5d70bb24354051806f0bee15cc2ac83c705920d52037c06f014735042fb82cc812b0b346ac406f812a088403740a18aaa4bc2037c5d90c724a0c14d80a10bb218e41178229012a175c31e85f70bb64bc446093490aaa26d435b839520e64b441088585002a00a499880a300de06b42778bd6814717dc7b48a93195e0fbc0518275042604ac10e41ad94ce37e415440a38c7607a47e28cc8814308bc1148095072618ec2ec85d70c6218e40e4820f01be07c40d68db303da33240f480a10145083e0e482351b4e176431c92830bae26d435b82410a6a155496882111afa075412182451b3609cc16a821f1a721b1c0e690450e2a36cc1078d2e848b0cdc6cb42438bee2942120c5f71576085c6b885431b6908ce66481f4845f176431c822e845308a42ec8639180e0894117d283053d08962ec8639196a08940004229812a088607c80fd07b102562ec86392506025486a878704410896123858084433e7c1108d990b563652110c5f7059102562ec86392506055c31d863d0c6217dc0fa931d199232d45fd8bf50f0e0f142888bf919661adc26f808d03a216040b49079048e4b4408f81b7012a32bc10e8d071b3634bc68a85571ae108762fb8f6914a2084c4398aa8842717dc4c141f58bee3f2a0d6c0df01a203842ec8639035907c62ec8639224907b62ec85d70bba) (ReplayFast.packedGroup 6 0x6841d883a51e7506866e783971b99065631f902683173f740c5418183a61fc40ca831d03f5058e02483d30f7205549a78c2e825f1fc40184003800604ba0afc00303f9056e00182b082a3000c195414d80061b320a5c0030991051e0018658827b000c34e413180061e82086c0030f51042e00187a2820f000c4464101800642ea077c00318c9039e00188908197000c9c940c580060cd205fc003261902ee001905e8147000c3fd40a1800604c204cc00324dd025600183da811f000c890408d80060962045c0030c8901ee00185ea80e30e2421991e680df0014861909d0c2d01b626a803080d7000c3698f4506a6152417188c4801b3a3c00640658006495a030c049058d00c6018804914ba287451a8031154a02fc55580558b160292027c565073500fe252839a80770c1423d4031954a000c018803b007e406c17e8599241a2aa41838567179e388430b8aab0eea1dcc37a8fe50dda297451a8e470666015201fcaa9154a159c0018aa9154a0c1c5e7858b0062185c3bf870d007e0bf42cc8e211556039c02790db00ab29249638aa6809f00ec52e403f826e00ee0ad8aa8807310fc1cd4031946a00c40c08a1d014a162c552403586c60e6a018c03114b900ce00189c8806301245548057154900b63759266804314a40128231055a017484d917c803700840029009005a001400d805700421502016c0571441008602b8615005a00c401087210f2e1bd497886530b324c5410d822b1fc22932010c02d00421ed2018d24d11d6008602b84df0e1a1c1431385ef16ba499c010402d8616015c30085ef0c2e0c943c987750efe1ddc386832f09be189c2d48e990043272c54091d31549006637086e31fca1c1441a864c802b158c00a8779170e1e6437885ad20d1005638d86f30dfa16b43cf8426801718cc96893148007000c00a863b0c7a043400586310bee129a00ac003003218ec31881670042002e0058015000618ec31e86310bee18e41e783c523464bc46d38d2f26ae246a005c015000618ec318800b079e008628b81f48017000c0a88015000617642eb85f702ca365c0fa92f1211e002a00ac0030042401c2fb933d1fb60054001802100f20e6c31d863d0c6217dc31c8da112360e5c0168da706be16241c44021873617dc0188021267a3f6c6d083a91b5d00c61cd85f7267a468c2618da7073a36ba017c16502a100b624887e6803300640fa4021a652000a00cc00b000617642eb85f7002a0f3c1e28d970142000c00a83cf1b2e0f2c6c893df00d6356200ac5f710bd00461d4839a801718ec318851680070044001800b0bee006429a8021002a33e46ba8d69264219dc842867f005a0e4c7eb85791b1900b6005814700da01c46aa802d0062055c897813d1a3d00562fb8021003214d40088003001618f431c8033040244bc11a8943002a07540179321007235bc13593332166421436e867f05220cb401a83931fae028a01cc00b264218e431e82011286075400a8235225e14d401d8039065a00fc03680710062055c09e833c807f19fc34390850dbe4ccc14882691acd00e601d8639001618f4100894303aa00548978535006a19fc8429333007100ee2fb83930af20ee201ac06d00e200c40ab813d250900be0018034804318e401090e70c76000c0f0820300a61074027802d040208d400c80110016277401f836d006a18e431d841d0a6a17dc2f6803b1ade34446cf8d2304d63f541c9806d00ca00bc3438199013e1b7c002805705224e8c2a0403b8b5e368c07786810d1600ec68b403f8016362c67c8d0b1b0e1a3407740218042002c0198d55002235a40eb8cf900064c842fb80190a6a15e41c981470cfe421413c820a8067000c01a8011000600cc6b780398b5e35ca019c0190bee00fc019853500064cd435d90850d1619fc96483931fae01842bc8daf007203bc5ce8da0807f000c6b085af1ac900862ec85d70022154400cc003001617dc2b992f100aa3632008c003001618f42fb8639040e00442b992f1043236346d780190042358c12f92ef1412281c2d785fc8043002c31e863903be02ea00cc2350402002c6c68d63046e35f2008c10b000600d4008807b00c200640858003007e0082030c0030bee0e4c2bc9322807f17dc09b832d040214d401f85af1aca00cc97780611b52121c1a14061a36a286201fcdb11b4a35841378033259219fc34387110dbe0d1c0308dab26623442010c07b003208040858535000600fc0108da4807f00fc29a85d90bae17dc2a78579072616bc6d4806f1b4501ee08580110006153402acdaf0b5e36d200cc10b0006006401acd030b5e342200cc10b000600646d285af1b5100660858535000617642eb85f70a9e15e41c98019004201546d1803500df0a343808689259101562d7810a8043002c99085f71b62367c216826d02ae0b346ca4019801618f431c8ebb04ce4cc400c8d611b5600cc64092c8803316bc6b28dad00664b2488190f08023002c00880031b1616ac6c74011800616b42da8db08007000c010806f0022015400c4011804201bc001800b002235546c3806b8a5600662fb911e80230084008806f000600fc1c985f701da01b433f908500324bc429a8fcb089a01ac55b8a93150a0d946ae93351ad501ae2fb8001059201aa00cc011000601bc010855b07ae00642ec86310bee)))) (q (q (ReplayFast.packedGroup 6 0xf8a000c00113d105ce000852e813f000404f4165800224ca0b1c00105f105660008aba829b000497740978002025a0a3c00107ed04f600091cc826700046f6413180022f92094c0011845048600093e0821f00049e0410d8002329a080c001182503fe0008b7c81fb00044c140f580022cba075c001156103660008abe819f000441940c38002334205dc00117fd02d60008ae2814f000460540a180022e4a04ec001137d02560008a50810f00044f8407f80022a1203ec001153d01e60008a0a80ef00044cd407380022892037c001147901ae00089e280cf0004549405785ce45c2016cc1b0061006e8ca90170575005629192d10f650016061839a8003000400292328003006c00a8005155a009492f800103e601cc00285ef14722ae454091950c4e00b200dc015000a2ab4002819d196a05ca00ac0050c2a28845568a39026e0a940028a610036180411a82fd02be198455c869b06164bb400c80150a460ad452681f30456166412f89c704c900162b3806f014e019c52b858b00de015c03580050b320bf4053823516b62f0c30086170eea1dcc3bf874b0dea1bb4386807718020ccc4ea918a80ef2f0c30082090dce00c2037c05700d617bc2c88079041200c431480770ace01ba03cc07700f2159c31585910bde01be864806e80f3291c03bc59106ca159c2e0407585f61374080406b80ce0d02030cb9717ed014e46e8030805f189c27183590f0a171490440258b36136404a40179f563e9c2578efe8007183c3328049201e000c0128027069a0d3c00b9007005e136c285934f028e30ba017c6830006005c0be9007004a183c05d802716a205540b483c9269e102c0c64017804a009c00b900f0092000c0c281550fe238640c9868300a600c43148665104e4d3c05a8c2f079a0e6c017804925f625a408c8970805f066c1ce8dc8804b12dc180802500a6000c34183c91c3219943ad835b0fe200c4017804925f600c431487bf005100be4f989f512d227fc8db872c804b000c1b580030dfe13649c3800302fa19948cd84f302aa4e3a00bc0030692033a001d00f00c2000c341860f0cca00943ad802f0786061470c8c6b004e005c0aa87ba805f1994012875b00a6012434180030ab61fc401880a1087a113425b83010c524bec014921d13e627d45038a0913fa280428d80d9229100a676b8a2b14c2284c8538a62804b12dc014802f08661a0c30786652336009432a402f8052403c0e0839b0006012402982530ea212146704029800606140bb8e1901420274013818b1dd1000e341860f0cca000c1e38655096e466c891802580d60432001d00f0d061fc400183cf00fe1a4c03c839b0b1205940098025005206c40298f7700a601241cd843d00ee1a0c2ad86650aea484c1808969243a048452c8363138500a63f8860f032e4bfc4e88df1032500960cc85cf032e064a001c0770092014c14c8003005e03f41cd4003a01e014c0248ed725a64bec332882709b605dc26f80030fe2009c8ee8029004a4a84018862905322c0c017807d01d605c408c92fb236e0a5a017d00f00920b1c332882725a6190c26d817700061fc401391dd0052009427880532542403c0c2860f02ce01d407588e30302021a014c0532542403c0248077005e03fa001c04900a605dc27884df25a6136c33288272542403c0c280770fe200c430792ff02aa262c001802901d627647bb80ff07ba053425982a30e6e412c15a896a81d7199441380770d06156c02480530fe200c431485050b9e066c716850f1b920e6c3ad92fb1dae17440754003a01e4b4c4c5817700921a0c0c2815525fe136c0298665104e4a8403b855b0fe200c4314860f0a0a477407a83930eb64bec07f819b1c5a143c6e48ed7000603ae63d80eb1bee11bc08c89fe81d703ac1fc84470a863edc4fe40ff85323ddc09080ff1eaa3dac0878ec082430a647a98f631d7a043e23c875081ff3ddc71b897481eb4b4c3328827201e061497f84db00a64a841cd807d0b9e03d207ec0fd1ece0e5c7b540fd873a0ea47b1407d82ce01f207ac977090a25e203bc20100a7014c03b86830fe2199425b919b20ea142c18f809d25721664085857504963f142c1405380a601dc18f80cfa3360276332812880a70274050807700a6080c3f8860f026102867e383d30735027603b87f10c1e0114098820280ef01dc04e80f501fa03e414a80d1019a183c332900f2486209c050875b019e31ac0b140cfa01e009c7ee81a881434f1c3328827014230f42cf813281430e6c9698665104e3f1c81f93b125fe05541d081690ede245a04ec0770d2a012414f407780ee0654307825d013a4f743f884f3034d027603b81950cca1af40248121013a11440ac409d81fe01de067863f0c86097c0d5818500ee06b4278817680ef033c0d5863f09b2136c10281a1013a028425b900f009201dc61740a182ee403c0c282050c1e4d4c7ee810f2026028203bd00f030a183c332920300ee02860b1839b014204f20d6c7ab096d06ae285919a83434924891836b176a04ce924839b0fe209fc7e340cf8cca057c06740e3953a2a6c53d828f1511033e099860f27ba13cc27880e3019e199491e81a1073619949238f8509e6403c0248205015e004c0d4c155185d038e07180f725a5068633281a1083e145a0d0c60f07264f74278810d0b12) (q (ReplayFast.packedGroup 6 0xfc546407380920bd441f82ea80e32a54550807109062aca038c001157201cc5438a9506ca01dc9248abd00f218a40a18e590ea61bac2e68665144e0ad4038814b244d01e60008073150e2ae403b9249157a376454a4077952a25445504075a48e0002039c001152a2a84923895080e3261454a859106ca2702035c58d0b162efa02aca8900aa01ac0248a59151a4e64518406b946228640008a9500d61a0c2b78a8f00920a942fa8a591522162c9128907275627fc0f98a4700df000402482f50cbe183c1158599247a2bc2035ca8900aa019e0ea8a8c80ab00040018a9514322a3c0248a5900aa28c2024c0490001018e03680ca80bb139c27189de80af0bdc2cc822b26ce0414177404d94b2296c2418a5e8097062c51940379da211d47df40259bae3df447b81c2804711e454e402194c228e455c91891441004e06e9062800301cc033807d0002120c075400180260004010802500f232d405389510201004e06c86270002004c02591f500dd0086010862b00960a9c01b402180020084012866300e9008601180210002004c7e540218252012c0b1400194ca04dc02b807300d6012c010859902520004043810f01390006039804b00ae00840948067000204ac2fa878b0e5618bc3758e2b255a174c02680ba800301cc2fa804b00ae0084094862f0dd6019c095878b0e5616647158cdf0002174c1ad911f006a018c226809080031bac010806b0002120c02e405780ae01ac07e405780e6019c025812b138247648ad835b00e246a4382911f0e92015c040809480af02d402b817280e304ac01285970c5206b4036841b0126068a02bc02500ae04da035c02314ca01cc2fa804b012a18ac9d4806e80cb06b4802405d820201ac08680c30aa6296a02bc0210cc200ca025c58b223d0006000833a804b00942828fca806f027c82b402581d600942cc8661025e00dc30993e90a46210c188818102f602fa01bc073009605640978133054e18ac03e860908ca1fac88f4025826e00dc075804b004a004c09782d10c26448c9f485230602207c10d80db0b0d00de331804b05a2287c09780250c264fa4421830101fe137c07a815b08ca12d431f864102e205d403b8037036d012e025809500fe04cc02b886f21f6008c0598073012e01bc0328629025e03ac88684411a25015e011829900ae04cc1648d851b0218bc375807300ba01ba02bc28710de0482026c471223d012e04a92c725e215cc3fb82c91e5d00be4a181df126d00ae0388452804302845af9253005e08ac2cc823b223e0bd4026809b076607cc0258021054220fc0158e69258e063c02b8158809b02845af8545045601342f387b281432d7c92990e12149024603681ad082502260ec8ddc80cb2dd431786eb00bb027c3e84037a6da3bb4920402d85161c3436b805c80473f2c0178137006e00b401184db0c8e18cc04480650a2100b6016802f026e01e60c98024805b028488f802d03ee00dc2cb8593004618a40a3814080bb405411f403781de04ea011c4db05ee061c011813100ba01e494882f10af607040d081ef005604d401b407985ee061c02e84db026217a415781c10122039a032ce1503a500b601780788047061c032819d005a024406480d301aa035c01180cf01de0642016c2f7033a019401680ef00ba04c405881a101cf4db401540b185ee0674098805d005e07040d681b726da02c49298952805b0674032802d03563f440e0402d833a04c417b805d26da254c41f802b05e200b462a882a80cb0bdc0738187033a01740458131027a02449b68064827b06740c382f7019e070432892c48263069c0d481c081cf00bc0988629005e039c0ac911f0a364bc40a6413b805e04da073c02f032604da032c1890056194401640578c52066a017c02f046a0bdc0cc8599258e08ac85a92f1027615cc85287f705923c547bf8e5b04e2076c6a58de520460c745af402f805e01946f9817f03062d7c02b85990046493c07340c584560bba017c02f033a061c17b822b0fc2052c177809103560b4c335402f9be603ac5af80c5026603640b8911f0be20c0401740f7845605dc2cc85bb050e039e13184f6818b08ac2cc84dd01ce1f5433580c516bd033e0c3819d038d0096067802502b2447c0098073027a1c9a067d11f02664bc407b81590a36004c03f80cf025e019c2308c1c819f033c11a85f102b20cb406c8627028903de009911f02b2146c09992f1223e01e457980728027004c024809f813e03f2009cf43023e4a7c74684db00920bec0da81cd00ca03dc22692a11dda004c0aa876f02d2059207bd29f1d1a03dc33484db1c2a115420780ee828317c40a041fd9476157451c40198fa20c2c00c41fb9d6612bc767415ba2460c4406dc15b01b507d61d2839a83e30ec41cd41ed876a0e6a0f4c3a30735079e1d7839a83b30edc1cd41d589160e6a0e9c4ad0a050726256846c8063132c01841c7899a00c20e0c4cf006106e62688030835b0f9c01841ab87d600c20d4c3ed0061063e0c78030830f061c01841a788d200c20d0c46b0061067626b80308287134c018405b80b6050a0bbc2f702ed066e2f887fe832f162c90d41938c262b9a0c6c5690735027601d809c831728c42418a36830b0c2c51941818bca0d5a0bec3d11bde0e6a093c127073500161308004829b05346714177855e) (ReplayFast.packedGroup 6 0x2324059405d839e0044022814d006e0f1c01583dd00920f3c1e6803f032a017c0b0904503620704626885900ba3cb202fc02b07ba0fd47938ec300b711e453d4037802201141e683cf007e00dc0ca805e806f004402283cf079a0f1c01f802f1e2a016c04d8f2b029a00dc42c8078806f053406b81cf251e00dc074801d0a0e3ecc76784790709019e2ef87b280b701040248011008a0f3c1e6803f00b6177c08287b30b36093c04584091191016e2cd80b30c6a24dc209808f00b615f403d405b822a0c32024c011008a0f3c1e6803f030e073c0a685e10bca17a405986330c6a18dc133901f0082012420993a1020e019c06b806902d64b7402d4069813204fa033c9370c6e18cc11180a9044e044c088816a8093004402283c70091018682281a502d5012601583dd0bc202cc3198fd0808b073c09988770b16012c01080a5009100fe027803f025e02d409986330c6e177c022814925ae07841898061080a3a8a022c03f025e18dc05a85df0c66011402180670406078418984071d45019e027803f025e010c1e0813300560f7405a85df0c6615fa030c13300560f7405a85df025e18cc2c24043816a177c0978633009e05f496b869f03c2161201fc04500220f1c1e783cd063e44bc10181e503c200fc31986350c6e043c08281510086104c0e481ac80b7019c947404380560f742c2403f808a004410181e1079a0f3c1e3805b007e4904021863f0c8613641d9404380220f3c02283c7079a145c01fc20303c20794795912f063e1d9411a814d007e038406f818300e60554021808d00be00ac79383dd07ea01847298f9b27c63b22021c63f0b0100fe10181e103ca00fc97e804308123a8a033ce9f08de0152021c63f257e00aa01fc0b30bc2080c0f081e3225e0534046805f00560f744b283f5007e035c0308f8700863e8201fc919007d017e2cd841c807f053411a8155007d016e00883cd008a44bc1e783c7046a053406680d101e6055472e8517007f140402f4011809e00fc02d80110aea04ca02dc05b0aea04ba01fc04f0aea04cc01f404f820204c406480b3021e013c0c9818900b63cac0bf859f021100be01792d100ce01a408080b3058a24da034d1a70429019e0c5819321f900be968873f020202cc3198637072a00ba02dc19303b5013e0808131019202cc023c10f002100ae793801100560534023805b1a6e31448878fbb1f7e273c21780e5009d016e008802b1e4e011c78d8f2b01e2108c027c14d1e5a3ca4009843910f24bcc2808edd1e46074475a821708f21e4478a40479e36010e008802b1e4e11cc54e804312823caa021c02b029a10f462882171e2a26f4792826b0a860f3c1e48de71f5e03b403889dd00b61d82015c0c902610046015804308a63cac0f68f2f0022024c0ae40118086114c79580111f1216bc0c04043805616240a6804700ce010c05b804f26ca3caa033c6d300d1013e2c480b7015a07a47958fad1f563e2407d86c308e611640ea8431032a05e2021c02b008e3e9400881e71e563cbc34980431d42019c98f4047a00e011c79580d10b3e0572015c02b007f00fc7958089024d00fe97c845302da100c2068067007e2a7402785751f7a396c7da837d1bc900ae08080b30c6a18cc092802b1e56034c0ec8afa824b0404059816d0d2205340848f2b221206fc0b686370c6601c4092840d04ce077c0fa8de3039a374a0efcf8b039a3eca092c12508a63caa0edc0f90d8a16240d441cd83aa13940e641cf829a01c20c0c0111f5d02260bf80b7077e02220bfc01103b2376a0b6c16d1bba07c47d2416d815a07d46ed4037829a3e8c01b817e81a73cac0ec8dd280fb01f494380d282bb02dc793406792a2019a030c06102f62f0a026c16d02b9007606b8181003a2a62024c1cf14350086024804c80070124010400180060002014c0490051018602480608227012408941198232000208ec11d0001053e0a780008237046c00041d580921d420e6c04923fd071e3ad80008387108400041b7a59a00020cfc049033d06d6024924e8357244400041a9809220220d3c8250001068e024865283430124482419380921d3a0c8c5cb0001063e02489008317012486a418980924f32041c0490105003e024800e830f01241164183809215120c0c04909fd05fe024895882f701245cb41779c3200020bac0490d8105ce0248f4a82e301245ee416980922e820b2c0492045058e0248ed682b7012461f4159809227120a9d2d5000105368078000828f01249294145809230820a0d249000104f68cd800082771a0c00041379dc6000209ac4b7000104ce312800082634004000412fa0220002094c61f0001048630e8000821f1994000410d8c360002082c61900010406308800081ff012451540fd8092298207ac049100d03be024880081d7012452c40e78092295a06ec0491689036e0248c2a81b301244b840d780920c8a06ac0491889034e0248b4e819f012462440c98ade0002061c049175d02fe02482988177012452f40b98092298a05ac623000102ce31080008163012456240a7809227e2050c0491481027e02488d6813b012416340978092205a04ac15327a100663038018812702e4068859e8123012452d4087800219944134081941e0c2c03fc049142501f6024926324b101e62cb809080ef050c286403f85e6))) (q (q (ReplayFast.packedGroup 6 0x1932008c6e11fca011c8178627001e17d4375862f0dc61c1406085a9065e033a002c00f008e000c0f9813b036e04042fc8013000a136c0a180110032006c3708fe50dca40bc00a4011800a004c0db85e3004a000a002c013021e003c023800303e604ec002801105ea042a008c1b70bf2006400e4005836e043c046810101460bf418f81bb26aa0044002401d821e006c3708fe5253a1b9200cc6270032006c37580c102e100660db810102d216740a2810f02ee028c0b8843d03fe05ea009c2010005003e023813b001601f400792fb00fe004c2d885ad24422ef2009d2fb0c4e3ffc2c585a511ce2cb2007c13b0099002e001820102760102001c0470c4e000c009800f0be206342ae858b0032002c507860716b1002e009800f0006011c2f8818d0aba162c00c862707f602943cb800b057a193200cc0ff0172181c0a080bb00761e52007c0fd008e004c001862725f61efc97d80470c4e28e45108a8f140e00648c6812b13ba003c4bf4013808e00b400e80030026011c0758627031a15742c5817501fe02e415281c7028238ac05d80d9127247d4827811f003e22ec029401d8006011c18581fd020206dc02540138102011a001c013000606dc08080471432283c03f8a231c8e1e5c3a58a211cb24e1401a8075142d004e00181b70202011c2fa801d002600a4016851b0b16189c38f81ae805b03f41858a38805328ec18580b8803b00740118003036e0404087813b005200cc05180d700aa00b47558fdd006201d49c38004805b04ac23781b28053000c00e84d90bea06dc2fc810f008e328c4ad401d800606dc080804713ba00740a98177005210f490e856a803b277409d85f50bf20404023862700aa19d4317871f177a412c3cb800b257606f40ac4003803a010c15285f5005a011c30380030276189c02280a50a261e1437890ad0b3201243ca82c1007e00dc2ea937b04360b6405040498602015c0c74045805a000c00789dc8087010c016813b006e0122021c02d000604ec180805700f900b6023801d017e00b4313804306160112021c1630162067c7ab402d994617d400e80470a2602948258163232900760238627003a02fc4dd8f570346162c9be8a0e803b011c00589b10006189c17e800f0b3201ac3b39145050e026c00e802d01fd007600e8a1e8007010c09d8047146e25f45468a1f0256189c8fa858b0005010e02a8043008e013c028896d014a016e2c5887680a3011c02180d9009f013c2418090809f04ac24191891465010e021819f050e04ec4f9809b0099010e97d80470c4e4984021804f0342058c05e91e10b162b32021c13b008e189c06e8b0100863ffa027c13b0106013603e804981ae3cda023c13b00e1011697d8c7300fd010e9358b6880771394048400d83ae003200ac4e71539002e005859d147603fc3238015137602fc10080d7031e27d41458f50802b040400a81ea805b00ec514400b8b3a189c0058bd901862cb496389bb15b62f242c786a1135a0bdc02886eb23c600b2005c047020201142ad818d0252002c02140478b3a28ea022ca0f0b16189c02289bb26f9011632380408087167451d85230235005608080c9002a0e0a020d1a70b320bd41158b5f012e250a01fc47d012100de04d8b5f0d6e08ac0da85e71231004604f80108063059c008402f82420042015c10d0021009e0ce814a804b39a4352822b225e072c8d74023813a004200fc63527d900762208b22802f4cfc5074013830a0242008c011002e04cc00e92fb00261134581855b087a073c31391450046013c00e843d0026073c313859d003e3604780858f1635005e02780168047004c05f401f94120a2c05c401d802600740808131019202cc05f8046803b073c00980170266156c043802909ea189c071801d003e282490f8a3a803f328c97d8456803b043c26f84e700ed005e00981cf25f600a443b804b0b164e8a009c017002605340c78f22802f004c00b904505ea0312009c017208a004c0a68183028e480c85780d7015640d200bc04d0027013c017814d002e062c0c980f9036a1f1c009801d0046007c7c785e3055a02cc96b81a88047004c00b80f90022064c02780c7078e052409780430351007e78a814d031e3b2496080231f390076009801701f2064c0c5814d036a058482281550362313400f81731e45004e00b80f90022064c0c587c7029a06d40b2804f005e073c020825504ae004c015801d02c2045c82281551d3e0bbc0138391004a0f3c1e6928f08de2a340ad8f32804b073c0a6812f137a18d454e8169227600c200ec011002e03e480f80410316064c0b2825504ae004c015814d036a1f1c0178f15046a00dc05a83c7004a0f3c9d08f2b02d604fc00f801c804b004400b8037016a0f1c0a680f9203e01040c5819302ca095412b8013005606d43e3802f1e2a08d488682a91e560184177801d803a141c0124037802e062c0c980f90f8e019a015c137127602ba009c14d0026074c08781a70286447200bc011002e01d400b810f002201141e7803f0056065428b402b821e03cc0209241015d005e0088045079e3cac1e683c7029a012401b802b1e4e0f7402e901f01e60104057806100be005c42c819d0381005e1ee81b9002e07ec1f9805a80bf0044022805d203e010401b80f3015e01841e3802b07ba05844b3863f0c6a) (ReplayFast.packedGroup 5 0x7cc07e858b1c56002c5de8003000a07cc03880fd00160364075802f0b3a02e400a80a3019200dc0a5815f06ca3cf401c80d708a63f0a005c00b01b1002600180050046002403881f30ab6003c51d859d23021c240ba89f5147228c403886270ab60a3c0418a2e801f000c0028023001228c4038862725f607cc0648a391376162c01a89c112da4254005c30100ae05d2004c07102ae0a94303830b066220e48c0905d0e0a1c1c38180590dc61bc47f287d11ce2458401e81c502061684006846700110016007800500e2002c04a800f000a01c4005830b0c4e000c2ad8a1914423bc4008400b80fe03ac00280710c4e003c152800b003238aa005c00500e2189c007800b046a03bc0758003005e156c00d801501fa0d9485082c3010a1d8c3a980b90dd603248b38039025a16dc20081970b421b6a002c00f000600bc009807f000a036400d8017000202ec03f8239014206ac07380f50ab6002c07e90a10ec603da00dc07f0c5a163400a800a800b004c00280198b1603f2002c07f0332001400bc5c9029e03f2009c001001e000c0098017143e006400d80050b92053c556401b8b162ab200cc001143e06444aa8018802f004c97d800f000600bc00b81910036007c00e816f0192288c510858b03364eac31480631421007e3a3870d06620c0418181391421007628484df0279006e0098017001e000c15291950dd21d0c00d802f005649fc8ce850880374654825819100aa006c2c585b30f1225fa00dc19125f600bc11c800526121724036814f0196293200bc0030ab6005c0b784410192285c5418a8113ba125200bc01700aa004c00780030036120c53d401b8b1a006c2c692fb0ab61dac0e1828700de429463c8d4e80374bec00d93ab1421006e11c80050b92053c52640178026003c00180170026003c0018a1713ba006200bd2fb005e156c2c680191432005c33a87450586288200cd1bf005e005e31480268027000497d80bf00264e04502401382320a2c1008d56801f004c007401581b2028c07340138c4e17240388a0f029e28e2007c00f141d00468148a23019200d2007c0030ab62ff451c400b8bea029c9ae9194800b01542fa862f0f4a1bac8ca80168007002c00785f5008e000c0f98627000a18bc11c86eb232a28a2002c019000a003c023800303e6162c2c68bb100261b8400880951fca036c06a92a700c9004e2c5801300320054007806b0186128c5cf401982ea011a00ac04702ea000c100800303e6003c00d8011008e189c2fa86eb0c5e03043708fe50276035c00a864d0b4a16a47c98247262d00562e3860724fe030a008c6e11fca011c817801109da)) (q (ReplayFast.packedGroup 3 0x402d92fb0012003c003800100160004002938103ee21da005ce330009001e02a800503e6000c0178011000e01bc00640078016000c00281f3002200040178013000e0bf40518a2f148a16646fa40078f0a25bc4bf897d0a3203244c0800712f1004e00281f300dd002e00281f30022004c0fc8365056e0acc091806f000600bc005800d8c5218ac013896e80170004001855b06ca0014017802b0e3e04741478b530dde0a242e1851d0016096c00684b1057d002e51b800b1475004e00088768023000409a830122a2012a007c00900020082005c0c90a31002697d80050012058c03880ff0c0e0a940758627000a) (ReplayFast.packedGroup 2 0x281f3000e00044f9800300e22884507807f25f6162c9d5806f1421000e0038a191442000c00580c90011002e51180810b3a180c2c592fb177900264a88a1a8003001c03f92fb0b1e067c00080711006283a000ca190002077450f40078012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25154 : (runProg 6 (evenMask 217) (s25154,get4 s25154 0) p25154).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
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
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h20 h28 h30 h44 h46 h56 h64 h80 h84 h90 h91 h106 h107 h114 h117 h119 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u108 := (R u44 Z2242 44)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25154 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4137 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z5064 u20 20) u84 84) u107 107),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1950 u46 46),Z5541,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z3022 57),Z6911,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z194,(R Z4319 u91 91),Z194,Z194⟩,⟨(R u71 Z1167 71),(R (R (R Z5142 u20 20) u84 84) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2215,Z5691,Z2215,Z2215⟩,⟨Z3352,(R (R Z7038 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z387,Z4648,Z387,Z387⟩,⟨Z1553,Z5261,Z1553,Z1553⟩,⟨(R Z2452 u107 107),Z6002,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3613,(R Z7356 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z629,(R (R Z4916 u20 20) u84 84),Z629,Z629⟩,⟨Z1789,(R Z5390 u90 90),Z1789,Z1789⟩,⟨(R (R (R u117 Z2767 117) u119 119) u125 125),(R Z6493 u28 28),(R (R (R u117 Z2767 117) u119 119) u125 125),(R (R (R u117 Z2767 117) u119 119) u125 125)⟩,⟨Z3866,Z7654,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4162 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1049 u53 53),(R (R (R (R Z5082 u20 20) u84 84) u90 90) u114 114),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1981 7),Z5580,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3120 u108 108),(R (R Z6932 u16 16) u80 80),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z288,(R Z4387 u107 107),Z288,Z288⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5164 u20 20) u84 84) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u44 Z2258 44),Z5752,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3427,(R Z7130 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z446,(R (R Z4754 u20 20) u84 84),Z446,Z446⟩,⟨(R Z1600 u91 91),(R (R Z5314 u90 90) u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u57 Z2522 57),(R Z6130 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3674,(R (R (R Z7443 u16 16) u80 80) u119 119),Z3674,Z3674⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4954 u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1825,(R Z5426 u91 91),Z1825,Z1825⟩,⟨(R u56 Z2834 56),Z6622,(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3976,(R Z7738 u28 28),Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4191 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1100 u30 30),(R (R Z5102 u20 20) u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u56 Z2044 56),(R Z5626 u114 114),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3208 126),Z6969,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4524,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1364 u28 28),(R (R Z5193 u90 90) u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2332,(R (R Z5790 u107 107) u114 114),Z2332,Z2332⟩,⟨Z3505,Z7210,Z3505,Z3505⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R (R Z4789 u90 90) u106 106),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R Z1658 u80 80),(R Z5339 u90 90),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2630,(R (R (R Z6310 u16 16) u28 28) u80 80),Z2630,Z2630⟩,⟨Z3759,(R (R Z7474 u16 16) u80 80),Z3759,Z3759⟩⟩,⟨⟨(R u7 Z720 7),Z4978,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1848,(R Z5459 u91 91),Z1848,Z1848⟩,⟨(R u57 Z2938 57),Z6742,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z4055,(R (R Z7768 u28 28) u119 119),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4251,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1125,(R (R (R Z5121 u20 20) u84 84) u114 114),Z1125,Z1125⟩,⟨(R u57 Z2089 57),(R Z5664 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3293 126),Z7003,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4587 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1475,Z5227,Z1475,Z1475⟩,⟨Z2402,(R Z5842 u114 114),Z2402,Z2402⟩,⟨Z3563,(R (R Z7299 u16 16) u80 80),Z3563,Z3563⟩⟩,⟨⟨Z574,(R Z4869 u107 107),Z574,Z574⟩,⟨Z1724,(R (R Z5363 u90 90) u106 106),Z1724,Z1724⟩,⟨Z2669,Z6382,Z2669,Z2669⟩,⟨Z3826,Z7533,Z3826,Z3826⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5023 u107 107) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1899,Z5510,Z1899,Z1899⟩,⟨(R u121 Z2956 121),(R Z6843 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4142 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z938 u20 20),(R (R Z5068 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1959,(R (R Z5545 u106 106) u114 114),Z1959,Z1959⟩,⟨(R u57 Z3032 57),Z6918,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4336 u91 91) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u56 Z1191 56),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u44 Z2246 44),Z5707,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3359,Z7055,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z402 1),Z4671,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1559,(R Z5270 u106 106),Z1559,Z1559⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z6026 u119 119),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3617,Z7375,Z3617,Z3617⟩⟩,⟨⟨Z637,Z4929,Z637,Z637⟩,⟨(R Z1813 u107 107),(R Z5402 u90 90),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2772,Z6506,Z2772,Z2772⟩,⟨Z3875,(R Z7689 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4167 u20 20) u84 84) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z5088 u20 20) u84 84) u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1990 7),Z5600,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R (R Z6936 u16 16) u28 28) u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z292,Z4423,Z292,Z292⟩,⟨(R u57 Z1245 57),(R (R Z5170 u20 20) u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u44 Z2262 44),(R (R Z5760 u106 106) u107 107),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3446,Z7139,Z3446,Z3446⟩⟩,⟨⟨Z456,(R (R (R Z4759 u20 20) u84 84) u107 107),Z456,Z456⟩,⟨(R Z1604 u91 91),(R (R Z5319 u90 90) u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6174 u16 16) u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3689,(R (R (R Z7447 u16 16) u28 28) u80 80),Z3689,Z3689⟩⟩,⟨⟨Z686,(R Z4958 u91 91),Z686,Z686⟩,⟨(R u44 Z1829 44),(R (R Z5434 u91 91) u107 107),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u56 Z2882 56),(R Z6650 u119 119),(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨(R Z3988 u90 90),(R Z7743 u28 28),(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4203,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,(R (R Z5107 u20 20) u84 84),Z1105,Z1105⟩,⟨Z2058,(R Z5638 u114 114),Z2058,Z2058⟩,⟨Z3231,Z6976,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z318 71),(R Z4532 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5200 u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2342 u125 125),(R Z5801 u107 107),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3522,(R Z7248 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z515,(R (R Z4804 u91 91) u107 107),Z515,Z515⟩,⟨(R u65 Z1689 65),(R (R Z5343 u90 90) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2642,(R (R Z6325 u16 16) u80 80),Z2642,Z2642⟩,⟨Z3775,(R (R Z7481 u16 16) u80 80),Z3775,Z3775⟩⟩,⟨⟨(R u71 Z742 71),Z4991,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1856,(R (R (R Z5467 u91 91) u106 106) u114 114),Z1856,Z1856⟩,⟨(R u57 Z2942 57),(R (R Z6764 u16 16) u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z4063 u91 91),Z7801,(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4267 u90 90),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1132 7),(R (R Z5127 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),(R Z5670 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3306 126),Z7016,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4595 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1490,(R Z5241 u114 114),Z1490,Z1490⟩,⟨Z2415,(R Z5915 u28 28),Z2415,Z2415⟩,⟨Z3569,Z7308,Z3569,Z3569⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R (R Z4904 u20 20) u84 84),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1751,(R Z5372 u90 90),Z1751,Z1751⟩,⟨(R u56 Z2678 56),Z6406,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3830,Z7546,Z3830,Z3830⟩⟩,⟨⟨(R u65 Z851 65),Z5040,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1909 117),Z5514,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2963 121),Z6850,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4151 u20 20) u84 84) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5074 u20 20) u84 84) u90 90),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1969,(R (R Z5553 u107 107) u114 114),Z1969,Z1969⟩,⟨(R u121 Z3046 121),(R Z6922 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4344 u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1203 u20 20),(R (R (R Z5152 u20 20) u84 84) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u44 Z2250 44),(R (R Z5711 u106 106) u114 114),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3382,(R (R (R Z7072 u16 16) u28 28) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z422 65),Z4704,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1577,(R Z5278 u107 107),Z1577,Z1577⟩,⟨(R (R Z2503 u80 80) u108 108),Z6082,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3642,(R Z7396 u119 119),Z3642,Z3642⟩⟩,⟨⟨Z646,(R (R Z4937 u90 90) u91 91),Z646,Z646⟩,⟨(R Z1817 u107 107),(R Z5410 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 Z2789 62),(R Z6538 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3879,Z7699,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4172 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u117 Z1067 117),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2007 71),(R Z5609 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3200 126),(R (R Z6940 u16 16) u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z296,Z4439,Z296,Z296⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5176 u20 20) u84 84),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2313,(R (R Z5768 u106 106) u114 114),Z2313,Z2313⟩,⟨Z3455,(R (R Z7173 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨Z462,(R (R Z4763 u20 20) u84 84),Z462,Z462⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5326 u90 90) u91 91),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2585,(R (R Z6234 u16 16) u80 80),Z2585,Z2585⟩,⟨Z3729,(R (R Z7455 u16 16) u80 80),Z3729,Z3729⟩⟩,⟨⟨(R Z699 u80 80),(R Z4965 u91 91),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u44 Z1833 44),(R Z5438 u91 91),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u56 Z2891 56),(R Z6686 u119 119),(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨(R Z4012 u106 106),(R Z7749 u28 28),(R Z4012 u106 106),(R Z4012 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4219 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1112,(R (R Z5113 u20 20) u84 84),Z1112,Z1112⟩,⟨Z2074,(R Z5653 u106 106),Z2074,Z2074⟩,⟨Z3247,Z6989,Z3247,Z3247⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4556 u106 106) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1447,(R Z5208 u91 91),Z1447,Z1447⟩,⟨(R Z2347 u125 125),(R Z5816 u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3530,(R (R Z7256 u28 28) u119 119),Z3530,Z3530⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4839 u106 106),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R u65 Z1698 65),(R Z5352 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2661 u119 119),(R (R Z6337 u16 16) u80 80),(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3782,Z7513,Z3782,Z3782⟩⟩,⟨⟨(R u71 Z749 71),Z4995,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1865 u108 108),(R (R (R Z5475 u91 91) u107 107) u114 114),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u57 Z2946 57),(R (R Z6787 u16 16) u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4080,(R Z7817 u119 119),Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4279 u90 90) u107 107),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1141 7),(R (R Z5131 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2161 u46 46),(R Z5675 u107 107),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3321,Z7022,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z344 7),(R Z4619 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1498 u125 125),(R Z5248 u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2435,Z5966,Z2435,Z2435⟩,⟨Z3575,Z7332,Z3575,Z3575⟩⟩,⟨⟨Z599,(R (R Z4908 u20 20) u84 84),Z599,Z599⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R (R Z5376 u90 90) u106 106) u114 114),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6442,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3854,(R Z7594 u28 28),Z3854,Z3854⟩⟩,⟨⟨Z859,Z5056,Z859,Z859⟩,⟨Z1924,(R Z5522 u106 106),Z1924,Z1924⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6864,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R (R Z4126 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4155 u20 20) u84 84) u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z969 u91 91),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1974,(R Z5560 u114 114),Z1974,Z1974⟩,⟨Z3102,Z6926,Z3102,Z3102⟩⟩,⟨⟨Z268,Z4375,Z268,Z268⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5158 u20 20) u84 84) u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u44 Z2254 44),(R (R Z5719 u107 107) u114 114),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3390,(R (R Z7076 u16 16) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z430 65),(R Z4742 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1588,Z5296,Z1588,Z1588⟩,⟨Z2507,Z6103,Z2507,Z2507⟩,⟨Z3649,(R (R Z7428 u16 16) u80 80),Z3649,Z3649⟩⟩,⟨⟨Z652,(R (R Z4946 u90 90) u114 114),Z652,Z652⟩,⟨Z1821,(R (R Z5421 u91 91) u106 106),Z1821,Z1821⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R Z6566 u28 28) u119 119),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,⟨Z3883,Z7730,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4184 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1079,(R (R (R (R Z5096 u20 20) u84 84) u91 91) u114 114),Z1079,Z1079⟩,⟨(R u71 Z2018 71),(R Z5616 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3204 126),(R Z6961 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4515 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1312 u28 28),(R (R (R Z5182 u20 20) u84 84) u114 114),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2320 u46 46),(R (R Z5777 u106 106) u114 114),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3498,(R (R Z7197 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨(R Z488 u106 106),(R Z4774 u106 106),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1641,(R Z5332 u90 90),Z1641,Z1641⟩,⟨Z2619,Z6286,Z2619,Z2619⟩,⟨Z3738,(R (R (R Z7460 u16 16) u80 80) u119 119),Z3738,Z3738⟩⟩,⟨⟨Z703,Z4971,Z703,Z703⟩,⟨Z1837,(R (R Z5445 u91 91) u107 107),Z1837,Z1837⟩,⟨(R (R u56 Z2900 56) u64 64),Z6725,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨Z4024,(R Z7754 u28 28),Z4024,Z4024⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4228,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,(R (R (R Z5117 u20 20) u84 84) u106 106),Z1119,Z1119⟩,⟨(R Z2081 u120 120),(R Z5657 u114 114),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3260 u125 125),(R Z6996 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4564 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1469 u30 30),(R Z5214 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2388 126),(R Z5826 u114 114),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3545,(R (R Z7294 u16 16) u80 80),Z3545,Z3545⟩⟩,⟨⟨Z548,(R (R Z4859 u106 106) u107 107),Z548,Z548⟩,⟨(R u65 Z1704 65),(R Z5356 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2665 u119 119),(R Z6362 u28 28),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3787,(R Z7522 u28 28),Z3787,Z3787⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5012 u106 106) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1869 u108 108),(R (R Z5494 u91 91) u114 114),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u121 Z2951 121),(R Z6839 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4088 u107 107),Z7846,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨Z189,(R Z4288 u90 90),Z189,Z189⟩,⟨(R u7 Z1148 7),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z2198 44),Z5682,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3333,Z7034,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z366 71),(R Z4627 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 Z1541 126),Z5253,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2448 u107 107),Z5986,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3594,(R Z7342 u119 119),Z3594,Z3594⟩⟩,⟨⟨Z620,(R (R (R Z4912 u20 20) u84 84) u107 107),Z620,Z620⟩,⟨Z1771,(R (R Z5382 u90 90) u107 107),Z1771,Z1771⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6466,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3861,Z7630,Z3861,Z3861⟩⟩,⟨⟨Z884,(R (R Z5060 u20 20) u84 84),Z884,Z884⟩,⟨Z1937,Z5527,Z1937,Z1937⟩,⟨Z3018,Z6895,Z3018,Z3018⟩,(R (R (R Z4131 u20 20) u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4138 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5065 u20 20) u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1951,(R (R Z5542 u106 106) u107 107),Z1951,Z1951⟩,⟨(R u57 Z3029 57),Z6914,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4331 u91 91) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5143 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 Z2243 44),(R Z5693 u114 114),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3353,Z7041,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z389 1),(R Z4651 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1554,(R Z5262 u114 114),Z1554,Z1554⟩,⟨(R Z2453 u107 107),Z6010,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3614,(R Z7357 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z631,(R (R Z4919 u20 20) u84 84),Z631,Z631⟩,⟨Z1790,(R (R Z5391 u90 90) u114 114),Z1790,Z1790⟩,⟨(R (R (R u117 Z2769 117) u119 119) u125 125),(R Z6494 u28 28),(R (R (R u117 Z2769 117) u119 119) u125 125),(R (R (R u117 Z2769 117) u119 119) u125 125)⟩,⟨Z3868,Z7657,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4163 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1051,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1051,Z1051⟩,⟨(R u7 Z1984 7),Z5586,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3121 u108 108),(R (R Z6933 u16 16) u80 80),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z289,Z4391,Z289,Z289⟩,⟨Z1235,(R (R Z5165 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u44 Z2259 44),(R (R Z5754 u106 106) u107 107),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3428,(R Z7131 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z450,(R (R Z4756 u20 20) u84 84),Z450,Z450⟩,⟨(R Z1601 u91 91),(R (R Z5316 u90 90) u91 91),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6150,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3675,(R (R (R Z7444 u16 16) u28 28) u80 80),Z3675,Z3675⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4955 u91 91),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u44 Z1826 44),(R Z5430 u91 91),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2851 u53 53),(R Z6626 u119 119),(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨(R (R Z3978 u20 20) u84 84),(R (R Z7740 u28 28) u119 119),(R (R Z3978 u20 20) u84 84),(R (R Z3978 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4192 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1101 u30 30),(R (R Z5103 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u56 Z2046 56),Z5627,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u126 Z3209 126),(R Z6970 u119 119),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4527,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1365 u28 28),(R Z5194 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2334,(R Z5794 u107 107),Z2334,Z2334⟩,⟨Z3517,(R Z7238 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z493,(R (R Z4790 u90 90) u107 107),Z493,Z493⟩,⟨Z1659,(R Z5340 u90 90),Z1659,Z1659⟩,⟨Z2632,(R (R Z6314 u16 16) u80 80),Z2632,Z2632⟩,⟨Z3762,(R (R Z7476 u16 16) u80 80),Z3762,Z3762⟩⟩,⟨⟨(R u7 Z722 7),(R Z4985 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1850,(R Z5463 u91 91),Z1850,Z1850⟩,⟨(R u57 Z2939 57),(R (R Z6749 u16 16) u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4056,Z7771,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4255 u90 90) u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1126,(R (R Z5122 u20 20) u84 84),Z1126,Z1126⟩,⟨(R u57 Z2091 57),(R Z5665 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3294 126),Z7004,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4588 u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1484,Z5233,Z1484,Z1484⟩,⟨Z2404,Z5852,Z2404,Z2404⟩,⟨Z3564,(R (R Z7300 u16 16) u80 80),Z3564,Z3564⟩⟩,⟨⟨Z575,(R (R Z4870 u107 107) u114 114),Z575,Z575⟩,⟨Z1726,(R Z5366 u90 90),Z1726,Z1726⟩,⟨(R u56 Z2671 56),Z6394,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3827,Z7539,Z3827,Z3827⟩⟩,⟨⟨(R u65 Z845 65),(R Z5027 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1900 117),(R Z5511 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2957 121),(R Z6845 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4099 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4146 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z940 u20 20),(R (R Z5071 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1962,(R Z5549 u106 106),Z1962,Z1962⟩,⟨(R u57 Z3033 57),Z6919,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4339 u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u56 Z1197 56),(R (R (R Z5149 u20 20) u84 84) u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u44 Z2247 44),(R (R Z5708 u106 106) u107 107),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3373,(R (R Z7068 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z415 65),Z4672,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1560,(R (R Z5271 u106 106) u114 114),Z1560,Z1560⟩,⟨Z2482,Z6058,Z2482,Z2482⟩,⟨Z3618,Z7389,Z3618,Z3618⟩⟩,⟨⟨Z638,(R Z4931 u114 114),Z638,Z638⟩,⟨Z1814,(R (R Z5403 u90 90) u114 114),Z1814,Z1814⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6514,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3876,(R Z7690 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4168 u20 20) u84 84) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z5089 u20 20) u84 84) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1995 7),(R Z5602 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6937 u16 16) u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z293,Z4427,Z293,Z293⟩,⟨(R u57 Z1248 57),(R (R Z5171 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2267 44),(R (R Z5762 u106 106) u114 114),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3451,Z7143,Z3451,Z3451⟩⟩,⟨⟨Z459,(R (R Z4760 u20 20) u84 84),Z459,Z459⟩,⟨(R Z1605 u91 91),(R (R Z5320 u90 90) u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2576,Z6190,Z2576,Z2576⟩,⟨Z3713,(R (R (R Z7448 u16 16) u28 28) u80 80),Z3713,Z3713⟩⟩,⟨⟨Z687,(R Z4959 u91 91),Z687,Z687⟩,⟨Z1830,(R Z5435 u91 91),Z1830,Z1830⟩,⟨(R u56 Z2884 56),Z6654,(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨(R Z3992 u91 91),(R Z7745 u28 28),(R Z3992 u91 91),(R Z3992 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4211,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,(R (R Z5108 u20 20) u84 84),Z1107,Z1107⟩,⟨Z2061,(R Z5641 u114 114),Z2061,Z2061⟩,⟨(R Z3232 u64 64),Z6979,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4548,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5201 u90 90),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R Z2344 u125 125),(R (R Z5802 u107 107) u114 114),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3524,(R Z7251 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z519,(R Z4806 u91 91),Z519,Z519⟩,⟨(R u65 Z1692 65),(R Z5344 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2647,(R (R Z6327 u16 16) u80 80),Z2647,Z2647⟩,⟨Z3776,(R (R (R Z7482 u16 16) u80 80) u119 119),Z3776,Z3776⟩⟩,⟨⟨(R u71 Z745 71),(R Z4992 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1857,(R (R Z5468 u91 91) u106 106),Z1857,Z1857⟩,⟨(R u57 Z2943 57),(R (R (R Z6783 u16 16) u28 28) u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z4067,Z7806,Z4067,Z4067⟩⟩⟩,⟨⟨⟨Z163,(R Z4271 u90 90),Z163,Z163⟩,⟨(R u7 Z1135 7),(R (R (R Z5128 u20 20) u84 84) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),(R Z5671 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3315 u120 120),Z7019,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4596 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1495 u125 125),Z5242,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2429,Z5947,Z2429,Z2429⟩,⟨Z3570,Z7309,Z3570,Z3570⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R (R Z4905 u20 20) u84 84) u90 90),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R (R Z1759 u106 106) u114 114),(R (R (R Z5373 u90 90) u106 106) u107 107),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨Z2680,Z6418,Z2680,Z2680⟩,⟨Z3832,Z7547,Z3832,Z3832⟩⟩,⟨⟨(R u65 Z853 65),(R Z5042 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1911 117),(R Z5515 u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6856,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4152 u20 20) u84 84) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5075 u20 20) u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1971,(R Z5557 u107 107),Z1971,Z1971⟩,⟨(R u121 Z3055 121),Z6923,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z247,(R (R Z4347 u91 91) u114 114),Z247,Z247⟩,⟨Z1210,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1210,Z1210⟩,⟨(R u44 Z2251 44),(R Z5712 u106 106),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3384,(R (R Z7073 u16 16) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z424 65),Z4732,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1581,(R (R Z5279 u107 107) u114 114),Z1581,Z1581⟩,⟨(R Z2504 u80 80),Z6083,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3644,(R (R Z7405 u16 16) u80 80),Z3644,Z3644⟩⟩,⟨⟨Z647,(R Z4939 u90 90),Z647,Z647⟩,⟨Z1818,(R Z5417 u90 90),Z1818,Z1818⟩,⟨(R u62 Z2790 62),(R Z6542 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3880,Z7703,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4181 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1070,(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),Z1070,Z1070⟩,⟨(R u71 Z2010 71),(R Z5610 u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3201 126),(R (R Z6941 u16 16) u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z297,Z4443,Z297,Z297⟩,⟨Z1296,(R (R Z5177 u20 20) u84 84),Z1296,Z1296⟩,⟨(R Z2316 u46 46),(R Z5772 u106 106),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3456,(R Z7178 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z467,(R (R Z4766 u20 20) u84 84),Z467,Z467⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5327 u90 90),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2586,Z6245,Z2586,Z2586⟩,⟨Z3733,(R (R Z7456 u16 16) u80 80),Z3733,Z3733⟩⟩,⟨⟨(R Z700 u80 80),Z4966,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1834,(R Z5442 u91 91),Z1834,Z1834⟩,⟨(R u56 Z2894 56),Z6702,(R u56 Z2894 56),(R u56 Z2894 56)⟩,⟨(R Z4014 u107 107),(R Z7751 u28 28),(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4220 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R (R Z5114 u20 20) u84 84),Z1114,Z1114⟩,⟨(R Z2077 u120 120),(R Z5654 u107 107),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3256,(R Z6992 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z324 71),(R Z4559 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1459,(R Z5209 u91 91),Z1459,Z1459⟩,⟨(R u126 Z2377 126),(R Z5817 u114 114),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3531,Z7258,Z3531,Z3531⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4840 u107 107),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R u65 Z1700 65),(R (R Z5353 u90 90) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2662 u119 119),(R (R Z6342 u16 16) u80 80),(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3783,Z7514,Z3783,Z3783⟩⟩,⟨⟨(R u71 Z751 71),(R Z4996 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1866 u108 108),(R (R Z5480 u91 91) u107 107),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z2947 57),(R Z6829 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4083 u106 106),Z7825,(R Z4083 u106 106),(R Z4083 u106 106)⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4280 u90 90) u107 107),Z182,Z182⟩,⟨(R u7 Z1143 7),(R (R (R Z5132 u20 20) u84 84) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 Z2194 44),(R Z5678 u107 107),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3323,Z7024,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z361 71),(R Z4620 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1530 126),(R Z5249 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2437,(R (R Z5970 u16 16) u80 80),Z2437,Z2437⟩,⟨Z3589,Z7336,Z3589,Z3589⟩⟩,⟨⟨Z602,(R (R Z4909 u20 20) u84 84),Z602,Z602⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R Z5377 u90 90) u106 106),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6446 u119 119),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3858,(R Z7595 u28 28),Z3858,Z3858⟩⟩,⟨⟨Z864,(R (R (R Z5057 u20 20) u84 84) u90 90),Z864,Z864⟩,⟨Z1925,(R Z5523 u107 107),Z1925,Z1925⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6867,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4158 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z1023,Z1023⟩,⟨Z1975,Z5565,Z1975,Z1975⟩,⟨Z3106,Z6929,Z3106,Z3106⟩⟩,⟨⟨Z270,Z4379,Z270,Z270⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R (R Z5159 u20 20) u84 84) u107 107) u114 114),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u44 Z2255 44),(R Z5732 u114 114),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3413,(R (R Z7077 u16 16) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4751 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1589,(R Z5298 u114 114),Z1589,Z1589⟩,⟨(R u57 Z2509 57),(R (R Z6110 u16 16) u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3651,(R (R (R Z7434 u16 16) u28 28) u80 80),Z3651,Z3651⟩⟩,⟨⟨Z657,(R Z4950 u90 90),Z657,Z657⟩,⟨Z1822,(R (R Z5422 u91 91) u107 107),Z1822,Z1822⟩,⟨(R u126 Z2818 126),Z6594,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3884,(R Z7733 u28 28),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4186 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1082,(R (R (R Z5097 u20 20) u84 84) u91 91),Z1082,Z1082⟩,⟨(R u71 Z2021 71),(R Z5618 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3205 126),Z6964,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4516 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5185 u20 20) u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2321,(R (R Z5778 u106 106) u114 114),Z2321,Z2321⟩,⟨Z3500,(R (R Z7199 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4775 u107 107),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨Z1654,(R Z5333 u90 90),Z1654,Z1654⟩,⟨Z2620,(R (R Z6294 u16 16) u80 80),Z2620,Z2620⟩,⟨Z3739,(R (R Z7461 u16 16) u80 80),Z3739,Z3739⟩⟩,⟨⟨(R Z704 u80 80),Z4972,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u44 Z1838 44),(R (R Z5448 u91 91) u114 114),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R u56 Z2904 56) u64 64),Z6726,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,⟨Z4042,(R Z7756 u28 28),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4231 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1121,Z1121⟩,⟨(R Z2082 u120 120),Z5658,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3261 u119 119) u125 125),(R Z6999 u28 28),(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4567 u106 106) u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1470 u30 30),(R (R Z5216 u91 91) u114 114),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2390 126),(R Z5827 u114 114),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3546,(R (R Z7295 u16 16) u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u44 Z550 44),(R Z4861 u106 106),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1712,(R (R Z5357 u90 90) u114 114),Z1712,Z1712⟩,⟨Z2666,(R Z6363 u28 28),Z2666,Z2666⟩,⟨Z3789,(R Z7525 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u1 Z823 1),(R Z5013 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1870 u108 108),(R (R Z5497 u91 91) u114 114),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u121 Z2952 121),(R Z6840 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4091,(R Z7852 u119 119),Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4291 u90 90) u114 114),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1158 71),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2200,Z5685,Z2200,Z2200⟩,⟨Z3335,(R Z7035 u119 119),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z367 71),(R Z4628 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 Z1542 126),Z5256,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2449 u107 107),(R Z5990 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3595,Z7348,Z3595,Z3595⟩⟩,⟨⟨Z625,(R (R Z4913 u20 20) u84 84),Z625,Z625⟩,⟨Z1773,(R (R Z5385 u90 90) u107 107),Z1773,Z1773⟩,⟨(R u117 Z2755 117),Z6471,(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3862,(R Z7631 u119 119),Z3862,Z3862⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5061 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1945 u46 46),Z5530,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z3019 57),(R Z6907 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R (R Z4132 u20 20) u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4139 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5066 u20 20) u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1954,(R Z5543 u106 106),Z1954,Z1954⟩,⟨(R u57 Z3030 57),(R Z6916 u119 119),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4332 u91 91) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5146 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2244 44),(R Z5696 u114 114),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3355,Z7044,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z392 1),(R Z4652 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1557,(R (R Z5268 u106 106) u107 107),Z1557,Z1557⟩,⟨Z2454,Z6018,Z2454,Z2454⟩,⟨Z3615,(R Z7359 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z632,(R (R Z4920 u20 20) u84 84),Z632,Z632⟩,⟨Z1791,(R Z5396 u90 90),Z1791,Z1791⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6495 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨Z3873,Z7665,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4164 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1986 7),Z5590,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3123 u108 108),(R (R Z6934 u16 16) u80 80),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z290,(R Z4399 u114 114),Z290,Z290⟩,⟨(R u57 Z1239 57),(R (R (R Z5166 u20 20) u84 84) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 Z2260 44),(R (R (R Z5755 u106 106) u107 107) u114 114),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3441,(R Z7134 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z452,(R (R Z4757 u20 20) u84 84),Z452,Z452⟩,⟨(R Z1602 u91 91),(R (R (R Z5317 u90 90) u91 91) u106 106),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u121 Z2548 121),Z6162,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3677,(R (R (R Z7445 u16 16) u28 28) u80 80),Z3677,Z3677⟩⟩,⟨⟨Z683,(R (R Z4956 u91 91) u106 106),Z683,Z683⟩,⟨(R u44 Z1827 44),(R Z5432 u91 91),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u56 Z2879 56),Z6634,(R u56 Z2879 56),(R u56 Z2879 56)⟩,⟨(R (R Z3980 u20 20) u84 84),(R Z7741 u28 28),(R (R Z3980 u20 20) u84 84),(R (R Z3980 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4195 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1102 u30 30),(R (R Z5104 u20 20) u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u56 Z2047 56),(R Z5632 u114 114),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z6973,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4528,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1439,(R Z5195 u90 90),Z1439,Z1439⟩,⟨Z2336,(R (R Z5796 u107 107) u114 114),Z2336,Z2336⟩,⟨Z3519,Z7239,Z3519,Z3519⟩⟩,⟨⟨Z503,(R Z4802 u91 91),Z503,Z503⟩,⟨(R u1 Z1663 1),(R Z5341 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,(R (R Z6318 u16 16) u80 80),Z2634,Z2634⟩,⟨Z3763,(R (R Z7477 u16 16) u80 80),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z723 7),Z4986,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1851,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1851,Z1851⟩,⟨(R u57 Z2940 57),Z6756,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4059 u90 90),Z7779,(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨Z141,(R Z4259 u90 90),Z141,Z141⟩,⟨Z1127,(R (R Z5125 u20 20) u84 84),Z1127,Z1127⟩,⟨(R u57 Z2095 57),(R (R Z5666 u106 106) u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3302 126),Z7006,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z334,(R Z4591 u107 107),Z334,Z334⟩,⟨Z1485,Z5234,Z1485,Z1485⟩,⟨Z2407,(R Z5855 u114 114),Z2407,Z2407⟩,⟨Z3566,(R (R Z7301 u16 16) u80 80),Z3566,Z3566⟩⟩,⟨⟨Z580,(R Z4874 u107 107),Z580,Z580⟩,⟨Z1729,(R (R Z5367 u90 90) u114 114),Z1729,Z1729⟩,⟨(R u56 Z2672 56),(R Z6398 u119 119),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3828,Z7540,Z3828,Z3828⟩⟩,⟨⟨(R u65 Z847 65),(R Z5030 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u117 Z1903 117),(R Z5512 u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2961 121),(R Z6846 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4100 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4147 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z942 u20 20),(R (R Z5072 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1963,(R Z5550 u106 106),Z1963,Z1963⟩,⟨(R u57 Z3034 57),Z6920,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4340 u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u56 Z1198 56),(R (R (R Z5150 u20 20) u84 84) u106 106),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u44 Z2248 44),(R Z5709 u106 106),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3375,(R (R Z7069 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z418 65),(R Z4688 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1566,(R Z5272 u106 106),Z1566,Z1566⟩,⟨(R Z2501 u108 108),Z6074,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3619,Z7390,Z3619,Z3619⟩⟩,⟨⟨Z641,Z4932,Z641,Z641⟩,⟨(R Z1815 u107 107),(R (R Z5406 u90 90) u114 114),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6526,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3877,(R Z7695 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4170 u20 20) u84 84),Z35,Z35⟩,⟨(R u117 Z1062 117),(R (R (R Z5090 u20 20) u84 84) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1996 7),Z5607,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z3181 62),(R (R Z6938 u16 16) u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z294,(R Z4431 u106 106),Z294,Z294⟩,⟨(R u121 Z1279 121),(R (R (R Z5172 u20 20) u84 84) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,(R Z5763 u106 106),Z2295,Z2295⟩,⟨Z3452,Z7160,Z3452,Z3452⟩⟩,⟨⟨Z460,(R (R Z4761 u20 20) u84 84),Z460,Z460⟩,⟨Z1606,(R (R (R Z5321 u90 90) u91 91) u114 114),Z1606,Z1606⟩,⟨Z2581,Z6202,Z2581,Z2581⟩,⟨Z3715,(R (R (R Z7450 u16 16) u28 28) u80 80),Z3715,Z3715⟩⟩,⟨⟨Z695,(R (R Z4960 u91 91) u114 114),Z695,Z695⟩,⟨Z1831,(R Z5436 u91 91),Z1831,Z1831⟩,⟨(R u56 Z2885 56),(R Z6670 u119 119),(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3995,(R Z7746 u28 28),Z3995,Z3995⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4215 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,(R (R (R Z5109 u20 20) u84 84) u114 114),Z1108,Z1108⟩,⟨Z2067,(R Z5642 u114 114),Z2067,Z2067⟩,⟨(R Z3233 u64 64),(R Z6981 u119 119),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4551,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5202 u90 90) u114 114),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R Z2345 u125 125),(R (R Z5805 u107 107) u114 114),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3527,(R Z7252 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R Z540 u91 91),(R Z4808 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u65 Z1694 65),(R (R Z5346 u90 90) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2649,(R (R Z6329 u16 16) u80 80),Z2649,Z2649⟩,⟨Z3778,(R (R Z7486 u16 16) u80 80),Z3778,Z3778⟩⟩,⟨⟨(R u71 Z746 71),(R Z4993 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1860,(R (R Z5472 u91 91) u106 106),Z1860,Z1860⟩,⟨(R u57 Z2944 57),(R (R Z6785 u16 16) u80 80),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z4071,Z7810,Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4275 u90 90) u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1137 7),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5673 u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3317,Z7020,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4599 u107 107) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1496 u125 125),Z5246,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2430,Z5958,Z2430,Z2430⟩,⟨Z3572,Z7314,Z3572,Z3572⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R (R Z4906 u20 20) u84 84) u91 91),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R Z1760 u106 106),(R (R Z5374 u90 90) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u56 Z2683 56),Z6422,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3833,(R Z7588 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R u65 Z854 65),(R Z5045 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1914 117),Z5516,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2965,Z6858,Z2965,Z2965⟩,(R (R Z4122 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4153 u20 20) u84 84) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5076 u20 20) u84 84) u90 90),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1972,(R Z5558 u107 107),Z1972,Z1972⟩,⟨Z3071,Z6924,Z3071,Z3071⟩⟩,⟨⟨Z262,(R Z4367 u91 91),Z262,Z262⟩,⟨Z1222,(R (R (R Z5156 u20 20) u84 84) u106 106),Z1222,Z1222⟩,⟨(R u44 Z2252 44),(R Z5715 u106 106),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3385,(R (R Z7074 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4733 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1582,(R Z5280 u107 107),Z1582,Z1582⟩,⟨(R (R Z2505 u80 80) u108 108),Z6094,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3645,(R (R (R Z7413 u16 16) u28 28) u80 80),Z3645,Z3645⟩⟩,⟨⟨Z649,(R Z4940 u90 90),Z649,Z649⟩,⟨Z1819,(R Z5418 u91 91),Z1819,Z1819⟩,⟨(R u62 Z2792 62),(R Z6550 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3881,Z7705,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4182 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,(R (R (R Z5094 u20 20) u84 84) u91 91),Z1076,Z1076⟩,⟨(R u71 Z2012 71),(R (R Z5611 u106 106) u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3202 126),(R (R (R Z6945 u16 16) u80 80) u119 119),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z298,(R Z4447 u114 114),Z298,Z298⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5178 u20 20) u84 84) u114 114),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2318 u46 46),(R Z5773 u106 106),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3458,(R (R (R Z7192 u16 16) u28 28) u80 80),Z3458,Z3458⟩⟩,⟨⟨Z477,(R (R Z4767 u20 20) u84 84),Z477,Z477⟩,⟨Z1634,(R (R Z5330 u90 90) u106 106),Z1634,Z1634⟩,⟨Z2613,Z6247,Z2613,Z2613⟩,⟨Z3735,(R (R Z7458 u16 16) u80 80),Z3735,Z3735⟩⟩,⟨⟨(R Z701 u80 80),Z4967,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u44 Z1835 44),(R Z5443 u91 91),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u56 Z2897 56),(R Z6710 u119 119),(R u56 Z2897 56),(R u56 Z2897 56)⟩,⟨(R Z4016 u107 107),(R Z7752 u28 28),(R Z4016 u107 107),(R Z4016 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4223,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1116,(R (R Z5115 u20 20) u84 84),Z1116,Z1116⟩,⟨(R Z2079 u120 120),Z5655,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3258 u119 119) u125 125),(R Z6993 u28 28),(R (R Z3258 u119 119) u125 125),(R (R Z3258 u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4560 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1461,(R (R Z5212 u91 91) u106 106),Z1461,Z1461⟩,⟨(R u126 Z2382 126),Z5821,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3533,Z7262,Z3533,Z3533⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4842,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u65 Z1701 65),(R (R Z5354 u90 90) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2663,Z6358,Z2663,Z2663⟩,⟨Z3784,Z7517,Z3784,Z3784⟩⟩,⟨⟨Z811,Z4997,Z811,Z811⟩,⟨Z1867,(R Z5487 u91 91),Z1867,Z1867⟩,⟨(R u57 Z2948 57),Z6831,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4084 u106 106),Z7830,(R Z4084 u106 106),(R Z4084 u106 106)⟩⟩⟩,⟨⟨⟨Z185,(R Z4283 u90 90),Z185,Z185⟩,⟨(R u7 Z1145 7),(R (R Z5136 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 Z2196 44),(R Z5679 u107 107),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3325,(R Z7026 u119 119),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z363 71),Z4623,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 Z1535 126),Z5250,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2441,Z5974,Z2441,Z2441⟩,⟨Z3591,Z7337,Z3591,Z3591⟩⟩,⟨⟨Z609,(R (R Z4910 u20 20) u84 84),Z609,Z609⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R Z5380 u90 90) u106 106),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6450,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3859,(R (R Z7596 u28 28) u119 119),Z3859,Z3859⟩⟩,⟨⟨Z873,(R (R (R Z5058 u20 20) u84 84) u91 91),Z873,Z873⟩,⟨Z1928,Z5525,Z1928,Z1928⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6876,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R (R Z4128 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4159 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,(R (R (R Z5080 u20 20) u84 84) u90 90),Z1025,Z1025⟩,⟨Z1976,Z5571,Z1976,Z1976⟩,⟨Z3115,Z6930,Z3115,Z3115⟩⟩,⟨⟨Z285,(R Z4383 u106 106),Z285,Z285⟩,⟨(R Z1232 u120 120),(R (R (R Z5160 u20 20) u84 84) u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u44 Z2256 44),(R Z5738 u114 114),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3422,Z7089,Z3422,Z3422⟩⟩,⟨⟨Z436,(R (R (R Z4752 u20 20) u84 84) u90 90),Z436,Z436⟩,⟨Z1594,(R Z5301 u114 114),Z1594,Z1594⟩,⟨(R u57 Z2515 57),Z6118,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3671,(R (R Z7438 u16 16) u80 80),Z3671,Z3671⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4952 u91 91),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u44 Z1823 44),(R Z5424 u91 91),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u56 Z2830 56),Z6602,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3885,(R Z7734 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4187 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1088,(R (R (R Z5100 u20 20) u84 84) u91 91),Z1088,Z1088⟩,⟨Z2030,(R (R Z5619 u107 107) u114 114),Z2030,Z2030⟩,⟨(R u126 Z3206 126),Z6965,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4519 u107 107),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1358,(R (R Z5186 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2323,(R Z5781 u106 106),Z2323,Z2323⟩,⟨Z3501,Z7207,Z3501,Z3501⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4779,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1655 u80 80),(R (R Z5334 u90 90) u114 114),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2623,(R (R Z6298 u16 16) u80 80),Z2623,Z2623⟩,⟨Z3741,(R (R Z7462 u16 16) u80 80),Z3741,Z3741⟩⟩,⟨⟨(R u7 Z716 7),(R Z4973 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1845,(R Z5452 u91 91),Z1845,Z1845⟩,⟨(R u57 Z2936 57),(R (R Z6733 u16 16) u80 80),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R (R Z4051 u20 20) u84 84),(R Z7757 u28 28),(R (R Z4051 u20 20) u84 84),(R (R Z4051 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4247,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1123,(R (R Z5119 u20 20) u84 84),Z1123,Z1123⟩,⟨Z2083,Z5661,Z2083,Z2083⟩,⟨(R (R Z3263 u119 119) u125 125),Z7001,(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4568 u106 106) u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1471 u30 30),(R Z5221 u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2394 126),Z5837,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3547,(R (R (R Z7297 u16 16) u28 28) u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u44 Z555 44),(R (R Z4862 u106 106) u114 114),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1718,(R Z5358 u90 90),Z1718,Z1718⟩,⟨(R u56 Z2667 56),Z6370,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3823,(R Z7528 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u1 Z828 1),(R Z5021 u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1871,(R (R Z5498 u91 91) u114 114),Z1871,Z1871⟩,⟨(R u121 Z2953 121),(R Z6841 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4092⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4311 u90 90),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u71 Z1161 71),(R (R Z5140 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2202,(R Z5687 u114 114),Z2202,Z2202⟩,⟨Z3341,(R Z7036 u119 119),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z370 71),Z4644,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1546 126),(R Z5258 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2450 u107 107),Z5994,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3596,Z7350,Z3596,Z3596⟩⟩,⟨⟨Z626,(R (R Z4914 u20 20) u84 84),Z626,Z626⟩,⟨Z1787,(R (R Z5388 u90 90) u107 107),Z1787,Z1787⟩,⟨(R u117 Z2764 117),Z6486,(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3863,(R Z7649 u28 28),Z3863,Z3863⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5062 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1948 u46 46),Z5534,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z3020 57),Z6908,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4135 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4140 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R (R (R Z5067 u20 20) u84 84) u114 114),Z917,Z917⟩,⟨Z1957,(R Z5544 u106 106),Z1957,Z1957⟩,⟨(R u57 Z3031 57),(R (R Z6917 u16 16) u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4335 u91 91) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,(R (R Z5147 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u44 Z2245 44),Z5700,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3357,Z7047,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z398 1),Z4668,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1558,(R Z5269 u106 106),Z1558,Z1558⟩,⟨(R u44 Z2459 44),Z6022,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3616,Z7365,Z3616,Z3616⟩⟩,⟨⟨Z635,(R Z4922 u91 91),Z635,Z635⟩,⟨Z1797,(R Z5401 u90 90),Z1797,Z1797⟩,⟨(R (R (R u117 Z2771 117) u119 119) u125 125),Z6502,(R (R (R u117 Z2771 117) u119 119) u125 125),(R (R (R u117 Z2771 117) u119 119) u125 125)⟩,⟨Z3874,(R Z7688 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4166 u20 20) u84 84) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1054,(R (R (R Z5087 u20 20) u84 84) u90 90),Z1054,Z1054⟩,⟨(R u7 Z1987 7),(R Z5592 u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6935 u16 16) u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z291,Z4419,Z291,Z291⟩,⟨(R u57 Z1242 57),(R (R Z5167 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 Z2261 44),(R (R Z5759 u106 106) u107 107),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3445,(R (R Z7136 u28 28) u119 119),Z3445,Z3445⟩⟩,⟨⟨Z453,(R (R (R Z4758 u20 20) u84 84) u106 106),Z453,Z453⟩,⟨Z1603,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1603,Z1603⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6166 u119 119),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3679,(R (R (R Z7446 u16 16) u28 28) u80 80),Z3679,Z3679⟩⟩,⟨⟨Z684,(R (R Z4957 u91 91) u107 107),Z684,Z684⟩,⟨Z1828,(R (R Z5433 u91 91) u106 106),Z1828,Z1828⟩,⟨(R u56 Z2881 56),Z6646,(R u56 Z2881 56),(R u56 Z2881 56)⟩,⟨Z3983,(R Z7742 u28 28),Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4199,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1103,(R (R (R Z5105 u20 20) u84 84) u106 106),Z1103,Z1103⟩,⟨Z2052,Z5637,Z2052,Z2052⟩,⟨Z3211,Z6974,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z317 7),(R Z4531 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z5198 u90 90) u106 106),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2339,(R Z5800 u107 107),Z2339,Z2339⟩,⟨Z3521,(R Z7247 u119 119),Z3521,Z3521⟩⟩,⟨⟨Z514,(R (R Z4803 u91 91) u106 106),Z514,Z514⟩,⟨(R u1 Z1672 1),(R (R Z5342 u90 90) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2635,(R (R Z6322 u16 16) u80 80),Z2635,Z2635⟩,⟨Z3764,(R (R (R Z7478 u16 16) u80 80) u119 119),Z3764,Z3764⟩⟩,⟨⟨(R u7 Z725 7),Z4990,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1854,(R (R Z5465 u91 91) u106 106),Z1854,Z1854⟩,⟨(R u57 Z2941 57),Z6758,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4060 u90 90),Z7798,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨Z152,(R Z4263 u90 90),Z152,Z152⟩,⟨Z1128,(R (R Z5126 u20 20) u84 84),Z1128,Z1128⟩,⟨(R u57 Z2097 57),(R Z5667 u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3303 126),Z7010,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4592 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1487,Z5235,Z1487,Z1487⟩,⟨Z2413,(R Z5856 u114 114),Z2413,Z2413⟩,⟨Z3568,(R (R Z7302 u16 16) u80 80),Z3568,Z3568⟩⟩,⟨⟨Z586,Z4887,Z586,Z586⟩,⟨Z1739,(R Z5368 u90 90),Z1739,Z1739⟩,⟨(R u56 Z2677 56),Z6402,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3829,Z7541,Z3829,Z3829⟩⟩,⟨⟨(R u65 Z849 65),Z5035,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1905 117),Z5513,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2962 121),(R (R Z6847 u28 28) u119 119),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4150 u20 20) u84 84) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),Z943,Z943⟩,⟨Z1966,(R Z5552 u107 107),Z1966,Z1966⟩,⟨(R u121 Z3045 121),Z6921,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4343 u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u56 Z1202 56),(R (R (R (R Z5151 u20 20) u84 84) u106 106) u114 114),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u44 Z2249 44),(R Z5710 u106 106),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3378,(R (R Z7070 u16 16) u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z421 65),(R Z4691 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1571,(R Z5276 u106 106),Z1571,Z1571⟩,⟨(R (R Z2502 u80 80) u108 108),Z6079,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3620,(R Z7391 u119 119),Z3620,Z3620⟩⟩,⟨⟨Z644,Z4936,Z644,Z644⟩,⟨(R Z1816 u107 107),(R (R Z5407 u90 90) u114 114),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6530 u119 119),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3878,Z7698,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4171 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u117 Z1064 117),(R (R (R Z5091 u20 20) u84 84) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1997 7),(R (R Z5608 u106 106) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z6939 u16 16) u80 80),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z295,(R Z4435 u107 107),Z295,Z295⟩,⟨(R u121 Z1280 121),(R (R Z5173 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2310,(R Z5766 u106 106),Z2310,Z2310⟩,⟨Z3454,(R Z7162 u119 119),Z3454,Z3454⟩⟩,⟨⟨Z461,(R (R (R Z4762 u20 20) u84 84) u114 114),Z461,Z461⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5325 u90 90) u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2582,Z6226,Z2582,Z2582⟩,⟨Z3716,(R (R (R Z7451 u16 16) u28 28) u80 80),Z3716,Z3716⟩⟩,⟨⟨Z696,(R Z4961 u91 91),Z696,Z696⟩,⟨(R u44 Z1832 44),(R (R Z5437 u91 91) u114 114),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u56 Z2888 56),Z6682,(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨Z3999,(R (R Z7747 u28 28) u119 119),Z3999,Z3999⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4216 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1110,(R (R Z5110 u20 20) u84 84),Z1110,Z1110⟩,⟨Z2071,Z5646,Z2071,Z2071⟩,⟨(R Z3234 u64 64),Z6987,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4555 u106 106) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5207 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2346 u125 125),(R (R Z5806 u107 107) u114 114),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3528,(R Z7254 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R Z541 u107 107),(R Z4812 u91 91),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u65 Z1695 65),(R Z5351 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2660 u119 119),(R (R Z6331 u16 16) u80 80),(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3780,(R Z7512 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u71 Z748 71),Z4994,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1863,(R (R Z5473 u91 91) u107 107),Z1863,Z1863⟩,⟨(R u57 Z2945 57),(R (R Z6786 u16 16) u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4079,Z7815,Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4276 u90 90) u106 106),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1139 7),(R (R Z5130 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u44 Z2151 44),(R (R Z5674 u107 107) u114 114),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3318,(R Z7021 u119 119),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4600 u107 107) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1497 u125 125),Z5247,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2431,Z5962,Z2431,Z2431⟩,⟨Z3574,Z7320,Z3574,Z3574⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z4907 u20 20) u84 84),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R Z1761 u114 114),(R (R Z5375 u90 90) u106 106),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2700,Z6430,Z2700,Z2700⟩,⟨Z3835,(R Z7590 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R u65 Z856 65),(R Z5046 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1919,Z5521,Z1919,Z1919⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6861,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4123 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R Z5077 u20 20) u84 84) u90 90),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1973,Z5559,Z1973,Z1973⟩,⟨(R (R Z3093 u28 28) u64 64),Z6925,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z267,Z4371,Z267,Z267⟩,⟨(R Z1229 u84 84),(R (R (R Z5157 u20 20) u84 84) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u44 Z2253 44),(R Z5718 u107 107),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3388,(R (R Z7075 u16 16) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z428 65),(R Z4741 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1583,(R Z5283 u107 107),Z1583,Z1583⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z6098 u119 119),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3647,(R (R Z7417 u16 16) u80 80),Z3647,Z3647⟩⟩,⟨⟨Z651,(R (R Z4943 u90 90) u107 107),Z651,Z651⟩,⟨(R u44 Z1820 44),(R Z5420 u91 91),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6562 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,⟨Z3882,(R Z7717 u119 119),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4183 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1077,(R (R (R Z5095 u20 20) u84 84) u91 91),Z1077,Z1077⟩,⟨(R u71 Z2016 71),(R Z5612 u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3203 126),Z6953,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4467,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5181 u20 20) u84 84) u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2319 u46 46),(R (R Z5774 u106 106) u114 114),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3491,(R (R Z7196 u16 16) u80 80),Z3491,Z3491⟩⟩,⟨⟨(R Z487 u90 90),Z4772,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1637,(R (R Z5331 u90 90) u107 107),Z1637,Z1637⟩,⟨Z2617,Z6271,Z2617,Z2617⟩,⟨Z3737,(R (R Z7459 u16 16) u80 80),Z3737,Z3737⟩⟩,⟨⟨(R Z702 u80 80),(R Z4970 u107 107),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u44 Z1836 44),(R (R Z5444 u91 91) u106 106),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R u56 Z2899 56) u64 64),(R (R Z6716 u16 16) u80 80),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,⟨Z4020,(R (R Z7753 u28 28) u119 119),Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4227,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,(R (R Z5116 u20 20) u84 84),Z1118,Z1118⟩,⟨(R Z2080 u120 120),Z5656,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3259 u119 119) u125 125),(R Z6995 u28 28),(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4563 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1464,(R (R Z5213 u91 91) u107 107),Z1464,Z1464⟩,⟨(R u126 Z2384 126),(R Z5823 u114 114),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3534,(R (R Z7293 u16 16) u80 80),Z3534,Z3534⟩⟩,⟨⟨Z546,(R Z4853 u114 114),Z546,Z546⟩,⟨(R u65 Z1703 65),(R Z5355 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2664 u119 119),Z6359,(R Z2664 u119 119),(R Z2664 u119 119)⟩,⟨Z3786,Z7520,Z3786,Z3786⟩⟩,⟨⟨(R u1 Z814 1),Z5000,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1868 u108 108),(R Z5493 u91 91),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u121 Z2949 121),Z6832,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4087 u107 107),(R Z7831 u119 119),(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4284 u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1146 7),(R (R Z5137 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2197 44),(R Z5681 u114 114),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3326,Z7028,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z364 71),Z4624,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u126 Z1536 126),(R Z5252 u114 114),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2443,Z5978,Z2443,Z2443⟩,⟨Z3593,Z7338,Z3593,Z3593⟩⟩,⟨⟨Z611,(R (R (R Z4911 u20 20) u84 84) u106 106),Z611,Z611⟩,⟨Z1768,(R (R Z5381 u90 90) u106 106),Z1768,Z1768⟩,⟨(R (R Z2716 u84 84) u114 114),Z6462,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3860,Z7615,Z3860,Z3860⟩⟩,⟨⟨Z882,(R (R Z5059 u20 20) u84 84),Z882,Z882⟩,⟨Z1931,(R Z5526 u114 114),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6886 u16 16) u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R (R Z4130 u20 20) u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4160 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1046 u53 53),(R (R (R Z5081 u20 20) u84 84) u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1977,(R Z5576 u114 114),Z1977,Z1977⟩,⟨(R Z3118 u108 108),(R Z6931 u119 119),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z287,(R Z4384 u106 106),Z287,Z287⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5163 u20 20) u84 84) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u44 Z2257 44),(R Z5741 u114 114),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3425,(R Z7128 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z440,(R (R (R Z4753 u20 20) u84 84) u91 91),Z440,Z440⟩,⟨Z1595,(R (R Z5313 u90 90) u91 91),Z1595,Z1595⟩,⟨(R u57 Z2521 57),Z6126,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3672,(R (R Z7439 u16 16) u80 80),Z3672,Z3672⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4953 u91 91),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1824,(R (R Z5425 u91 91) u114 114),Z1824,Z1824⟩,⟨(R u56 Z2831 56),Z6610,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3886,(R Z7735 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4188 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1098 u30 30),(R (R (R Z5101 u20 20) u84 84) u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u56 Z2042 56),(R Z5624 u107 107),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3207 126),Z6968,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4523,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1363 u28 28),(R (R Z5192 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2325,(R Z5788 u106 106),Z2325,Z2325⟩,⟨Z3503,Z7209,Z3503,Z3503⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4782,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1656 u80 80),(R Z5335 u90 90),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2629,(R (R Z6306 u16 16) u80 80),Z2629,Z2629⟩,⟨Z3756,(R (R Z7468 u16 16) u80 80),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z719 7),Z4977,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1847,(R (R Z5458 u91 91) u114 114),Z1847,Z1847⟩,⟨(R u57 Z2937 57),Z6739,(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨(R (R Z4052 u20 20) u84 84),(R (R Z7767 u28 28) u119 119),(R (R Z4052 u20 20) u84 84),(R (R Z4052 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4248,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1124,(R (R Z5120 u20 20) u84 84),Z1124,Z1124⟩,⟨(R u57 Z2086 57),(R (R Z5663 u106 106) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3291 126),Z7002,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4584 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1472 u30 30),Z5222,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2401,(R Z5841 u114 114),Z2401,Z2401⟩,⟨Z3550,(R (R Z7298 u16 16) u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u44 Z561 44),(R Z4866 u106 106),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1723,(R Z5361 u90 90),Z1723,Z1723⟩,⟨Z2668,Z6374,Z2668,Z2668⟩,⟨Z3824,(R (R Z7530 u28 28) u119 119),Z3824,Z3824⟩⟩,⟨⟨(R u65 Z840 65),(R Z5022 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1873,(R Z5502 u91 91),Z1873,Z1873⟩,⟨(R u121 Z2955 121),(R Z6842 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4095⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4315 u91 91),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1163 71),(R (R Z5141 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2207,Z5688,Z2207,Z2207⟩,⟨Z3351,Z7037,Z3351,Z3351⟩⟩,⟨⟨(R Z386 u80 80),Z4647,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1547 u90 90),(R Z5259 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2451,Z5998,Z2451,Z2451⟩,⟨Z3610,(R Z7354 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z628,(R (R (R Z4915 u20 20) u84 84) u114 114),Z628,Z628⟩,⟨Z1788,(R (R Z5389 u90 90) u107 107),Z1788,Z1788⟩,⟨(R (R (R u117 Z2766 117) u119 119) u125 125),(R Z6490 u119 119),(R (R (R u117 Z2766 117) u119 119) u125 125),(R (R (R u117 Z2766 117) u119 119) u125 125)⟩,⟨Z3864,(R Z7650 u28 28),Z3864,Z3864⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5063 u20 20) u84 84) u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1949 u46 46),Z5540,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z3021 57),Z6909,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4136 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25154 ok25154)
