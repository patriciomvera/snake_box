import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s38572 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 999903583229689918) (lf 57349)) (node (lf 123708011454621) (lf 85765396955164) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557171361) (lf 9150620988537844842550) (lf 106115557171361) (lf 106115557171361)) (node (lf 1062977070778040516) (lf 8781442889593360089100) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 79174032212100) (lf 3539321) (lf 79174032212100) (lf 79174032212100)) (node (lf 1333088032240467976) (lf 9150620974244193681436) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14564335813) (lf 125351439925334) (lf 14564335813) (lf 14564335813)) (node (lf 7449960527) (lf 7674566193072293806102) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731940489) (lf 9060565032) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 1117018059967332392) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 5903651732698609958920) (lf 7449862223) (lf 7449862223)) (node (lf 136904835801273) (lf 1044949473094664218) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12550643867) (lf 1035930175722176523) (lf 12550643867) (lf 12550643867)) (node (lf 34638576115755) (lf 1026922976333217844) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690001999) (lf 8191327221019652587528) (lf 53332690001999) (lf 53332690001999)) (node (lf 3473693) (lf 999900283352629284) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335429) (lf 3178833) (lf 127557308973136) (lf 1335429)) (node (lf 15235063971) (lf 774704904928591900) (lf 15235063971) (lf 15235063971)) (node (lf 5033746499) (lf 1116994970223034426) (lf 5033746499) (lf 5033746499)) (node (lf 135805726957799) (lf 6051207677487115059220) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 95118293082253) (lf 3539327) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 112155286732840) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 693631316280950796) (lf 1663051) (lf 1663051)) (node (lf 7449747505) (lf 7674593214670058078230) (lf 7449747505) (lf 7449747505))) (node (node (lf 10134659219) (lf 94565113888779) (lf 10134659219) (lf 10134659219)) (node (lf 105564995961004) (lf 819749695953223724) (lf 105564995961004) (lf 105564995961004)) (node (lf 53331750395921) (lf 6125057697579801018376) (lf 53331750395921) (lf 53331750395921)) (node (lf 210014103650366) (lf 828759099197227040) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 88521223397517) (lf 1035933474257109003) (lf 88521223397517) (lf 88521223397517)) (node (lf 855786745484361882) (lf 123151745466420) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332555800657) (lf 7305577262904345001996) (lf 53332555800657) (lf 53332555800657)) (node (lf 3408169) (lf 7305703377987562766374) (lf 3408169) (lf 3408169)))) (node (node (node (lf 2483101701) (lf 3391845) (lf 1071984267817238596) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 8486322014807327686684) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758931139) (lf 1026926274868330560) (lf 13758931139) (lf 13758931139)) (node (lf 9076870067985174806694) (lf 6493992585651732906004) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385035) (lf 1008892084880637959) (lf 385035) (lf 385035)) (node (lf 97318390243469) (lf 864793387331960872) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 5903588682303826657288) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023603) (lf 972878684648833046) (lf 2023603) (lf 2023603))) (node (node (lf 3691241495) (lf 126452897726516) (lf 3691241495) (lf 3691241495)) (node (lf 1387172460461703204) (lf 9150449846254446313516) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14497120404) (lf 8781397851398063046664) (lf 14497120404) (lf 14497120404)) (node (lf 3383707) (lf 1044939577892519968) (lf 3383707) (lf 3383707))) (node (node (lf 2214846487) (lf 123154362794070) (lf 2214846487) (lf 2214846487)) (node (lf 4228341791) (lf 7527109351664846848054) (lf 4228341791) (lf 4228341791)) (node (lf 141302345375905) (lf 8781325796003048243212) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244337) (lf 7969930279830390702118) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221666949) (lf 3375473) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952419553286) (lf 8412634117704157593628) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12027736546106338197510) (lf 112157300277324) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742821) (lf 972878684514615316) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695879) (lf 102258474024971) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 1008918473160097832) (lf 3154468903) (lf 3154468903)) (node (lf 130305886822541) (lf 8191020976244990836744) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986667575) (lf 8191327228716233981974) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214764553) (lf 1008906378532012043) (lf 2214764553) (lf 2214764553)) (node (lf 105015642841255) (lf 1026915280154820652) (lf 105015642841255) (lf 105015642841255)) (node (lf 1549304248956297302) (lf 127555697967112) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3326223) (lf 1044926384021225508) (lf 3326223) (lf 3326223))) (node (node (lf 12819095703) (lf 123152416636939) (lf 12819095703) (lf 12819095703)) (node (lf 860289795624386718) (lf 8412634131997808754742) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504007363) (lf 7453223273088327909388) (lf 15504007363) (lf 15504007363)) (node (lf 3473723) (lf 936849889374634032) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548869) (lf 3227975) (lf 999906881764573252) (lf 548869)) (node (lf 1008911880453079196) (lf 85767678656540) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197695649) (lf 8265006138411358617658) (lf 141300197695649) (lf 141300197695649)) (node (lf 1062977070777794724) (lf 8781532961585907662860) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 352267) (lf 3391869) (lf 352267) (lf 352267)) (node (lf 58827831877675) (lf 837764092583575592) (lf 58827831877675) (lf 58827831877675)) (node (lf 14564237449) (lf 136347495776342) (lf 14564237449) (lf 14564237449)) (node (lf 909391) (lf 8781370837496880168982) (lf 909391) (lf 909391))) (node (node (lf 10805715081) (lf 136348502523944) (lf 10805715081) (lf 10805715081)) (node (lf 4362477615) (lf 819749693805723692) (lf 4362477615) (lf 4362477615)) (node (lf 16040730831) (lf 7969687068957837836296) (lf 16040730831) (lf 16040730831)) (node (lf 1121531562716496056) (lf 7674584212968361459744) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6862900449933387776138) (lf 1116994971498381370) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1414164371814629402) (lf 105558888153140) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6376054863) (lf 8781650052977196253192) (lf 6376054863) (lf 6376054863)) (node (lf 3211553) (lf 8781532974780047196196) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335431) (lf 3359063) (lf 127558248497246) (lf 1335431)) (node (lf 12013887651) (lf 918820090991247388) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 9150593969139103825978) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 8191029990041315360788) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112710479093893) (lf 136348502523915) (lf 112710479093893) (lf 112710479093893)) (node (lf 11068532859376786292772) (lf 126450682724392) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13893214411) (lf 999887086058979360) (lf 13893214411) (lf 13893214411)) (node (lf 1657385143260282928) (lf 6494019608349008805910) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 12013723795) (lf 102258474123275) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 9150404810258172526636) (lf 1466419) (lf 1466419)) (node (lf 15101206735) (lf 7305649318299359805448) (lf 15101206735) (lf 15101206735)) (node (lf 141303889002688) (lf 1044931881311010848) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 103914386186381) (lf 1116998268757737483) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559213) (lf 136347495612468) (lf 12953559213) (lf 12953559213)) (node (lf 12986944728738600517712) (lf 8191020978444014092300) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195179) (lf 8781442903887011250214) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 3359079) (lf 8781623065464292442182) (lf 4630618117)) (node (lf 94569074278532) (lf 837755298369716252) (lf 94569074278532) (lf 94569074278532)) (node (lf 15369609413) (lf 8412724209487914467392) (lf 15369609413) (lf 15369609413)) (node (lf 16712016101) (lf 828753600833699860) (lf 16712016101) (lf 16712016101))) (node (node (lf 647199) (lf 85769020735495) (lf 647199) (lf 647199)) (node (lf 130303739076749) (lf 1026922976333217832) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 6493884492663606050824) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 958565) (lf 7305766419586253045782) (lf 958565) (lf 958565))) (node (node (lf 100615985488019) (lf 7113965579) (lf 100615985488019) (lf 100615985488019)) (node (lf 1499191) (lf 918828889097732140) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 828759097586614280) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293449) (lf 7969930276531855818784) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 126450683002891) (lf 4228112411) (lf 4228112411)) (node (lf 106115691405495) (lf 8486340043499488362550) (lf 106115691405495) (lf 106115691405495)) (node (lf 1153045214564843680) (lf 6493947545257412608012) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3391797) (lf 1044953871946547238) (lf 3391797) (lf 3391797)))) (node (node (node (lf 73735) (lf 3482023) (lf 73735) (lf 73735)) (node (lf 127005875298467) (lf 1026906483659030556) (lf 127005875298467) (lf 127005875298467)) (node (lf 15503777987) (lf 1008918473831350348) (lf 15503777987) (lf 15503777987)) (node (lf 893005) (lf 7674755343157132083220) (lf 893005) (lf 893005))) (node (node (lf 7600842271574581133446) (lf 112159246352424) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468967) (lf 1117004865827602472) (lf 7449468967) (lf 7449468967)) (node (lf 1062962225558880396) (lf 6051207670890045292552) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 136356019617974) (lf 8781650060673777647638) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1261056276323024916) (lf 1116992772206690358) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 9076653869361651925158) (lf 864791188308672564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950553) (lf 8191210127429340741640) (lf 16711950553) (lf 16711950553)) (node (lf 3277079) (lf 828759099465662500) (lf 3277079) (lf 3277079))) (node (node (lf 4362346527) (lf 1035953267681312868) (lf 4362346527) (lf 4362346527)) (node (lf 175926223028256) (lf 1008906378532274230) (lf 175926223028256) (lf 175926223028256)) (node (lf 55531981545509) (lf 828753600296828940) (lf 55531981545509) (lf 55531981545509)) (node (lf 3309887) (lf 1071957878195994672) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548875) (lf 3162443) (lf 972886383511928902) (lf 548875)) (node (lf 1335331) (lf 85769020833820) (lf 1335331) (lf 1335331)) (node (lf 9445602264933595545760) (lf 8265060181606887161914) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 61029808136231) (lf 7674755338759085572108) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1400971) (lf 3506557) (lf 1400971) (lf 1400971)) (node (lf 102816082665643) (lf 1008900880973791272) (lf 102816082665643) (lf 102816082665643)) (node (lf 15638077577) (lf 1035951066711900256) (lf 15638077577) (lf 15638077577)) (node (lf 7449960495) (lf 828752501456273430) (lf 7449960495) (lf 7449960495))) (node (node (lf 14027071633) (lf 94567060111404) (lf 14027071633) (lf 14027071633)) (node (lf 35737416572945) (lf 94563771777068) (lf 35737416572945) (lf 35737416572945)) (node (lf 14966972615) (lf 828750301493461000) (lf 14966972615) (lf 14966972615)) (node (lf 2105581) (lf 828753601639006240) (lf 2105581) (lf 2105581))) (node (node (lf 15944730714125) (lf 105558888153099) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276715) (lf 105560230330420) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101321375) (lf 5903624713299868942348) (lf 15101321375) (lf 15101321375)) (node (lf 3195173) (lf 8781587017975575740452) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597579) (lf 3318163) (lf 8191246185913173721150) (lf 1597579)) (node (lf 55528088969251) (lf 1035913683047710748) (lf 55528088969251) (lf 55528088969251)) (node (lf 1613893) (lf 1116994970223198266) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 6051252713483388846100) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7526974222789667537028) (lf 774704900767711243) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390292645) (lf 864791188308672552) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 999907976779907142) (lf 1679437) (lf 1679437)) (node (lf 958563) (lf 7305703369191469744150) (lf 958563) (lf 958563))) (node (node (lf 3556941843) (lf 9060401204) (lf 3556941843) (lf 3556941843)) (node (lf 3557187603) (lf 8412553061706957799468) (lf 3557187603) (lf 3557187603)) (node (lf 1008921229322190992) (lf 6272640657369000624136) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3227907) (lf 909828290536620064) (lf 3227907) (lf 3227907))) (node (node (lf 103914386137229) (lf 1026932871938015239) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738356244535) (lf 1117015860944044084) (lf 35738356244535) (lf 35738356244535)) (node (lf 12986944727638820388896) (lf 6051207673089068548108) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3375405) (lf 909828290939273254) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9463472261) (lf 3506535) (lf 8191327260602071187536) (lf 9463472261)) (node (lf 125355869642884) (lf 837755299711893532) (lf 125355869642884) (lf 125355869642884)) (node (lf 15369609413) (lf 8486529200181396406336) (lf 15369609413) (lf 15369609413)) (node (lf 61030076604459) (lf 6494019607249497178132) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302673) (lf 94567060045864) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488486540) (lf 918839882200645672) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323595) (lf 5534689829625983565832) (lf 130306155323595) (lf 130306155323595)) (node (lf 8121147495) (lf 7969876227838769135638) (lf 8121147495) (lf 8121147495))) (node (node (lf 100066162565254) (lf 136348770959412) (lf 100066162565254) (lf 100066162565254)) (node (lf 11437512780695877238806) (lf 1035922479141011500) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641372183) (lf 8191147077034557440008) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244301) (lf 8781623044573571514400) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 136348502523990) (lf 6375858207) (lf 6375858207)) (node (lf 106115691372703) (lf 864791189785149494) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181475939) (lf 7453178237092054122508) (lf 7181475939) (lf 7181475939)) (node (lf 3522869) (lf 7969786166841337839658) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122439) (lf 3473779) (lf 1122439) (lf 1122439)) (node (lf 1035927981061849222) (lf 8412724189696705167388) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564253893) (lf 9150611993433217990732) (lf 14564253893) (lf 14564253893)) (node (lf 7315497005) (lf 7453178242589612261398) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288473613) (lf 123151745089543) (lf 3288473613) (lf 3288473613)) (node (lf 12819243183) (lf 7114244136) (lf 12819243183) (lf 12819243183)) (node (lf 5436465223) (lf 828744803935240200) (lf 5436465223) (lf 5436465223)) (node (lf 1693419988264583256) (lf 828750302701420570) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 85231410240267290920763402) (lf 918836587893719098) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653868811560468630) (lf 1026920777309929524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14899822746) (lf 7969885227341442498568) (lf 14899822746) (lf 14899822746)) (node (lf 3195163) (lf 8191147092427720228900) (lf 3195163) (lf 3195163))) (node (node (lf 4362346513) (lf 1117018061242564708) (lf 4362346513) (lf 4362346513)) (node (lf 106115691421873) (lf 1116992771199778870) (lf 106115691421873) (lf 106115691421873)) (node (lf 13134604257418382180388) (lf 7453250294686092181516) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3408193) (lf 7969930285327948841008) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 999910180299456586) (lf 77978150488493595035746308)) (node (lf 6644129827) (lf 7084324429206577840156) (lf 6644129827) (lf 6644129827)) (node (lf 1597507) (lf 9150503897146556252218) (lf 1597507) (lf 1597507)) (node (lf 13208400242012120989734) (lf 8781559983183671934988) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 80999653353768227677749252) (lf 3408255) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837765199746654346) (lf 1116987273641295912) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1044949476048404616) (lf 9150621013826612281444) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16040706222) (lf 8781388851895389683734) (lf 16040706222) (lf 16040706222))) (node (node (lf 1543675923) (lf 1008900880973791243) (lf 1543675923) (lf 1543675923)) (node (lf 91880723694654925561987088) (lf 94565113954348) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1712209) (lf 7969714090555602108424) (lf 1712209) (lf 1712209)) (node (lf 7449862207) (lf 1044926383752790048) (lf 7449862207) (lf 7449862207))) (node (node (lf 10478164982626875818004) (lf 1026926274868150279) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 855787295844221098) (lf 1026932871938015284) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332690051105) (lf 6493920523659648335884) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227943) (lf 8781650068370359042084) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 1044953873557159998) (lf 7158066364012550996100)) (node (lf 55528894308389) (lf 7527091322972686172188) (lf 55528894308389) (lf 55528894308389)) (node (lf 1459221259480481796) (lf 8486421113790339317824) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9076870068535266394278) (lf 8191075026037589147668) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 139275) (lf 837755296490422283) (lf 139275) (lf 139275)) (node (lf 130303739125925) (lf 1026920777309929512) (lf 130303739125925) (lf 130303739125925)) (node (lf 51132458688581) (lf 1071978764957499486) (lf 51132458688581) (lf 51132458688581)) (node (lf 811059) (lf 8781442895090918227990) (lf 811059) (lf 811059))) (node (node (lf 10537312389) (lf 123151745187851) (lf 10537312389) (lf 10537312389)) (node (lf 12282388627) (lf 8265006130714777223212) (lf 12282388627) (lf 12282388627)) (node (lf 1769668) (lf 7674593206973476683784) (lf 1769668) (lf 1769668)) (node (lf 3449251) (lf 127555698163744) (lf 3449251) (lf 3449251))) (node (node (lf 846763051944411276) (lf 112157300195339) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592311) (lf 126450951569460) (lf 4362592311) (lf 4362592311)) (node (lf 141302345490641) (lf 7453160222693544607756) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506477) (lf 127555698212902) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10000375941) (lf 3457387) (lf 1044957173836922968) (lf 10000375941)) (node (lf 56628003282983) (lf 8265006121918684200988) (lf 56628003282983) (lf 56628003282983)) (node (lf 1630279) (lf 1116998268758081600) (lf 1630279) (lf 1630279)) (node (lf 13355938164705535279146) (lf 7969786154746709934100) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1433739) (lf 100059182333959) (lf 1433739) (lf 1433739)) (node (lf 3288719403) (lf 1035933474257109032) (lf 3288719403) (lf 3288719403)) (node (lf 130305886871693) (lf 6124985639985762959368) (lf 130305886871693) (lf 130305886871693)) (node (lf 974935) (lf 8781541974282720559126) (lf 974935) (lf 974935))) (node (node (lf 5972877333) (lf 864791188308672523) (lf 5972877333) (lf 5972877333)) (node (lf 105015777091735) (lf 8486511174787770613804) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769431) (lf 891813890416492552) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211535) (lf 7010510435711887654948) (lf 3211535) (lf 3211535))) (node (node (lf 14966595743) (lf 1026943869671735392) (lf 14966595743) (lf 14966595743)) (node (lf 864796144299327662) (lf 864791191127326774) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 7181459523) (lf 6051252709085342334988) (lf 7181459523) (lf 7181459523)) (node (lf 3522871) (lf 855785096081817648) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 8486529180390187106332) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638077639) (lf 1035951066443415638) (lf 15638077639) (lf 15638077639)) (node (lf 130307430383788) (lf 6493974572352735019030) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 5435957257) (lf 125353386082344) (lf 5435957257) (lf 5435957257)) (node (lf 16040452267) (lf 123152416636968) (lf 16040452267) (lf 16040452267)) (node (lf 6375989323) (lf 7969669054559328321544) (lf 6375989323) (lf 6375989323)) (node (lf 136905775456441) (lf 828759098794573850) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 102815008792731) (lf 1008908580172857402) (lf 102815008792731) (lf 102815008792731)) (node (lf 16644513974) (lf 864793387331960884) (lf 16644513974) (lf 16644513974)) (node (lf 6510321693) (lf 7969930263337716285448) (lf 6510321693) (lf 6510321693)) (node (lf 3326235) (lf 891813892295540772) (lf 3326235) (lf 3326235))) (node (node (lf 123705863954589) (lf 1117019160754192486) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691323553) (lf 9150593966940080570422) (lf 106115691323553) (lf 106115691323553)) (node (lf 130307766132933) (lf 828759097855049740) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522881) (lf 1044957171152568368) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 1071961177267748926) (lf 90117)) (node (lf 123708011454609) (lf 819740897712603164) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115557105825) (lf 1116992771199942710) (lf 106115557105825) (lf 106115557105825)) (node (lf 1062977070778040484) (lf 936849886958714892) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (node (lf 1333091880732491784) (lf 1116978477548781596) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 15638077637) (lf 1117018059967332438) (lf 15638077637) (lf 15638077637)) (node (lf 909415) (lf 7969714098252183502870) (lf 909415) (lf 909415))) (node (node (lf 10805715085) (lf 7113867275) (lf 10805715085) (lf 10805715085)) (node (lf 26941189365801) (lf 126450951569448) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027448523) (lf 6125012661583527231496) (lf 14027448523) (lf 14027448523)) (node (lf 1153058410315186392) (lf 6125057710773940551712) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 102815008776339) (lf 102261695397899) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638576050203) (lf 102261695397940) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338135) (lf 1044953869933281288) (lf 6510338135) (lf 6510338135)) (node (lf 3490077) (lf 127555698196516) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597573) (lf 3211601) (lf 999917876880851032) (lf 1597573)) (node (lf 11476983971) (lf 9150359765465805717532) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 8412724206189379584058) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777095) (lf 6124994653782087483412) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112710479126669) (lf 85770966892555) (lf 112710479126669) (lf 112710479126669)) (node (lf 24741897609229) (lf 5771788328) (lf 24741897609229) (lf 24741897609229)) (node (lf 12175202411205714526218) (lf 1071933684980760588) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7315529777) (lf 7969741119849947774998) (lf 7315529777) (lf 7315529777))) (node (node (lf 10403094675) (lf 1116987273641295883) (lf 10403094675) (lf 10403094675)) (node (lf 97318457409680) (lf 8412535047308448284716) (lf 97318457409680) (lf 97318457409680)) (node (lf 5436448785) (lf 6272631650169745866760) (lf 5436448785) (lf 5436448785)) (node (lf 17249018081) (lf 7305703374689027883040) (lf 17249018081) (lf 17249018081))) (node (node (lf 103914654638235) (lf 105560230330379) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953559227) (lf 125351037157428) (lf 12953559227) (lf 12953559227)) (node (lf 53332555800609) (lf 7453151215494289850380) (lf 53332555800609) (lf 53332555800609)) (node (lf 3457321) (lf 7674638259462424887334) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630585349) (lf 3424613) (lf 7969930297422576746566) (lf 4630585349)) (node (lf 88255274414894044026257412) (lf 819740901202378780) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125907840311491) (lf 1035933474257289280) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835916005) (lf 7969732111551181389844) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 647179) (lf 1026906483658555399) (lf 647179) (lf 647179)) (node (lf 130304007577765) (lf 918836583665713192) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132727140365) (lf 6051162634893771505672) (lf 51132727140365) (lf 51132727140365)) (node (lf 1859763) (lf 999900282413105174) (lf 1859763) (lf 1859763))) (node (node (lf 5838725143) (lf 126450682724363) (lf 5838725143) (lf 5838725143)) (node (lf 1387172460461703188) (lf 8265060173910305767468) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 48934106587207) (lf 6494019600652427411464) (lf 48934106587207) (lf 48934106587207)) (node (lf 3178761) (lf 7674737335355692335136) (lf 3178761) (lf 3178761))) (node (node (lf 4228128799) (lf 125353386082390) (lf 4228128799) (lf 4228128799)) (node (lf 4228309039) (lf 837769592020877366) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214564909264) (lf 6051225687487578062860) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3260721) (lf 1044949473899970598) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221798021) (lf 3408241) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 8486421093999130017820) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736550504854511622) (lf 1117004865827684428) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7315742797) (lf 999900282278887444) (lf 7315742797) (lf 7315742797))) (node (node (lf 1433759) (lf 105562176487464) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 1026932871938015272) (lf 4228243499) (lf 4228243499)) (node (lf 1062963875027697860) (lf 1044916486537379848) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16712130791) (lf 1044953870872805398) (lf 16712130791) (lf 16712130791))) (node (node (lf 5972959253) (lf 1035927978913873974) (lf 5972959253) (lf 5972959253)) (node (lf 105015642841239) (lf 9150611975841031946284) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843417) (lf 1071957875511640072) (lf 1843417) (lf 1843417)) (node (lf 3162391) (lf 828755800930730020) (lf 3162391) (lf 3162391))) (node (node (lf 14966579351) (lf 1117015861950873696) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 8486421108292781178934) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 7969732107153134878732) (lf 15504007331) (lf 15504007331)) (node (lf 3522875) (lf 972878686393663536) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286727) (lf 3260743) (lf 127556503666756) (lf 286727)) (node (lf 8265006124671624773776) (lf 1008892084880736284) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 141300197630113) (lf 8412580091001303466042) (lf 141300197630113) (lf 141300197630113)) (node (lf 1892455) (lf 7453376395475658784780) (lf 1892455) (lf 1892455))) (node (node (lf 614411) (lf 3416479) (lf 614411) (lf 614411)) (node (lf 90067113590792198824411146) (lf 864785690750451752) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15637979273) (lf 8486529217773582450784) (lf 15637979273) (lf 15637979273)) (node (lf 909359) (lf 6125057705276382412822) (lf 909359) (lf 909359))) (node (node (lf 11879456905) (lf 136347495235595) (lf 11879456905) (lf 11879456905)) (node (lf 35737416605737) (lf 837764092583641132) (lf 35737416605737) (lf 35737416605737)) (node (lf 13893198023) (lf 6051252706886319079432) (lf 13893198023) (lf 13893198023)) (node (lf 1153058409375531192) (lf 7969732118148251156512) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1286173) (lf 918839882200645639) (lf 1286173) (lf 1286173)) (node (lf 1414164371814563866) (lf 1008911876090232884) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6376054815) (lf 1071984263790706696) (lf 6376054815) (lf 6376054815)) (node (lf 3277089) (lf 8781541981979301953572) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597575) (lf 3178841) (lf 1071978769453793374) (lf 1597575)) (node (lf 15235113123) (lf 85767678754844) (lf 15235113123) (lf 15235113123)) (node (lf 15235342531) (lf 1026922976736215098) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 1044917586854330388) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552835717) (lf 85770966990876) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068532859376786292748) (lf 7113965608) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 13758980291) (lf 1071946879120293924) (lf 13758980291) (lf 13758980291)) (node (lf 202317522141232) (lf 7969759134248457289750) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 12013756563) (lf 105562176487476) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 7527109346167288709164) (lf 3691421747) (lf 3691421747)) (node (lf 15101206733) (lf 7674584199774221926408) (lf 15101206733) (lf 15101206733)) (node (lf 3162371) (lf 855785095008075808) (lf 3162371) (lf 3162371))) (node (node (lf 88521223348365) (lf 112159246434380) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559197) (lf 1026943867054456884) (lf 12953559197) (lf 12953559197)) (node (lf 12986944728738600517664) (lf 1044916486805815308) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244331) (lf 855785095410728998) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483200005) (lf 3408231) (lf 8781650087062056714310) (lf 2483200005)) (node (lf 125355869642914) (lf 8264979100320919928860) (lf 125355869642914) (lf 125355869642914)) (node (lf 1876165) (lf 8486511185782886891584) (lf 1876165) (lf 1876165)) (node (lf 136355080093924) (lf 7969741118750436147220) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 81605370723245044590002182) (lf 85769020735499) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 6936768500368374268044) (lf 1035930175722176552) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939107644646129676) (lf 7453115184498247565320) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958517) (lf 7969849206241004863510) (lf 958517) (lf 958517))) (node (node (lf 819742003734659206) (lf 9329000500) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638307581975) (lf 9150503889449974857772) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641470535) (lf 7305703361494888349704) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326217) (lf 1044949473497317408) (lf 3326217) (lf 3326217))) (node (node (lf 6375596059) (lf 126453166162006) (lf 6375596059) (lf 6375596059)) (node (lf 106115691405487) (lf 837769593363054646) (lf 106115691405487) (lf 106115691405487)) (node (lf 1153045214162190496) (lf 7010456379322219577356) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3424565) (lf 8781650069469870669862) (lf 3424565) (lf 3424565)))) (node (node (node (lf 188423) (lf 3539313) (lf 188423) (lf 188423)) (node (lf 127005875364007) (lf 1035913683047989276) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503843527) (lf 9150593979034708475980) (lf 15503843527) (lf 15503843527)) (node (lf 892973) (lf 1044953870738587668) (lf 892973) (lf 892973))) (node (node (lf 1187857) (lf 112155286634507) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 123151745466408) (lf 7449600047) (lf 7449600047)) (node (lf 1062963875027648652) (lf 6124994647185017716744) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2039929) (lf 1071984264730230806) (lf 2039929) (lf 2039929))) (node (node (lf 1261056275651919880) (lf 1116992771199516683) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 9076653869361651925142) (lf 918834384642424884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14966939803) (lf 1044939576281907208) (lf 14966939803) (lf 14966939803)) (node (lf 3408153) (lf 7305703376888051138596) (lf 3408153) (lf 3408153))) (node (node (lf 4362346525) (lf 1035953265466703883) (lf 4362346525) (lf 4362346525)) (node (lf 1441187619047604256) (lf 1026920777310191670) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13134604257418382426180) (lf 7453232280287582666764) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3326271) (lf 7969885249331675054128) (lf 3326271) (lf 3326271))))) (node (node (node (node (lf 286739) (lf 3195211) (lf 999907981276201030) (lf 286739)) (node (lf 2617548835) (lf 1116978477548240924) (lf 2617548835) (lf 2617548835)) (node (lf 9445602264933595480224) (lf 8412634134196832010298) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 65427854647335) (lf 7969903243938975268876) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1663115) (lf 3539325) (lf 1663115) (lf 1663115)) (node (lf 102815948431523) (lf 1026915279751708712) (lf 102815948431523) (lf 102815948431523)) (node (lf 15638143113) (lf 9150621011627589025888) (lf 15638143113) (lf 15638143113)) (node (lf 16040902862) (lf 7674584207470803320854) (lf 16040902862) (lf 16040902862))) (node (node (lf 14027202705) (lf 94561490010123) (lf 14027202705) (lf 14027202705)) (node (lf 4362477609) (lf 1008900880973856812) (lf 4362477609) (lf 4362477609)) (node (lf 16040714439) (lf 7010483398720960593928) (lf 16040714439) (lf 16040714439)) (node (lf 2105533) (lf 7674593220167616217120) (lf 2105533) (lf 2105533))) (node (node (lf 51129237069837) (lf 105562445103168) (lf 51129237069837) (lf 51129237069837)) (node (lf 105015911276699) (lf 1116998268757737524) (lf 105015911276699) (lf 105015911276699)) (node (lf 123160269275294) (lf 6051198665889813790732) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227941) (lf 8191327236412815376420) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335443) (lf 3342687) (lf 1044943977952362558) (lf 1335443)) (node (lf 55528894275619) (lf 85769020932124) (lf 55528894275619) (lf 55528894275619)) (node (lf 55530505150531) (lf 918839882871832640) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407143297191) (lf 6125039689778361270292) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7527046280383705464964) (lf 774704907143184412) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 918834384642424872) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921925) (lf 999910175803162698) (lf 44535388921925) (lf 44535388921925)) (node (lf 974947) (lf 7674638250666331865110) (lf 974947) (lf 974947))) (node (node (lf 3557007381) (lf 5771788299) (lf 3557007381) (lf 3557007381)) (node (lf 3959873587) (lf 837764095804915756) (lf 3959873587) (lf 3959873587)) (node (lf 5839151171) (lf 6494001586253917896712) (lf 5839151171) (lf 5839151171)) (node (lf 3252619) (lf 936849888300892192) (lf 3252619) (lf 3252619))) (node (node (lf 720662262378037388) (lf 1026932874287022156) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356244527) (lf 1035953265466703924) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025179345) (lf 6272568601973985820684) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391789) (lf 936849888703545382) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000343173) (lf 3359083) (lf 1044953874765119568) (lf 10000343173)) (node (lf 1368103) (lf 9150422815860589019164) (lf 1368103) (lf 1368103)) (node (lf 13758931077) (lf 1026926275271098432) (lf 13758931077) (lf 13758931077)) (node (lf 58830516477995) (lf 7453250299084138692628) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1433745) (lf 94560953106443) (lf 1433745) (lf 1433745)) (node (lf 8707709974640019669132) (lf 105558888153128) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082829) (lf 5682263782215928414216) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147479) (lf 8191237156723686408214) (lf 8121147479) (lf 8121147479))) (node (node (lf 819742003734659206) (lf 837769595309211702) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091763) (lf 94565114232876) (lf 105015777091763) (lf 105015777091763)) (node (lf 103367511432038939215151174) (lf 1044931879700398088) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260685) (lf 1044957170078826528) (lf 3260685) (lf 3260685))) (node (node (lf 10805829787) (lf 136347495612427) (lf 10805829787) (lf 10805829787)) (node (lf 105015911309487) (lf 8265006136212335362102) (lf 105015911309487) (lf 105015911309487)) (node (lf 6778806339) (lf 8191048000041778364428) (lf 6778806339) (lf 6778806339)) (node (lf 3359031) (lf 1044931881982099498) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (node (lf 1035927981531652230) (lf 8486511165991677591580) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15637995717) (lf 9150621000632472748108) (lf 15637995717) (lf 15637995717)) (node (lf 15906676941) (lf 7969687076654419230742) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957261) (lf 123154362794024) (lf 5435957261) (lf 5435957261)) (node (lf 16040468655) (lf 136347495612456) (lf 16040468655) (lf 16040468655)) (node (lf 6376005711) (lf 7010438362724686807048) (lf 6376005711) (lf 6376005711)) (node (lf 206716307144792) (lf 828753601236353050) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10404098780955983101962) (lf 102263641784378) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 136902151184567) (lf 1035927976698888244) (lf 136902151184567) (lf 136902151184567)) (node (lf 1654938) (lf 8191246156226359771144) (lf 1654938) (lf 1654938)) (node (lf 3244315) (lf 1044931881579446308) (lf 3244315) (lf 3244315))) (node (node (lf 6510092321) (lf 126450951569419) (lf 6510092321) (lf 6510092321)) (node (lf 106115691389105) (lf 8412724203990356328502) (lf 106115691389105) (lf 106115691389105)) (node (lf 130307766132963) (lf 7969759128750899150860) (lf 130307766132963) (lf 130307766132963)) (node (lf 3440961) (lf 1044949474571059248) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 1071967774337515594) (lf 1106053)) (node (lf 11208532131) (lf 7527046286976412385308) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 1008908577555529786) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777123) (lf 8781650055176219508748) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 81000833945388945089052676) (lf 3441023) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 837765199679471754) (lf 100059182432296) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1044953874094915720) (lf 1117018059967381604) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 131407076245678) (lf 6494001593950499291158) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1812111379) (lf 1008900883859898412) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783085) (lf 1116987273641361452) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465229) (lf 8191075019440519381000) (lf 5436465229) (lf 5436465229)) (node (lf 210014640652382) (lf 828755800662294560) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10478164982626875817996) (lf 1026926277217255488) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 855787295844221082) (lf 1035940071326974004) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690018385) (lf 828743704692031500) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260711) (lf 1071984265669754916) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 3490145) (lf 1071984267414585406) (lf 1089541)) (node (lf 55528894341157) (lf 819740899860201500) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758931139) (lf 918839884214009920) (lf 13758931139) (lf 13758931139)) (node (lf 8781695141208057757862) (lf 1044923084412551188) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 253969) (lf 864776894657298443) (lf 253969) (lf 253969)) (node (lf 103915460059277) (lf 1035927976698888232) (lf 103915460059277) (lf 103915460059277)) (node (lf 42336231399437) (lf 130857453920366) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 855785094336987158) (lf 679987) (lf 679987))) (node (node (lf 85771907383428) (lf 123154631229492) (lf 85771907383428) (lf 85771907383428)) (node (lf 12550824099) (lf 8412580083304722071596) (lf 12550824099) (lf 12550824099)) (node (lf 1769620) (lf 7969741112153366380552) (lf 1769620) (lf 1769620)) (node (lf 3482023) (lf 1071957877122252832) (lf 3482023) (lf 3482023))) (node (node (lf 846764701413179532) (lf 1117004865827602439) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4362592303) (lf 1117019159478976564) (lf 4362592303) (lf 4362592303)) (node (lf 123710025113761) (lf 7969669056758351577100) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522861) (lf 1071957877524906022) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074117765) (lf 3506539) (lf 1071984269159415896) (lf 11074117765)) (node (lf 56628540153895) (lf 8412580074508629049372) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630687883331) (lf 1008918473160179788) (lf 56630687883331) (lf 56630687883331)) (node (lf 13355929156955920744490) (lf 1044931880505704468) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1695883) (lf 100064618266664) (lf 1695883) (lf 1695883)) (node (lf 3288719399) (lf 105560230330408) (lf 3288719399) (lf 3288719399)) (node (lf 130306155323589) (lf 6493920521460625080328) (lf 130306155323589) (lf 130306155323589)) (node (lf 974903) (lf 7969903249436533407766) (lf 974903) (lf 974903))) (node (node (lf 2214780937) (lf 918834384642424843) (lf 2214780937) (lf 2214780937)) (node (lf 135802505339063) (lf 1008900881645305900) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288983) (lf 936849886690279432) (lf 6510288983) (lf 6510288983)) (node (lf 3244303) (lf 7305658340891777351716) (lf 3244303) (lf 3244303))) (node (node (lf 10671579287) (lf 1035951068658057312) (lf 10671579287) (lf 10671579287)) (node (lf 864796144299327646) (lf 9150449851752004452406) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15504023779) (lf 6125039685380314759180) (lf 15504023779) (lf 15504023779)) (node (lf 3359035) (lf 882806693846089776) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2751537157) (lf 3449251) (lf 2751537157) (lf 2751537157)) (node (lf 26940786663433) (lf 1026906484061798428) (lf 26940786663433) (lf 26940786663433)) (node (lf 15638143175) (lf 123152416637014) (lf 15638143175) (lf 15638143175)) (node (lf 1957999) (lf 828750302432985110) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 126452897726504) (lf 3288604689) (lf 3288604689)) (node (lf 12819226791) (lf 1117015860944044072) (lf 12819226791) (lf 12819226791)) (node (lf 7449731147) (lf 8191029983444245594120) (lf 7449731147) (lf 7449731147)) (node (lf 141303956185305) (lf 936849887898239002) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10671595675) (lf 1008908577555300363) (lf 10671595675) (lf 10671595675)) (node (lf 136352328261814) (lf 918836583665713204) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241755165) (lf 8191291192222633558024) (lf 6241755165) (lf 6241755165)) (node (lf 3375389) (lf 909828290805055524) (lf 3375389) (lf 3375389))) (node (node (lf 123708011454623) (lf 136347495776267) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744817) (lf 8486529194683838267446) (lf 141300197744817) (lf 141300197744817)) (node (lf 130307766132901) (lf 7453277316283856453644) (lf 130307766132901) (lf 130307766132901)) (node (lf 3547567) (lf 1071984266475061296) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 891820490707484740) (lf 155653)) (node (lf 864779649745649808) (lf 864776894657396764) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115288670369) (lf 7527136375461634375738) (lf 106115288670369) (lf 106115288670369)) (node (lf 1044961022799544484) (lf 7453340366678639755276) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 106507) (lf 3219847) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 94561490010152) (lf 1400875) (lf 1400875)) (node (lf 14027366537) (lf 126450951569494) (lf 14027366537) (lf 14027366537)) (node (lf 7449927759) (lf 8191075027137100775446) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456909) (lf 9329000488) (lf 11879456909) (lf 11879456909)) (node (lf 35737416622121) (lf 1117019159478976552) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027448519) (lf 6493947543058389352456) (lf 14027448519) (lf 14027448519)) (node (lf 1153058410315186360) (lf 6493992592248802672672) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12550660251) (lf 1116994971229945914) (lf 12550660251) (lf 12550660251)) (node (lf 32439015923739) (lf 1116994970222805044) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690001951) (lf 8781623031379431981064) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522845) (lf 1071957877390688292) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1138823) (lf 3244369) (lf 127557845844056) (lf 1138823)) (node (lf 12013854883) (lf 819740897712701468) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 8486511182484352008250) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777063) (lf 828744804740546580) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112711552868493) (lf 9060024331) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055082509) (lf 123151745187880) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291179273090748661770) (lf 1071941381562155034) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 202317522370640) (lf 8191102048734865047574) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 12013707411) (lf 1116987274916986924) (lf 12013707411) (lf 12013707411)) (node (lf 105564995960976) (lf 8486322023603420708908) (lf 105564995960976) (lf 105564995960976)) (node (lf 12396644407632502292496) (lf 6493992579054663139336) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17249018049) (lf 7969786161343779700768) (lf 17249018049) (lf 17249018049))) (node (node (lf 86322065875085) (lf 1116998268757737479) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107373) (lf 126450683002932) (lf 12685107373) (lf 12685107373)) (node (lf 53332555735073) (lf 7674512144379207122956) (lf 53332555735073) (lf 53332555735073)) (node (lf 3522857) (lf 7969786164642314584102) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1409392645) (lf 3457381) (lf 1044949476047454278) (lf 1409392645)) (node (lf 125905692565667) (lf 9150404801462079504412) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369543875) (lf 105560230510656) (lf 15369543875) (lf 15369543875)) (node (lf 15638257893) (lf 1044925283435839508) (lf 15638257893) (lf 15638257893))) (node (node (lf 385031) (lf 1026906486007955484) (lf 385031) (lf 385031)) (node (lf 130304007577741) (lf 102260353220648) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132458639373) (lf 6124949611188743929864) (lf 51132458639373) (lf 51132458639373)) (node (lf 16510632114) (lf 127555698081814) (lf 16510632114) (lf 16510632114))) (node (node (lf 5838921751) (lf 7113965575) (lf 5838921751) (lf 5838921751)) (node (lf 11363716796102272647188) (lf 8412634126500250615852) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232775721031) (lf 7969759126551875895304) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211529) (lf 7969885240535582031904) (lf 3211529) (lf 3211529))) (node (node (lf 6375612447) (lf 125351037157387) (lf 6375612447) (lf 6375612447)) (node (lf 4228309023) (lf 8264979114614571089974) (lf 4228309023) (lf 4228309023)) (node (lf 1013431976446263456) (lf 6125012663782550487052) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3309873) (lf 8781587019075087368230) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7231862348606289805445) (lf 3441009) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100617059360931) (lf 918820093004709916) (lf 100617059360931) (lf 100617059360931)) (node (lf 98531217821735768159698950) (lf 8412724216084984234060) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742765) (lf 1071957876316946452) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695903) (lf 105557411561483) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 1035940071326973992) (lf 7449468971) (lf 7449468971)) (node (lf 936861435992506508) (lf 5682272789415183171592) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16712130743) (lf 8781623039076013375510) (lf 16712130743) (lf 16712130743))) (node (node (lf 5972860937) (lf 100064618692662) (lf 5972860937) (lf 5972860937)) (node (lf 105015642742935) (lf 9150620983040286703660) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950553) (lf 7674701293364533772296) (lf 16711950553) (lf 16711950553)) (node (lf 3211543) (lf 7969759141945038684196) (lf 3211543) (lf 3211543))) (node (node (lf 14966841503) (lf 1117015860944044043) (lf 14966841503) (lf 14966841503)) (node (lf 35738356162593) (lf 918834386655871030) (lf 35738356162593) (lf 35738356162593)) (node (lf 1035953273856082082) (lf 1044925282898968588) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244351) (lf 999900284157935664) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 155659) (lf 3293511) (lf 1071964475802632260) (lf 155659)) (node (lf 1008911880453079184) (lf 1026906483658653724) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7121298999747529801888) (lf 8486367067296275890234) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 61029808365639) (lf 7674737324360576057356) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1155211) (lf 3441021) (lf 1155211) (lf 1155211)) (node (lf 90068884478223274941366282) (lf 918828887084204072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15638143185) (lf 1026943867457142880) (lf 15638143185) (lf 15638143185)) (node (lf 7449960551) (lf 6272631657866327261206) (lf 7449960551) (lf 7449960551))) (node (node (lf 14026940553) (lf 136348770959400) (lf 14026940553) (lf 14026940553)) (node (lf 3288703017) (lf 864785690750517292) (lf 3288703017) (lf 3288703017)) (node (lf 14966972619) (lf 6125039683181291503624) (lf 14966972619) (lf 14966972619)) (node (lf 893021) (lf 1044925284241145888) (lf 893021) (lf 893021))) (node (node (lf 18143888236565) (lf 918839882200645643) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414162721943142426) (lf 1026926274868150324) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12913153249393488019486) (lf 5534689831825006821388) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3293473) (lf 7969930278730879074340) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1204363) (lf 3178845) (lf 130857454469230) (lf 1204363)) (node (lf 8338730055520019054755) (lf 1008892084880834588) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235375299) (lf 9150611983537613340730) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 6051225691885624573972) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552966797) (lf 85764591550475) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068532857727317475340) (lf 136347495333928) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13893198019) (lf 936845487368699952) (lf 13893198019) (lf 13893198019)) (node (lf 202317387923504) (lf 8781415873493153955862) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 801725406134829203) (lf 105557411659787) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3959857203) (lf 837764094462738476) (lf 3959857203) (lf 3959857203)) (node (lf 14027432081) (lf 7969732104954111623176) (lf 14027432081) (lf 14027432081)) (node (lf 3187075) (lf 882806692772347936) (lf 3187075) (lf 3187075))) (node (node (lf 103914654638229) (lf 112155958018059) (lf 103914654638229) (lf 103914654638229)) (node (lf 12684992669) (lf 1035951066443415604) (lf 12684992669) (lf 12684992669)) (node (lf 12986944728738600452128) (lf 8781316788803793485836) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3260715) (lf 882806693175001126) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630683653) (lf 3424615) (lf 1071984267951456326) (lf 4630683653)) (node (lf 125355399856260) (lf 8412553052910864777244) (lf 125355399856260) (lf 125355399856260)) (node (lf 1613957) (lf 1008911876761583680) (lf 1613957) (lf 1613957)) (node (lf 59930564976683) (lf 8191102047635353419796) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1187979) (lf 1116978478555529244) (lf 1187979) (lf 1187979)) (node (lf 8707709976289488486564) (lf 102261695397928) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114897932) (lf 7969624018563054534664) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2023543) (lf 8191210135125922136086) (lf 2023543) (lf 2023543))) (node (node (lf 86871553228934) (lf 136348502523956) (lf 86871553228934) (lf 86871553228934)) (node (lf 11437512784544503578662) (lf 1008900880974135340) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 47834326425623) (lf 7674638242969750470664) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178765) (lf 8191327234213792120864) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 7114244107) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405471) (lf 9150422830154240180278) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859683) (lf 7231817308207136849932) (lf 1859683) (lf 1859683)) (node (lf 3473717) (lf 1071984265803972646) (lf 3473717) (lf 3473717)))) (node (node (node (lf 319495) (lf 3359091) (lf 319495) (lf 319495)) (node (lf 819750800901554310) (lf 85769021210652) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035941177349128326) (lf 8486529206778466173004) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315693645) (lf 6125012669280108625942) (lf 7315693645) (lf 7315693645))) (node (node (lf 1140957193) (lf 9060401192) (lf 1140957193) (lf 1140957193)) (node (lf 11879702699) (lf 125351037157416) (lf 11879702699) (lf 11879702699)) (node (lf 1695823) (lf 6272568599774962565128) (lf 1695823) (lf 1695823)) (node (lf 1693419988264583256) (lf 6051252716781923729434) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1261056276323008520) (lf 864793387331960843) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 9076626847213796245654) (lf 100061329932340) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1818826) (lf 1044942874816839688) (lf 1818826) (lf 1818826)) (node (lf 3490073) (lf 7674638258362913259556) (lf 3490073) (lf 3490073))) (node (node (lf 6509830173) (lf 125351439925259) (lf 6509830173) (lf 6509830173)) (node (lf 175926222913568) (lf 1035927976699150390) (lf 175926222913568) (lf 175926222913568)) (node (lf 13134604257418382426148) (lf 1044926382410612748) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3350935) (lf 8191246178216592326704) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3244363) (lf 127556637884486) (lf 548883)) (node (lf 2885984291) (lf 774704901304713244) (lf 2885984291) (lf 2885984291)) (node (lf 9445602264933327044768) (lf 8486421110491804434490) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 13208400242012121219142) (lf 8191264172823892541452) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 6862972516324592599178) (lf 1035922479140667432) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1044953874766020804) (lf 1117015860944126048) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 16040902830) (lf 7969732112650693017622) (lf 16040902830) (lf 16040902830))) (node (node (lf 7674638256168252833928) (lf 837764092583575563) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288670225) (lf 1026915279751774252) (lf 3288670225) (lf 3288670225)) (node (lf 16040845519) (lf 7305631303900850290696) (lf 16040845519) (lf 16040845519)) (node (lf 1941693) (lf 7969741125347505913888) (lf 1941693) (lf 1941693))) (node (node (lf 18143888187405) (lf 1008911878707740736) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911211163) (lf 112155958018100) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 6124985642184786214924) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 1044953871812329508) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3375457) (lf 8781587032269226901566) (lf 1597587)) (node (lf 29140078370853) (lf 1116978477548339228) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459208065340948484) (lf 8265060184905422045248) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 135805189808295) (lf 828750302298767380) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7527046286980976582794) (lf 85770967089180) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130304007577771) (lf 100061329932328) (lf 130304007577771) (lf 130304007577771)) (node (lf 51132727140427) (lf 999913474338046032) (lf 51132727140427) (lf 51132727140427)) (node (lf 974899) (lf 7969786155846221561878) (lf 974899) (lf 974899))) (node (node (lf 3556941829) (lf 123151745187847) (lf 3556941829) (lf 3556941829)) (node (lf 12550856883) (lf 9150422824656682041388) (lf 12550856883) (lf 12550856883)) (node (lf 5839151123) (lf 828753600028393480) (lf 5839151123) (lf 5839151123)) (node (lf 3318163) (lf 972878685319921696) (lf 3318163) (lf 3318163))) (node (node (lf 846764701413228692) (lf 1035940071326973963) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 35738356244511) (lf 125351439925300) (lf 35738356244511) (lf 35738356244511)) (node (lf 141302345490649) (lf 6493929530858903093260) (lf 141302345490649) (lf 141302345490649)) (node (lf 3440941) (lf 972878685722574886) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11074084997) (lf 3391851) (lf 1044957173300052048) (lf 11074084997)) (node (lf 30239321546787) (lf 7527136358968959959068) (lf 30239321546787) (lf 30239321546787)) (node (lf 125907840311429) (lf 9150611986836148224064) (lf 125907840311429) (lf 125907840311429)) (node (lf 13355938164705535475786) (lf 7969759133148945661972) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1695889) (lf 9060122664) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488437388) (lf 1008911876090232872) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871749) (lf 5903624711100845686792) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121147447) (lf 8191246163922941165590) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214780949) (lf 864791188308672519) (lf 2214780949) (lf 2214780949)) (node (lf 101717107957927) (lf 1116987273641639980) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 8781442887394336833544) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326221) (lf 1071984265401319456) (lf 3326221) (lf 3326221))) (node (node (lf 10805829783) (lf 1026943867054456839) (lf 10805829783) (lf 10805829783)) (node (lf 105015911309471) (lf 8412580088802280210486) (lf 105015911309471) (lf 105015911309471)) (node (lf 6778806307) (lf 1044919785340747788) (lf 6778806307) (lf 6778806307)) (node (lf 3408183) (lf 7969903260431649685546) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1368199) (lf 3375481) (lf 1368199) (lf 1368199)) (node (lf 8486322024707295297670) (lf 1008892085552283676) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13356277897) (lf 1117004865827848268) (lf 13356277897) (lf 13356277897)) (node (lf 15906676909) (lf 6051252714582900473878) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731785) (lf 123151745089547) (lf 2214731785) (lf 2214731785)) (node (lf 11745452199) (lf 1026943867054456872) (lf 11745452199) (lf 11745452199)) (node (lf 7449747535) (lf 7305586267904576503816) (lf 7449747535) (lf 7449747535)) (node (lf 141303956300009) (lf 7453250302382673575962) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10404224882845061103626) (lf 102260353220619) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12886417590) (lf 100062672109620) (lf 12886417590) (lf 12886417590)) (node (lf 14899822746) (lf 1044943974328483848) (lf 14899822746) (lf 14899822746)) (node (lf 3277083) (lf 8781442902787499622436) (lf 3277083) (lf 3277083))) (node (node (lf 87046201075363972919820304) (lf 1117019160485757030) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691389089) (lf 8486511180285328752694) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108474425541) (lf 8191120057635816423436) (lf 128108474425541) (lf 128108474425541)) (node (lf 3473729) (lf 8191327243009885143088) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 972891881070067792) (lf 1138821)) (node (lf 11476967587) (lf 8264916049926136627228) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 1026922976333447226) (lf 5033730115) (lf 5033730115)) (node (lf 128108608643271) (lf 1071984264059142156) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 81000834017446539126980612) (lf 3473791) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 102258474123304) (lf 1417261) (lf 1417261)) (node (lf 1044953874766020744) (lf 1117019159479009382) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 131407076245678) (lf 828753600967917590) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1812127763) (lf 1026915282100977708) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766673) (lf 7084369473998944649260) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510223439) (lf 1044923083607244808) (lf 6510223439) (lf 6510223439)) (node (lf 210014640652350) (lf 7453250305681208459296) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10478164980977407000588) (lf 1026926274868150283) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 855787295844155546) (lf 112157300195380) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332690018337) (lf 7010429357724455305228) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309863) (lf 828755801064947750) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3514795) (lf 7969930296323065118788) (lf 872488965)) (node (lf 55528894275589) (lf 8264961085922410414108) (lf 55528894275589) (lf 55528894275589)) (node (lf 1614019) (lf 9150503900445091135552) (lf 1614019) (lf 1614019)) (node (lf 9076843046387410583718) (lf 6125057704176870785044) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 385041) (lf 918820090991050763) (lf 385041) (lf 385041)) (node (lf 130303739125901) (lf 100062672109608) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132727140421) (lf 5460866824533992112136) (lf 51132727140421) (lf 51132727140421)) (node (lf 13651122103079349665842) (lf 891813891356016662) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1237015) (lf 125353386082356) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 8486367059599694495788) (lf 12550824083) (lf 12550824083)) (node (lf 14497120404) (lf 8191102041038283653128) (lf 14497120404) (lf 14497120404)) (node (lf 3514795) (lf 7969849211738563002400) (lf 3514795) (lf 3514795))) (node (node (lf 1302559) (lf 1117004865827602443) (lf 1302559) (lf 1302559)) (node (lf 4228341815) (lf 136347495776308) (lf 4228341815) (lf 4228341815)) (node (lf 141302345490593) (lf 8191029985643268849676) (lf 141302345490593) (lf 141302345490593)) (node (lf 3178801) (lf 1044939578295173158) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3539307) (lf 1071984269562069086) (lf 13221601413)) (node (lf 88858040197222780681601030) (lf 8486367050803601473564) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630687948871) (lf 1026932871938097228) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941613) (lf 855785094202769428) (lf 1941613) (lf 1941613))) (node (node (lf 1302663) (lf 100059182333963) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 1116998268757737512) (lf 4228259887) (lf 4228259887)) (node (lf 114912724033677) (lf 828743704423596040) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798679) (lf 7969930271034297679894) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972959255) (lf 100064618528822) (lf 5972959255) (lf 5972959255)) (node (lf 101717107859607) (lf 9150593961442522431532) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901719) (lf 972878683709308936) (lf 8120901719) (lf 8120901719)) (node (lf 3260687) (lf 7674593222366639472676) (lf 3260687) (lf 3260687))) (node (node (lf 12819095707) (lf 1035951066443415563) (lf 12819095707) (lf 12819095707)) (node (lf 864796144299262110) (lf 918834385313693750) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15369789635) (lf 7453205258689818394636) (lf 15369789635) (lf 15369789635)) (node (lf 3391803) (lf 891813893100847152) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2751602697) (lf 3473785) (lf 2751602697) (lf 2751602697)) (node (lf 26940786647049) (lf 9150611967044938924060) (lf 26940786647049) (lf 26940786647049)) (node (lf 14564253833) (lf 1117015860944044118) (lf 14564253833) (lf 14564253833)) (node (lf 7449960551) (lf 7010483406417541988374) (lf 7449960551) (lf 7449960551))) (node (node (lf 5436088337) (lf 126450682626059) (lf 5436088337) (lf 5436088337)) (node (lf 16040452263) (lf 1035953265466703912) (lf 16040452263) (lf 16040452263)) (node (lf 6375989319) (lf 1044917586049024008) (lf 6375989319) (lf 6375989319)) (node (lf 141303956185273) (lf 7674701303260138422298) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 102814874558611) (lf 1008908580441292858) (lf 102814874558611) (lf 102814874558611)) (node (lf 16644571321) (lf 102260353220660) (lf 16644571321) (lf 16644571321)) (node (lf 1567305453124812828) (lf 1044949471886704648) (lf 1567305453124812828) (lf 1567305453124812828)) (node (lf 3391773) (lf 936849888569327652) (lf 3391773) (lf 3391773))) (node (node (lf 106113677893777) (lf 136348770959466) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197744801) (lf 1026920777712959542) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108474179749) (lf 7969786150348663422988) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178821) (lf 891817192172601406) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 936856486981271620) (lf 286725)) (node (lf 1008894837821505680) (lf 918820090991149084) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 141300197695665) (lf 864793388808405050) (lf 141300197695665) (lf 141300197695665)) (node (lf 1062975421309026468) (lf 1044942875085275148) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 221195) (lf 3375485) (lf 221195) (lf 221195)) (node (lf 58826892337187) (lf 819749693805658152) (lf 58826892337187) (lf 58826892337187)) (node (lf 15638143173) (lf 1117019159478976598) (lf 15638143173) (lf 15638143173)) (node (lf 7449927727) (lf 1044923084546768918) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940557) (lf 136347495235591) (lf 14026940557) (lf 14026940557)) (node (lf 3288719401) (lf 136347495776296) (lf 3288719401) (lf 3288719401)) (node (lf 14966989007) (lf 7674539163777948139528) (lf 14966989007) (lf 14966989007)) (node (lf 1153058410315055288) (lf 828752502127362080) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12550627475) (lf 1116994970222805003) (lf 12550627475) (lf 12550627475)) (node (lf 1414164371814629418) (lf 918839882200645684) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510338127) (lf 1044957168468213768) (lf 6510338127) (lf 6510338127)) (node (lf 3178785) (lf 7674701308757696561188) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1204359) (lf 3342673) (lf 1071975470918910040) (lf 1204359)) (node (lf 15235080355) (lf 864776894657495068) (lf 15235080355) (lf 15235080355)) (node (lf 15235326147) (lf 1008908578226700346) (lf 15235326147) (lf 15235326147)) (node (lf 135805324288199) (lf 7969669061156398088212) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 95118293049477) (lf 102263641554955) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068262641749675245580) (lf 125351036878888) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12175328513094792527882) (lf 936836691275677728) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 202317522370608) (lf 1044926383081701398) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 10403111059) (lf 100064618266676) (lf 10403111059) (lf 10403111059)) (node (lf 105564995944592) (lf 819749697295401004) (lf 105564995944592) (lf 105564995944592)) (node (lf 14027448525) (lf 828752500516749320) (lf 14027448525) (lf 14027448525)) (node (lf 17248821441) (lf 8191147090228696973344) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914386186389) (lf 1116998269764829248) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685107357) (lf 7114244148) (lf 12685107357) (lf 12685107357)) (node (lf 53332287299617) (lf 7969660049559096819724) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162411) (lf 1044931881713664038) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3539301) (lf 1044953874094030918) (lf 2483134469)) (node (lf 125905692565637) (lf 7527109337371195686940) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679557) (lf 1116998268757917760) (lf 1679557) (lf 1679557)) (node (lf 16712016103) (lf 6494001592850987663380) (lf 16712016103) (lf 16712016103))) (node (node (lf 385055) (lf 1035913683047514123) (lf 385055) (lf 385055)) (node (lf 103915460010125) (lf 1008908577555300392) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947140) (lf 6272523563778688778248) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 991349) (lf 1071957876451164182) (lf 991349) (lf 991349))) (node (node (lf 84023517546408279781031942) (lf 9060565044) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1387172460461588500) (lf 8486421102795223040044) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52232775720983) (lf 8781415865796572561416) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227913) (lf 8191246169420499304480) (lf 3227913) (lf 3227913))) (node (node (lf 2080595991) (lf 126452897726550) (lf 2080595991) (lf 2080595991)) (node (lf 96111964126363120197550110) (lf 8412553067204515938358) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1153045214564909216) (lf 6272586616372495335436) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3375413) (lf 8191327237512327004198) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (node (lf 127005338427555) (lf 9150503880653881835548) (lf 127005338427555) (lf 127005338427555)) (node (lf 13893165251) (lf 8486511192379956658252) (lf 13893165251) (lf 13893165251)) (node (lf 893029) (lf 8191246162823429537812) (lf 893029) (lf 893029))) (node (node (lf 1695919) (lf 112155286634503) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 112157300195368) (lf 4228243495) (lf 4228243495)) (node (lf 1062963875027697804) (lf 5903633718300100444168) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16577781943) (lf 1044957169407737878) (lf 16577781943) (lf 16577781943))) (node (node (lf 5972959241) (lf 100062672109579) (lf 5972959241) (lf 5972959241)) (node (lf 7010591510958326464662) (lf 1116987273641803820) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2040025) (lf 7969849198544423469064) (lf 2040025) (lf 2040025)) (node (lf 3227927) (lf 1044928583044513828) (lf 3227927) (lf 3227927))) (node (node (lf 1318945) (lf 1117015862219309152) (lf 1318945) (lf 1318945)) (node (lf 175926223028272) (lf 9150503894947532996662) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 8781388846397831544844) (lf 1876069) (lf 1876069)) (node (lf 3277119) (lf 127555698294832) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 286731) (lf 3342663) (lf 936857586492899398) (lf 286731)) (node (lf 1008911880453062800) (lf 1035913683047612444) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 9445602264933595545776) (lf 9150449853951027707962) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 56631493189671) (lf 8781541968785162420236) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1269899) (lf 3473789) (lf 1269899) (lf 1269899)) (node (lf 90068884532267569981440010) (lf 94563771711528) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14564335753) (lf 9150612004428334268512) (lf 14564335753) (lf 14564335753)) (node (lf 7449960527) (lf 6493992586751244533782) (lf 7449960527) (lf 7449960527))) (node (node (lf 11879587985) (lf 94561490010119) (lf 11879587985) (lf 11879587985)) (node (lf 4362477613) (lf 918828887084269612) (lf 4362477613) (lf 4362477613)) (node (lf 16040714443) (lf 6493974564656153624584) (lf 16040714443) (lf 16040714443)) (node (lf 208914994790492) (lf 6494001599448057430048) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 18143888236557) (lf 105562176667712) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559979) (lf 1035933474257109044) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101321423) (lf 5682263784414951669772) (lf 15101321423) (lf 15101321423)) (node (lf 3178789) (lf 1044949473765752868) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335435) (lf 3277151) (lf 7969885257028256448574) (lf 1335435)) (node (lf 1351717) (lf 1026906483658752028) (lf 1351717) (lf 1351717)) (node (lf 1017924579749298371) (lf 9150620990736868098106) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 127008828350631) (lf 6125012668180596998164) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 6346382602072256233604) (lf 774704906874748956) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068532859376786243596) (lf 837769590141796392) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 927853687049044106) (lf 130854232694894) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974965) (lf 828759098526138390) (lf 974965) (lf 974965))) (node (node (lf 1220629) (lf 112155286732811) (lf 1220629) (lf 1220629)) (node (lf 3557187619) (lf 8264979109117012951084) (lf 3557187619) (lf 3557187619)) (node (lf 15101206673) (lf 1044925282630533128) (lf 15101206673) (lf 15101206673)) (node (lf 3195139) (lf 891813892027105312) (lf 3195139) (lf 3195139))) (node (node (lf 103914654638221) (lf 1008918473160097803) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564735) (lf 123152416636980) (lf 1564735) (lf 1564735)) (node (lf 12986944728738332016672) (lf 5903633720499123699724) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3309867) (lf 891813892429758502) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630814725) (lf 3457383) (lf 1071984268219891786) (lf 4630814725)) (node (lf 1026915284114751620) (lf 8486340029205837201436) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15369543813) (lf 9150593972437638709312) (lf 15369543813) (lf 15369543813)) (node (lf 61030076801099) (lf 1044926382947483668) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1187975) (lf 1116978477548142603) (lf 1187975) (lf 1187975)) (node (lf 8707655931444491223180) (lf 1116994970222805032) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082885) (lf 1044912088490803208) (lf 114912724082885) (lf 114912724082885)) (node (lf 991351) (lf 1044939577221431318) (lf 991351) (lf 991351))) (node (node (lf 100065692762246) (lf 136347495333899) (lf 100065692762246) (lf 100065692762246)) (node (lf 11437512784544503578646) (lf 1026915279752052780) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 65427317907527) (lf 7969786148149640167432) (lf 65427317907527) (lf 65427317907527)) (node (lf 3195149) (lf 1044953871543894048) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 136347495612423) (lf 6375596055) (lf 6375596055)) (node (lf 106115691372719) (lf 7527136373262611120182) (lf 106115691372719) (lf 106115691372719)) (node (lf 6913040483) (lf 7305604284502109274124) (lf 6913040483) (lf 6913040483)) (node (lf 3506485) (lf 828759099868315690) (lf 3506485) (lf 3506485)))) (node (node (node (lf 581639) (lf 3391859) (lf 581639) (lf 581639)) (node (lf 1035923583015338118) (lf 1116978477548617756) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027382981) (lf 1026932872340865100) (lf 14027382981) (lf 14027382981)) (node (lf 7315693613) (lf 828747003898052630) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731789) (lf 9328836648) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 126450683002920) (lf 11879702695) (lf 11879702695)) (node (lf 5436465227) (lf 6493929528659879837704) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161204) (lf 6125039693076896153626) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1269787) (lf 918836583665713163) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 1008906378532012084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1818778) (lf 7674737322161552801800) (lf 1818778) (lf 1818778)) (node (lf 3162395) (lf 7969786163542802956324) (lf 3162395) (lf 3162395))) (node (node (lf 53330676293661) (lf 1117018059967332363) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691421881) (lf 100062672371766) (lf 106115691421881) (lf 106115691421881)) (node (lf 107598678076771388835266596) (lf 7305676342096147333132) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375425) (lf 8781541988576371720240) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548899) (lf 3342667) (lf 1071965575314260038) (lf 548899)) (node (lf 2886000675) (lf 6715389547731715719196) (lf 2886000675) (lf 2886000675)) (node (lf 9445602263833815416992) (lf 918836585679126586) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 13208400242012121219110) (lf 1044946173620207628) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 42334217805837) (lf 3383707) (lf 42334217805837) (lf 42334217805837)) (node (lf 783720904639398026) (lf 94565113888808) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 972891882010476680) (lf 1035953265735155812) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 131407076245678) (lf 1044925283570057238) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1204243) (lf 864785690750451723) (lf 1204243) (lf 1204243)) (node (lf 4362477585) (lf 1035922479140732972) (lf 4362477585) (lf 4362477585)) (node (lf 8781650092566125297862) (lf 7674566185375712411656) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17181802684) (lf 8191102054232423186464) (lf 17181802684) (lf 17181802684))) (node (node (lf 10477894764999764770828) (lf 1008911876090232843) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 102816351084699) (lf 1008918473160097844) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690051153) (lf 6272559594774731063308) (lf 53332690051153) (lf 53332690051153)) (node (lf 3211559) (lf 8781623046772594769956) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597603) (lf 3408225) (lf 8191327250706466537534) (lf 1597603)) (node (lf 55528357437477) (lf 7084369465202851627036) (lf 55528357437477) (lf 55528357437477)) (node (lf 11953940561512599404548) (lf 8412634137495366893632) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9076870068535266394310) (lf 7969714097152671875092) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7527046286980775231620) (lf 819740903148535836) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 95119232770189) (lf 1008906378532012072) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921869) (lf 1071971068376105040) (lf 44535388921869) (lf 44535388921869)) (node (lf 811091) (lf 8191147084731138834454) (lf 811091) (lf 811091))) (node (node (lf 10537312403) (lf 123154362794036) (lf 10537312403) (lf 10537312403)) (node (lf 12282388643) (lf 864785692227010604) (lf 12282388643) (lf 12282388643)) (node (lf 14564237461) (lf 7305658325498614562824) (lf 14564237461) (lf 14564237461)) (node (lf 3350935) (lf 999900283084193824) (lf 3350935) (lf 3350935))) (node (node (lf 846764701413228684) (lf 112157300195335) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4362592315) (lf 1117018059967332404) (lf 4362592315) (lf 4362592315)) (node (lf 123710025179297) (lf 828744804203675660) (lf 123710025179297) (lf 123710025179297)) (node (lf 3457325) (lf 999900283486847014) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221568645) (lf 3441003) (lf 1071984268622544976) (lf 13221568645)) (node (lf 56627600613411) (lf 864776896133988380) (lf 56627600613411) (lf 56627600613411)) (node (lf 15369543813) (lf 9150620994035402981440) (lf 15369543813) (lf 15369543813)) (node (lf 13355938164705535475754) (lf 828759098391920660) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1302667) (lf 3489988619) (lf 1302667) (lf 1302667)) (node (lf 1433647) (lf 1026926274868150312) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 6051198663690790535176) (lf 112713566560397) (lf 112713566560397)) (node (lf 974951) (lf 1044943975268007958) (lf 974951) (lf 974951))) (node (node (lf 1543675913) (lf 864791193073483830) (lf 1543675913) (lf 1543675913)) (node (lf 105015777091751) (lf 8412724198492798189612) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 855785093397463048) (lf 1777753) (lf 1777753)) (node (lf 3162383) (lf 828753601907441700) (lf 3162383) (lf 3162383))) (node (node (lf 12819112095) (lf 1026943869403299936) (lf 12819112095) (lf 12819112095)) (node (lf 7084410014100092207262) (lf 8486367065097252634678) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7181492323) (lf 8781343810401557757964) (lf 7181492323) (lf 7181492323)) (node (lf 3424567) (lf 1071984266072408106) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1630343) (lf 3408249) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 9150593952646429409308) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564335815) (lf 1026943867054456918) (lf 14564335815) (lf 14564335815)) (node (lf 15906480301) (lf 6125039690877872898070) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473609) (lf 123154631229480) (lf 3288473609) (lf 3288473609)) (node (lf 12819226795) (lf 1035951066443415592) (lf 12819226795) (lf 12819226795)) (node (lf 5302214727) (lf 7674521149379438624776) (lf 5302214727) (lf 5302214727)) (node (lf 141303956299961) (lf 7674611231267590848538) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 87421711769747) (lf 1008908577555300359) (lf 87421711769747) (lf 87421711769747)) (node (lf 136352328261814) (lf 1116992771199516724) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321741) (lf 7969903241739952013320) (lf 6510321741) (lf 6510321741)) (node (lf 3293467) (lf 855785095276511268) (lf 3293467) (lf 3293467))) (node (node (lf 106113677910173) (lf 1117019159478976523) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197744825) (lf 1008906379203444790) (lf 141300197744825) (lf 141300197744825)) (node (lf 128108474425509) (lf 1044928581433901068) (lf 128108474425509) (lf 128108474425509)) (node (lf 3506497) (lf 1044953872617635888) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 999913478834339920) (lf 1204357)) (node (lf 12013838499) (lf 8412490002516081475612) (lf 12013838499) (lf 12013838499)) (node (lf 5570601027) (lf 1035930175722405946) (lf 5570601027) (lf 5570601027)) (node (lf 128108608643239) (lf 5903633724897170210836) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 81000834017453136398098442) (lf 3506559) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055131685) (lf 105557411659816) (lf 26941055131685) (lf 26941055131685)) (node (lf 1044953874766004360) (lf 666609718516678668) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 7449976913) (lf 7305658333195195957270) (lf 7449976913) (lf 7449976913))) (node (node (lf 3422773267) (lf 1035922479140667403) (lf 3422773267) (lf 3422773267)) (node (lf 864788446912544912) (lf 7527091331768779194412) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510223437) (lf 8781370829800298774536) (lf 6510223437) (lf 6510223437)) (node (lf 210014640521278) (lf 8781415878990712094752) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 88521223397525) (lf 1035933476472012864) (lf 88521223397525) (lf 88521223397525)) (node (lf 846779546229620890) (lf 1117004865827602484) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332689952801) (lf 7231790286609372577804) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326247) (lf 828759099599880230) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3375461) (lf 1044949475913236548) (lf 1409359877)) (node (lf 88253503491431971867082756) (lf 8412535038512355262492) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15369543875) (lf 1008911876090413120) (lf 15369543875) (lf 15369543875)) (node (lf 9076870068535266164902) (lf 6272631656766815633428) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 253963) (lf 85770967367708) (lf 253963) (lf 253963)) (node (lf 103915728511141) (lf 1116992771199516712) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928820162629) (lf 5682227753418909384712) (lf 59928820162629) (lf 59928820162629)) (node (lf 2023651) (lf 936849887629803542) (lf 2023651) (lf 2023651))) (node (node (lf 5838659603) (lf 125351036878859) (lf 5838659603) (lf 5838659603)) (node (lf 837769598262853778) (lf 864785693569187884) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1605780) (lf 1044926382142177288) (lf 1605780) (lf 1605780)) (node (lf 3547567) (lf 8191210140623480274976) (lf 3547567) (lf 3547567))) (node (node (lf 2214846491) (lf 1117004867103031372) (lf 2214846491) (lf 2214846491)) (node (lf 4228341807) (lf 7084387493895012302902) (lf 4228341807) (lf 4228341807)) (node (lf 141302345441441) (lf 1044917586317459468) (lf 141302345441441) (lf 141302345441441)) (node (lf 3211569) (lf 8191246172719034187814) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 9150449837458353291292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027664488512300269574) (lf 1035940071327055948) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 893035) (lf 936849887495585812) (lf 893035) (lf 893035))) (node (node (lf 1433735) (lf 102263641554984) (lf 1433735) (lf 1433735)) (node (lf 7449485359) (lf 112155958018088) (lf 7449485359) (lf 7449485359)) (node (lf 130306155323533) (lf 7969660047360073564168) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986798647) (lf 8781587010278994346006) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972877321) (lf 1008906381149601846) (lf 5972877321) (lf 5972877321)) (node (lf 135802102669479) (lf 8486529189186280128556) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120967257) (lf 999900281473581064) (lf 8120967257) (lf 8120967257)) (node (lf 3293455) (lf 7969741127546529169444) (lf 3293455) (lf 3293455))) (node (node (lf 14966579355) (lf 123154362876000) (lf 14966579355) (lf 14966579355)) (node (lf 864796144030826654) (lf 8265060179407863906358) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369789603) (lf 1044923083875680268) (lf 15369789603) (lf 15369789603)) (node (lf 3440955) (lf 909828291610361904) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740061023700435124228) (lf 3506553) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1333091880732508196) (lf 1035913683316555804) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 15637995657) (lf 1035953265466703958) (lf 15637995657) (lf 15637995657)) (node (lf 909419) (lf 7305631311597431685142) (lf 909419) (lf 909419))) (node (node (lf 5436219409) (lf 126453166161960) (lf 5436219409) (lf 5436219409)) (node (lf 16040583343) (lf 125351439925288) (lf 16040583343) (lf 16040583343)) (node (lf 7449731143) (lf 8781325793804024987656) (lf 7449731143) (lf 7449731143)) (node (lf 141303956054201) (lf 8781559990880253329434) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10537361555) (lf 1035930177937129530) (lf 10537361555) (lf 10537361555)) (node (lf 1531963) (lf 1008908577555300404) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 8781587002582412951560) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 972878685588357156) (lf 3440925) (lf 3440925))) (node (node (lf 123705863938193) (lf 774704900767809564) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115557171377) (lf 9150611981338590085174) (lf 106115557171377) (lf 106115557171377)) (node (lf 130307497435301) (lf 1044931879968833548) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195205) (lf 972881985465417790) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p38572 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35419251e589de01a42108460a3c701a423051e18a1e1a628efc2f90d311d863b080caa3bb03448edc0e30645476632884a68e6701a439951d78eae032a8eac0cb0eae220c3a1807ea3a7444412f4805900a220c3fe8434a3a31c041bb486f911621bc35e51cf876e2aba8e6c8210a49472e1dc8bc2a39303940718698a38f1d1c3e051c58c161a72319c6330d39470e07280e30c4a1a7289dd13b04c11f9e42f87e6a3830a7418f51bf8ece1dca892c0190196449439747af90621eba8dec1212375053e039814ea37701cc0f1814ca36301cc09091b0900321cc40051b9849a46de10e82d0a36b048488951b380e646c60ea814c901f1fb440751af87e60c923cac795019546b602d82b72357087412447598eb2032a893c3830196449c0b851a9a30e0fb28d3c357082544d610d913485170e0c145510780ea441a8d2c1dd23470bc41ee519381c6464a8d0c0890515467e8ba827f0f4621f28bac6c722e9467618583eca337043c2029188a3330edc1f3519791321f7644587dca32b217c3d6519381a20c928c8c07100a643e2855c07100a642aa8c2c1052309463e380837ca31b043c192518b904e1fb43aa518985de0c928c3c8790fe546161608322a3070bbc13651818dde45fe3878877111622228bec4510c0d45ee3e687a390d21e8a8bcc0d101ba02028bbc0730242053a883c2ef220d45d636786eea2e70c4c1f3487990f621e23afc75f0195437e365832d06851f6e86f87daa2e31b642c1871ea2df0cb41a0516d83ba0f828b5c333077a0e2289bc103226d45a62848698912b225c44a90eaa2cf145434c51658a1203a28b0d16107c11cde0808736a2c70bfc34c510d81a2035c88651598d964562889c07303c2444a8b0c0e50d3145661969158a2bf0a3406591250f511e9e44187a6960719fc581515d842e1844131479990e61e628adc1e106b205423a3c8730e8d05460398150a27b01ac065913d028d45661a090d30711455e44b87daa2ab1b2c1a090e90ddd1d3e442874ea0f71af4387907b10d9454e87d871e8e831d0444a871ea2a341a441f511b8d7a446c41f5149811201b410b9149051a1e5c8a7c8850f5144ee89d8798a273080420b480980da45223cec1bf031e032c04d87958eae220c3a64737811a01440574735901e032c39b87608e5b1e543ce872d0e6a1d0c40691388eb71d6c065473381961d5c3ad872d0e661d0c4049139a27201fa8a6c8731011452e3ce88311019452610b825ea28f06ac102514588421544232514381320c643a79141910a1efa040c053010144fe049850301d11d9e4398766a27b1d9c89dc8730eb51f1639a87c4a27300242305137811a06ac886476391061d8a89ac2fb00ea0d5c136513390be1dd2898ca970d1a2a52897c23918ed44b624584930a71447688e8794a257220c3ca4771910a1dc2894c8831009449e3b89125910a1d62891c3e105e2105a890c1010101447e090814a8ed31da442f879aa23b220c3a1511b912e21b2128c09104a1446639a879ca22f226488ac88b10a9444e1ac814aa2231e7406587350ebd094617b82988497092c0108250a21f085c12e47bd8632032c3de88830ead443602c80aea217034406983e0a21301d417d9107843609b2882c07505f6086c13748678d4e1cee39d8866a2071b3c38e9101a0d61bb287fc023006e092287ec71d21f722543a08887910e1c3a87cc109010143de2258538a0db146427143db8d9e41b21ecc3db01c60f623ecc0e507b91cfe39f87d8a1a7434c3ed50f5844a089c36250f38ace43c63238702a1df15e40f685aa8147028c27550ed8da21bb2875c6cf0e3d433e86787daa1d321dc3e4c88b0f91439e22385388e7321e439c87f307cd43960f290d907b9435e38785ad21ae2222871c6e50e4a0dcc38350e1a12600e286fc7410fdd437636d871ea1b707cc1f447d3912e1f4a86cc0e70b25435e44588368f971f2c1f487390fe5435644a90d3912e1f1a868c343212b1c3c84a87ca8edb05141a7473d8e7a1db2867c89710e9433610085caa1971ce43eb834e9053225c41450c987360e7419d8296a18f430c36250c590f61f2a861c033006a1792860c0a303fe06da2aac6e10ab605142aa50bf85ee0a5285ec31703e20fb285dc2f5052d42e6339845109c542de2b287230e0542d621a80190ffa220c39550b38e361a9444a889710c120e62d4887910f620e2858c6db07720d32857c39b073e024410e82f7052d42b603890ab82160202854c1250275429e090813aa14b1c8c38550a3827600cc12650a1874a0e7a84fc3a90e2d427606a80e5040d202e405909b90be1da2313c61d0c4e1b1284cc0db01c200e284bc70f1086425643d888ca127087c11086c4a12301dc38186e308d9423e28a80e8a11b1b8c384508b8212083e03880808413083c0688208a11315a43855087821e1014192508585e61a6a2e0c5c10e2d16e62dc8716a1071c9c38b50818e1e0f9c444888b0fe141fe1d68716a0fb0eac38b507b912e221a83cc223052941de36386ef0bda41d643b884191162102839c70f0f6e21a444750718cee1c5a837c5290a5e03a2836c6ef0e3a41ae43a9069912e2252378c6c70da6157437850678d8e1b5437850658cd60c3c356506386660ec41c3506184460bd413a44c78cd215dc263505f84b609fa376c6c70dd9) (ReplayFast.packedGroup 6 0x4b3602e80b0a597017c12652c988c2482403f52c783b2044487c480b80d61544441880b028d4b1616e83e50ebe10541e352c39c32184470552c180a202c234bc5090d2d4afe0ed812703114af633b84e8a57703540698698a5730bc419152b78246074c0cf8188a56b03cc02484c10139451e08792b1228d4ace06883228c63141c2c9462b8c5618c436252b1a26e0b14956442b88561b12893c08905c6449a957d11d04bd4ab620584030e2d0b3e16282cea557422c0ea801f02994aa6178810f07f20c7a953d11d04b94a960898324a513043c94452a389e62042950c07303c203a294fc5bb0419216642c929d806604ea94dc3ff0e2d4a661a48150a52f444c94ac01f041d4a4e0f082f107e60d641eb528587ba0f7c1d39284a5230bcc191521780e6485a947c5cf0bdd4a361fc928b85e24632944c3f906494a1e1c181c902e14a1619a839ea5070fcc1788324a5030f34074527f85e20794907508f83ca423a93ec5a70a4949ee20d845ea4f3145492e52778a2211b2847c2ff211d49d61968386a4e7130404d527186821f243f883e6a4df188c236526d81a603441ee42c785920b1c38b43f787ee0df2935c3f70e2d49a640887610e86203c03f92678012117a932c7ff096210da931c7ff087149862a88146a4bf062c09d525d85fe1a6a8dfd1bf02e5496e211846ca4b30dfc1eb52578e8e01fa92ac055041d494e12e925186920dd220fc41f0bd5493e20d8460a49b1704106524b8a0a11b2924c3f506e90b3e26f80b285970b3c38a82caa48f199c41e5245a12e17ba921c033049d4906339907ca45f07840a852118e1e480e3fc83e8884f109c36251ed80b60b2427080b2a3d3072c40851e385fe0f7a8ecc34d0fa61f1a8ebc053041d474e444883b0b51457616d82772291452e0909179029945260788047054a428a8a2c81f1111450e090814c86df01640d5922e86cf0d9c360836ea277452c23050a3810a450a3cac0850f29225e03691d2912701b489d479d81de1e7239ac4f70e691cb6037872c85170224145489181f21492447c08b23b12236045920291170b9c8f6488580de4572441c4f9228921ee02f90a290e701dc908487189e2478a434c08523d1217e170914890b3017c124407f80d201fa2f7c6c90bdd05c6043817084bb01b412e409d810a0272146c089051905ce043817282eb021c0ba446180de118204cc0850131129604584a488bf01bc22f446580de1192231c06f08c5098e036826284bf01b412f426180da09820a3c06b028d128e04584a28137021404d409f810a027a263c51f098d0d16365834486871b2c1a143478d960d1a1a0c6cb06810a3e044828e894f022c25346ef8d8e1bba379c6c70de517c636485f08bd71b242f545ed8d9217b2040c0730101213643d884c8faf21ec3eb484390f6210a41ec88b10e1206e445881a8f67222c3d9477d91161df200cc87300311e4e43987929023220c8eb472b91061caa3fdc88310211fe63fd87f88fc71fec3f147d18ff61f423ddc7fb0f751e963fd87a48f0b1fec3c2483b907a20ea40fc83d103d1e0e41e878290a721a442c484f90d2213a40ec8691039211643488448e63225c3984849912e214a419c89710911fb63f68832904f1fb441348038fda200a417c85f105d1e2e42f878a8e5f221439747ff910a1ffa3c8c8850f211c3e449870e91132244387487191121c3a436c88f0e1d20b6446870e8d7b21c435e473190da1af22bec82d0af9006639880188e5f1cbc00c472b8e56006291fc38303920b8c1e3510f80da443a8c1c075230545be365916ea1e71b8c87950bb812242ea85fc091217d42a602f90a8816f023405b40b3811a02ca136c07504d912be04984ae84eb01d413a427180ea09c2137c07504dd09ce03a82728537024414d429581220a5214bc091052d0a660488298a0f3024483c415380e6054a058c08d016102be04680ae816b023405a414d80e605320c4c08f0311418603a9060a47b19cc38b523b8bba10ba88fc073223d48e63e687b790d21eda917c103011a02c40578205245e48de33b923587520b32919c207245a0812918c1d502a148be081808d016202bc10382050cee0b1c841514185ba03ec1f28318829701cc0ea814a8f5345043d4522d8e4e48ae1d49070a453034c34d52278cee138a3bac0870ee948962db820888db01dc236477582ea1dd414752238b6e46560ec8592906342742c947e9841a03542c94775a32a1dd220ac8310fd1103620a87130819205e3f688168edf220c3b75221810a03c415280470131487e169921d820a0c9290dc1230071486611c9076a42f075407446338a2618ca90ac05521591a7617c869c8ebb144432040cb8eba032a890c05100e24482909c05521154846089850501d1483e08990f98a0e03a23cac7950139052e0a5801f21f14836074802d0299482e1798324a41344a43a1473580d2022c39a91e4a40f21ac3fd87f907d948163b88806a40710848ec513ba276032a887c2e1221d48062bd907aa3ff044c8fd51fd900e204e4428812a3f7024417680e88eaf01a4065875711061d0c03f800723a547e60878206a3ef04148f951f5982e1a3460a51f380ea0bbc074463385fa18ca8f6c1c9010e47b28f8c0d501ce0c8a42ac855111647be44c871aa3db04748f5c34b227947a601e809ca3cf)) (q (ReplayFast.packedGroup 6 0x17b49f8c8450f994fbe19593ed82660d0a9f5c32b06854f761d5808d011e4f729f4ce31031e364a9f3c6c7077a0f6a9f2d09522dd4f8e06d80d70126023c2c98570a7c321dc3e4916ea7bf1b548c0c6c723014f7610081b6a7b717442f6476d8dc21db29ecc093011e15ca9ebc57710594f56046808f036d4f4e00e802f049116b644f883b0b59186e30d86c4a7a321b439d86a4a79f214c3f0486790ce21b29e6c86d108a17aa9e5c8530cad4f2616893c781b2033419253c5803a00bc12653c3a5fe195a1a7c6d5069d432e865889aa7731f449dc434f869e1bb439f8880a7830cb486853bf81b2033419153bd8e7621b29ddc6c725c54ee644086eea76f0bd4111826ea76b0bbc9d553b380ba02ca9d8c6b30d6e154a9d7c6650512221c8ab8386845308a411586c4a75b022416c875ea757086c13753a9a6a20eb405853a78b264e960688530a74713dc210846523fb47f425353a1822614c29cfc61108c54e7617381d10eb50ace02c8105056602ca9cdc1dd072a06229ccc6d70e394e5e08781d701d14e562028320a727043c9c8c1d901d14e3e1768322a71b0bb4158938b843a0a529c4c66713ed225644a8874a08f416c7e48611208d4e1e83a86eea70b17442f75383896e12cc6cf5381861e42029bfd2e50cad4df6353937b8e7621f29bccda702be36329bbc11102063692444c83b11114dd604882f701d14dce3978744a6e3018c01c536f842a0a8c8d0536d8bc24dae37386c4a6d30c741d48677014a0b423d4c2d906321ea48d0536785b2085414f828ca6b3076c0938152a66707741ca82f707ad42fe1ca90bea663195c984c3af050a0e62981c6b30e354bce1ee839325094bb61628327820a02ca190c32701a60c82974d0c50fe54b9e1e4833507313f2e05681ba9dff0bc41f04ca19942105a652d0690e35328693f85ca93ef173c2f649f38d063f2a4eec617139320cc41f49b59076227a4c0c7250e2d23f60918188918f19fc38e438b9392216c47e89c910b621743c28087010a0e2c46389b5033a04bc40f898091fb26d43c180850716231c043819b11fa07b44ee49eb888e15024dac38b118e4bb44fb857b0af226d44ee856521cd2726045808926b1268699285ea9303022c0428541267610c422389eb136a19b426548fda5da15944fb438ba5da27dc98488fd0e2e1c8c4ee838b130227cc2b38efe87174bb44fb872513421c8c4ee808701120edc1c587e3114245c44e449f3a5da27dc98488fd0e2e1c8c4ee9367194a021c0428181194227ca77fc57721ce26d24f9c08b01124c0c999494390a64cba48fc2f707bd23f604280890cba250c4f586752662247c42e87bb11f9250e32e92ed13ee021c0458089128619dc4f989b5265e19fc42e885b0fc6207c97392e913ba4bcc2b289810a72060421e8eff0ade4d5e2c784aea5cf4bb44fb808b010a4b8426589dd086215a429c4943923e1b2432e9367025e4bb44fb92e70f761c3c97489dd0aca14e44a1843126ad4b9e48f865d25cd4c260438089075a0e9c48f894313020cb41c687e10f6e19ac9845367a5da27dc9b2c5670a754d8e2b2853a994b021c0458089034a27cc32f932f0cfe216c429881f25c226d477f84a90d2632944364eff9dea3bfc17c8694a6c3145434d535f820e14c29aec5eb26b7210c42b5359a65e27ca9abc66f010a022411d82ad0f6a431442183450d7217ba973c08501124b9a9aac6cb10d94d4e436873b0d594d4608380b2a69f0cac3e88340a5db4bb49a6c87722e94bb697689eb222a27cc9a5c66125d54d2635c85eaa65f197c9975347876e0e2a998c08b011219749985345a2ea21e4363866910594bb69769340a68702b40c081b8a683112c29f533f88a214fa99ec665110e212432c533b8896150299cc7270b854cd62bf871aa6570cac1dc834ea63321b4429865aa5eb21243d852ed8d9e4c643779335118e15ec4da870d0116021404488770f661f7488a92ed26561c5c97a891f055a08bc4f992eb0cb627ac2e6917ca6574cd4042812f010e1df40cb857913ba1c9c0f589a0a63304bc3678943267226041d381810ade15fc4e486f110ee21d43e4906926324cac38f5339a5e64cde3ef90c521bd4cd698186c701160224999c88710924cc64f9932f8cfe1962979c08701124bca996c20108214c661949318a6570ebc1cd53298f062222993c84910314c962188538a647177c01c5321889213aa98fc7ff10454c7628f931b8cd2132298cc34312854c5e09c853ea62b177c2ee8038a5bf15e496f5313830215ba97ac08701120e9497a48fd85560c3447e53118116022432f8658a61f1bb4986d18707d14c2e0ff81f901d14c26042808907560eb44d0891f260f0c3c1555305874a1c5a981c65f13e54c062b190f6a5ff214c43652fd875e0fa297dc887065a455c1c652f987461c5a97bd14525c14bd64c092f392864bc6196838ca5df087414b52ed8ce627cc97589eaa5c3022c04292e0a5d7022c04492daa5d319740458085011215dc4da86770ce6247c4f989eb0ba2196c42e87bb25cf0ab411b88fca5cb21e442b52e3a2fe1bb2970c51f09914b7e043808503de066a96ec8790dd94b6e2e8865aa5b30bdc1ca916ca5af20743c052d580da20348a691190eb6003c12f52d3811a040c07452d1803e0922967c71509c51af630b884f0d79) (q (ReplayFast.packedGroup 6 0x4faaa72c6ed0e6221d2a71c34704b61f343d18280a9c3174433085eca923176c3014d3fa92234fa3cec0870f39537e4098796a9bb173c2f5463f8f920d1a31dc63f0d7e18eaa6dc0dd019e0832a6cc1c11ddd535e367871aa99319dc05684eaa1d70edc87554c18842128aa58c3ab06ed4ffe3e483409a0308e48b74cd3a7fe1bca65fccbf19aa32f4660c18f19a532fe65f8cc10322340265fc195031a32faa47c23b0cde17c2a44c7cb21bd4b2600b80072591506611a86652831507e1d3948ea81f19bca07501f8cce501a4d9c56713653e8603d91249f271b941b9941e9a374fe412649b39a36146403b8071093a19247c9901f1f4226cc03a801b005252c4126948929763d7c202827d1f49522613c827b299210147b74f939f26346a80fcfa11366346c28c807700e23e4c24e80dd019e083400d8029297609e4a6094c89f4326cc03894b31b013e4e28c807700e23e4a4d9cd1b0a3201dc03889b31f2723cc24b84470a3e23a24d9c9b31a36146403b80711f26127437c94b09f27438c39287031f2652224d9cd1b0a320374067807700e2006c014820d29ae12744d98649049a3e8480f54d7926e156c49849b38a3201dc038849d092e19244eb851f088e26ca7d0c239019e037c192807300e23e84692815f1d1d3e8603b807300e209ec6748fa11a5149c61959270a96b0c4c1f64e8b8a923a2a7d0c54929693d6e7ad827d1f413e8e03a80711a723d7413e8fa2a9ab08e4a6754d38626255aa68c27704f2353aa67d389299b4fc41a054cb883610d2a64c07300e2531e74a8d2d02b63c2aa62ccd702b233a2a61c27b02ca3902a5fccef02b2336a80fc01b00520934a5d8d21203e156c47989370472275aa5dc07500e601c469d94b79d46056c78a54a380ea01cc03894a319d6059471154a380ea01c40af815919b1348603a807300e23482a44c649203e006c014824d00ea01cc2ad895f11e624dc4eb814504723a2a80fc01b0052093403a807300e223b449889c3047234866908fc782be3a2a7c9c647297652da68dd4b3203e159c03a8073003600a468d949d29463b847e394bf06e6522413c90591f265306324824ca97f159ca5180731dc2346ca4e80dd019e08347a6c15b1e99528e2b38d1b294652fca6047ff8ffe10d2a60d49d00e60374067820d02ce3a12a5fc07500e6528c75285671a36407c3928373297652f637190f0a977156ca5cc95f13b6096c47954a38ace346c0af949d80ee01cc0388d8119f615246b94d1b8ace407c03889c1297252746c094a3131e0374067807103e6083468d54a380e601c467d837312ba0574a5183f51a3552762b3901f297201dc07080df00ea52ec1b988ed12ba096c4e386e30c8e5272a5dc9c1131e52ec06e80cf00e607cc1068e84a977159c4c789c101ba033c10681f302be3d32a5cc07300ea01c47e38d3d02be3a92a5ac313131d407e2b394b300e601dc03a9023203e404c7618fb70a9252d437186e5296f271c4ae825b11d952d68118077202601cc761854901be1c1c392898f254a23b41898fe4a967038406e8592a963038406e8073296252cc0af85931d8552ce07080dd0b26408aa58c0e101ba01c42c98d5ea95f35740ae8cf0a95b05546784e359c6a056c0b08e249c6b38d40ab8e7aa957098c3b48146a953056c79b54a782b63d4aa52c07300e233ec68d815519c1528e039807119f60d2c6b454a1a0261844815549f994a20d2a4ec6990c7d526e03b9012a9331a0c38d549787724374a4ac3e729271fe4450549184ee354a7e5c3ad1f95523e0c081b4a91b1f241a1548b81be033c192491d846a08e448e548991da051446d548784f609e47b454858cea1822a41c27b1fb9520600d8029049951fe16d8896a8fb1cb412f547b874a0e6aa3cc1db029951de109947585d2097a92bc52524ae2092a39c4ef09662056251843510022052a38c629275551be794827b1e3151b607280d5041951ae17a9469856a0c8a914c0d52451519e87a826ca8cb0e9c38b5463838e04740a3546180d6073c3af545f885a1b12a2ec0210275516e06780cd084a018401c545985c2098aa2bc537093951560d288fca8a707340a3545183e64c3698686f2a89f069c47e544d8a1e10b4257544b82de12842b8544990da214c32a544790921f1aa22c14d06e14b9e1d192e6a41b01cc906544380ea09bc01780e8a88321dc42085eaa13f1c9c84f524b8936492c24f543f8ace439aa1ec6b9068950ee2e885eaa87350e442285ed0d661ae437790e9068950e63e6887d068a50de35a86eea86b075c9ba485590aa1952a19c8630d5950c638a942f836e06d402c80b2a827176ca0944cd90da20742665349a18a210c9a48342a6bb199c33f85d126ba1952a16c67f270a174441f88490ca945162bb9145098d50ae33e85d70ca9113e1d68677015a0b4221fc43f089e00e2a14c3b907d1509e02e80b6a84b103ca11c3010d4d4f9636593e4a843210c432541f8e4a1c12a0ec03d0f29506e0978344a83320b48628340a82f112c24d52afa55e01faa0ac5650e0d504e3228600a8230ef49d7540f846e17c2a06c57f0126023c2b8540b828a3b0aa04c02f04d9501e44485aaa80b14ac2e55403a0d21c72a00c30105554ffe43b87c921bd4ff61a193fb8fa2220437653f98cea1c5a9fbc65f23014fd62b18538a7e7) (ReplayFast.packedGroup 6 0x133c29c5607a1be0d0c1958bc6ac0b570c37650e9a1d21bcab01c9b50b5158060f68a5aabff03941ef521b812614e429d8425243557f62299316a5bb1b3c96e55fb87522602afcc123027557de36386c9176d57d6223813b0a7d562e369958aabe70bb414d55f185ee57be0ee83dcaa37546c1f652f182de4bc2af6c6672b1957ae0978342abd30cac1a255e78a5a03a2af2c7230e2d46a68d486eca5b7198496d55e38db60ee438e55e182f206da9e0c6cb2781433e1db9175219e49d2aefd0df21d245d2115c22b043a180aaa6c6d12a9a5612aeed4992b4b569444d55db8892504aaecc3b916e9575e11786068f971f2c9f554e9907a20b443b90c529d21bbaaead3eb1805574e2e786672799542e321950aaba34454ae7c8630d49526636b9498ab9b174449f55cba7121a9c13b8616ab931b8c31b55c790ae57168628346ab8718fc43b55c1a5d20fb2adfd0692b0556f6011824cab7708e4a1c55b98052037c14d55b781c60832adad2f121a645ba44ac8950dd956ce33f9100ab630edc61655af81be00e2ad6d0692b45440e33f9102ab571f441a154e7a9ce419aad4c7d127d5569e997867f1ccb214c44e871c9cc7091c3034e5d9cba399438c8e62ab4b21e48ba55a38d064e62ad0c22f068d4d3641e934cab3f1a0c880559d8cce1c3aacdc6cf23014bfe997865f25fd56661768324ab2f4b9499753198d924c62acac1ef0331564e11182f5053556461de916b232f465c38e53198cc2174498c558f8cce326aac6d17f0de5562e2ac92e2ab13199c32f8bb4a4af03e492b54518abe5142893c1c9224d428e07890a2aa0b1b5ca82542d8cc250b2a39c41d28e550e63339438a73b01b49ce53a78a0e4e9a405c1cf10151cd607c8734927f199c49f550d808e5432aa9c1cb02e94e7e27f939ea4e703cc939539785e24e5a970c66925c14d0e1d3934285170b8c145488f89f6223a446c4f7111922161728884910701bc44143db8d8e0f6aa99c2252aa554462779510a28f0bbca994045808a451aac3c2f3210d4e163309384a8f3049ca3c55858cbe50aaac1c3b921b9478e0f291e2a753041c9d442cf820e0b3a94bc10b252d21a60768868a1131c8c844552f8c3e54ba83cc2f520f1560626c82bd2afb55d4abe80b2aaff12bc212853eaafb0084011829701ce12baabdc61128f955e60c08570aaef021c04492f0aaeb034c06a8297006e12baab9c51505f203a2975d2eb099155c628f85a8aac704bc29f52ebaac64bac365865d01160214436881d25c2132cab489e0aadf08ec156556d924219d44f6556b8ac6170aab3c2010b91558e04580892ac64cbaab2c21b04d9558e32e86cb25fd4bae365865d01160224975867313724bfc99752eba5d61b2c32e89ed25fe557e0458089265d4bae32e95632abe19dc4dc92eb0ba2215c421893f11d5558e32e8089010a08ec15687bb0d961c3aaafc65d12424bac2e88857108624fc469533d866a0da249fc2390bd924be43188d78cfe1a92264c8d70992557c32e830d122619d433b893f129224bc97585d10aee215c49c88430ac624ce99295268993557c264892f0cee5592264c9332ace24fc32e808b010a132440c88492ac524ceab3893f0cba022c042933d125e147c49c8933103a132cab4c43127e94cf6aaf86a10d92022c044867712264cf44a44933913a21f4aaf86a10a321c444995567aabe19d4ab2c913061a235a499d5650b86155c2b4894f29fe24caab2c57f12661b6438d5563a5d62522aafc9490cfe557c489865d0116021404482ab0f625586424932eaabf197433a893f12924bacaaed11510c61a9aaadc2370cde27daaacc2ef04e5555e11b866f0f430a044fb88410f415556019801f0499554e1aa8270aaa3086c138554f8cce17aaaa6d2e50dd9552e361863caa931ab49bd86f2aa8f03dca3e40b5820e02d2aa2c50f0d3951f6964947ca8b3085ca2c55438cbe19a43338c6eaa831b9c2ed8636aa7f042c19250af873e0ac4857553da8421a9aa9dc21305ce0972960c101258154e60ef88fcaa6f1b1421395358bc600e2880c6cf2201544620e84b3094542ee11190ba9eb73d6c13d9510aa6718941395113824e444a34ac6952a66285411c8a1eaa6708d411b8a2e8d2b27fc506823b14011a4e34980e70d2954c6341871d11361f5c426834d0d72185a4eec5cf27121a0c4ee552f8d7e43d4a96c2ef04dd4c7e02e80ae900b130402484f108364c7c402927aa63f130402480f30ab610d498f8524aa57021c08e81c7224954a6103909f0409549e33685eaa8831b442e794410ddd549606e80cf033e081aa3ac61128e9548e07080df0d31548633386a4a203440438d54ef842653baa8fc79704b9222694d837c86b722242d8435386b60d4c36253ada3421ebc9d6551d86924ccaa8dc83b0fed54660978540aa2f0ebca785515861e0fb2a89c1af0e2d544613c8f6aa28f0654077809a86df451c89b82bd06dd543e379937b0d495436152809caa17176c300550990fa1bca94dc4072535541e109825caa0b1a0c30a55038d060ee49cc55018fa20d1aa7fc6d30dd953f637790e9068553ee2a889c0a9f3085c44b54f78cde08ec1a394f5a7e217c2404c2e1101153ce18788e2a9e322548ba47bf8f221efaa77c27728fd53b69fd90dea9d708e449b54e98d6a0d0aa73c8770f92)))) (q (q (ReplayFast.packedGroup 6 0x157463b5787825e14eaac5c6c72b155e162558038a70b08ecb129384aa6b1784a9a575d8cc25d72bc1c4410a7d5e06ad296caaefb19bcbbe56518ba21984b2848958d9e2252a84d5090bd95dfe16e80ff0f794b768b892dd11355336a669384aefb1b2411d977b905a5de642190c50bdf0d1c1a0812f0d7217bc29f577788621502bb4c6612ed15dd6b178bfeaee71ecc3f8560d8cfe5832bb8c66f0cc22d9abb7c4ef22495db68c58524aed703fc3d45509908a5422b06c66f0d9220f4443960d10c62124353829f2ea54f6e9ed86f2a75b0b649d654e58daa5392af6c6c92bd95da637693dba0ea4f6abb3d6c501d1417e42387a520bd500ea018860ac7b0ee433f963c905f032c417858cacff0cd4b3f933caecb02a40dd576382de06d2bb0c33d2cf95d7e33f871b2ebb45449ed5303a606195abadc30b29295d6628f835aaeaf0c4c35356ed861e5bb2baac1571d6917be21885eea93f1b6433f949f0b55399673297538ba2195aba8c32b2e855d3e33f8656ae9b08e4ba656978cbe5a5aba6d63327e24f6aba5c23b2e9353349ed5207a40e1ab2ba3d73507cd5d16a1086acaaaf096caab53cb90da17449e55743a1b65d0697483428ed71f243b5573f8bae1b7c33e973d84b6185aaf3c5272bcd5cee0f992fcac5b06042b954cf8656533ab15d62b2c5910ae215846cae731b24b06573785fa519ab9ac73b0fe95cce1899548ae63044410680e50a6141b6250906cae4f1a9c431972710c15cbe18686a6ae5b0c34aa4572b8cfe5aeab94c4a10862138ab93d11520d24cc2b92c58329315c8e02e81b8ae4310fc300571f8cfe578ab8ed0bb2e370d5c1cc5719ade615ca48fc39f123e0e6ab8bc30f0d4d5c56b898b3906262a42b89c30f061a2b52b88c67f0db61c6a8f7c83d23dd5c3e1ef90c8ae1b1434257537bad6e4dec876570b865643423d5c21500321eac8d05709843a5b72b83c5db0c095bb60f983ecac6358c4b768b18ae0b06d40dc810301655c0e2ed936aa5c71c3c3e883410d6a4b8a9bfd37f0ddd5c0636d871cadff0c3415455318db654c21a6c32b0daa0d32b5ac0d72d69009604780252dd55bf68298f4f0b3e4162b7dd6e107315be639496b2adef05341b356f58bae19f432b56d9874e5b62b79c50d0b255bc62af855d17415bbe363958caddb19c45ce56eb87360e7404896e0add3156c5aa56e7811e02441ce56e5819a035c10693d4adc703549d956e186760cf401c55718aee55c2868c6cb21a15b7e0da81b902060832b6ec2ed052d2fa636986d517d15b6e2178038adb34f6498981810ae61434b5a8592adaf147c2bb91d2adab1144b69c425095d435686a8342ada31b3c9fe56cf8ace14e2b66c5830db219fc38d56cb8cfe535a998c5d70d1a4cc49cc56a38cbe5a8ab64c6430e115b1e39290f29693197c5a456c583fa104aaf5c6bb2bd5455619586d522a95b0ea4a871ca88b0f2419a9444ad8308d41a056bf90ca5af643c86eead774df48ba56b9825e5682b5bc6830d495ad607181e52191576e33995daad6719cca3256b18b06156488056af8daa1bbaaf5d5eb0a7d45561179154ad5b424c124550b88a2542ab55c67f0caa1acc38e56a9846a58cab53c6d52c295a9641e87f107d95a8e3358b66ad435a240ce569f8b0643bab4ec23b2d271b3cb49569b8af215dc532540783da501a5a4c6690cd62d22b4cc16f2c5d5a5e335866716c15a56117968ead2745d483b887727ff1ae49ff5691825e155cb47d5c30de506660f68198ad1b14fc0979594ad1719b4ac656898d964ca2acac5792b295a1e31f8898ad0b08ec11c8a908f9704cc0f587caad071b9c2f186c4ad0308ec11c8a98acff42ec1cc567d873e0e6c17b8296acf708e454a56799f6609ec6ad566fa18a210c1a2966f0bdd59de83a86ecaceb04bc9f556738aee29cab38c23515e959be2189562a7e74fcc1a3566d976215e451a5669866a0f4c1cc4c35986a299c2bb8a76986b15ec2bc8c6a94b359a42bb857914c1295652a8c350af6296252ac5770af22952b35c57b141559a6632857b14e1599e0f79428accb59945cb857b145959962bb85791451598e5cc857b145d5986031805f0a7d4d3e365934eacbf0ee484051178d1a50ac88b9398acbb0cd437286c48e731ce4377483990721bca9c3c661270e50eab1cc3012c71596ea1591172ca55966337883ca4e308e49384a8b847608e45455097a12e50eab2bc6c104da1902b27c7d12c9d59561f6855703ce1712b29c68d0dae1c6aa72c32b29c9594611b9076ac9f1ad41a0564d820602bab25c32b0d2a0d02b24c28525cd591e2c1871aac8b20cc43a564383ce4bf2b20c5cf0da241da991c6090c061154991563fa7e20d1ab1ed4952bc558ee19a86e706d958e60f383ecac6f4c2438e56358da21bbab19c32b06815406a80870eac571984b1556318cca198c58744cb812e132a9a7d34f0e1d58be1d1833507920e6ab16d62d0cde19b45a4562d96c219c4637562b8cca198c5a2562980b602c2b13c1ef242158969f88344ac47140c2e147cb87721f2ab10c30105a1587e331866118e1587608380b0ac371afc30056198a0612bab0bc66d2881585636592e2ac27160ca0356118852142c2574495892a015c24e5203a4062282b07c33507aa0e62b06c5d10cc2582e84b85eca89317443309448ac13) (q (ReplayFast.packedGroup 6 0x27ca7d0c90927ce274445488f301c2037c06e807700e2019ca5c89690dce27d42c993730d361a0c12b8259027e050c8258d8908bb116c22e807d1f4152e61a48378a7cf0de4774c8f301c2037c06e807700ea01cc37389f50b264dcc7528ed50c221a6c77453738b0627427f7c58312b93c8e03b80751f5e15447db4ed982ae055468e4d5580ea01cc36186bf06d93506196873093c71f2419695eb0e61277669a86111ab1276e243853e93af1a0c76c4937a6e601fa479c93711e52656ba9822f050a0b3249bd523126d257e180840e926f265449b89e31366257c4ed868300ee01cc4ee89d70c923baca7d904c93bb257c4ed86d70d06277cad183af1a8252e4a7589dc9a8301d4039837306cd277e2e786671132226c44e8841109a1cecae5495f80ee01d4323863a926f257c4ed86d10dde21d4834887d0e76213c43b91150f92526434195a303a227044ef893721be45bc09782392682275a4efc06713be1a0c368865f2b0a175c32b96b72d7613e430b82171aa92706186866b2d75257e03b807500ce18ec32289d71a8219044e086e712be277c8ba887520d221f439d8877222a210436786670ba219fc46396cb2ca25384b5d86570d4a4f9c0e885890462355607f93ac9a831b3c03a80770c7619144eb866700e2173483b89df0cfe5aec13e82771a8126564ca83131aaa01d403b863b0c8a275c333864713c65aec33f89de9d731b9c3204d55932a033c06f832513b63c8c75c89e30da21bbc44087f91aa93ae6189807700e626cc3418fef29f63ae2791c9db132a0c4c06780df064a01d43418fa89aab0c4c03b807300e235546a58eb129b6056c7914d5580e601c43088eb91aaa056c1f658438896504a4eec6d713b9610605692bcaf2f1984bcb57538cc25d4aab3c7272acd50ee330943aa2fb19cc8be550d81e25432970c57725c1604e33a9812abef1b2cafb501f8d92407a962c1c32589530e13c94c2b07f184489d9474b07b015487055c1ab82437ab2cc6c92cb126d62d489b50e3d60ee364883cb0730c7418d80e8b06f04cc86f58358ac6171ac19c11122c960c6196982f82664ff2c16c2f327255d06ba097f0b05707bc2bc85aab053197c3348c749cc339846ae81571d81609e16a82d306360a6ac12c3b72d85608e046809309d16086360812c804b0e9c047809101ae03649428024b03f0404059581d8bba111430055af81b256bac0dc5d710a95e7e367979eb0330eac10081ba87bb07941ee58178dce18f2c0ac5772b15604e2ef82450c0508ae115829aab6f034cadb5811807205f4b754fc99f2a360c13c8fc8b01f160c8e9580d8aee2a82c05c1d7123d0aa614482a8add315fc38f54adadd22d7271ace351a2252b466e5447a88e195ac00c32d3001602614f83e6b00f111429f5805853e49d2c01c7191eed3f460478091073d38de38981ba9bfb024c71b4df383ca0e6a6f1cde31fa237f41518f6e9bc7378c14f82a51be5378e6f182a11ec960061db83888ae318c42b857ff82fe15babfec2ed05315fee1448386aff30ebc1ed5273809249ca968c03325a138de212803899bf5fdc71b8cdf02b6389abfbcd1919f205847414d1982aa055c68c57f585ee0a6abefd7df16350a36328828cafe735747f1827b1f695e7e36c979e82ef05dc0da81d502594cae36d932aafe30edc1f457ef8956138abf6cfff2fd7408c38c9026afd305fcbf297e7ae1a15cabf2c56d0ade12bc0bf9098afc705ec2b757c58dce5f543624bdbaf8a2f6abe3cc290b0630828e7c671055d2b0656091cf1561521ebe38d27290e3d5a13fc23504fd5f8611a916eafbf2e141448bbcafab0cdcbef57b380ea037cbd957c7afaa5f1abefc33900712b061dc83bd15815f762b981a50a752f6e60783bd17b55f6e2bf856cafb32f643468bd6afaf30c43468c2eafab09f413b8d34ad0f5a1c38d57d39ac23f9cbe8c27b1f715f3e01c81370a755f3605684e6a5f71b2c97d51cb876e472abe5cfff1fc60f9479a57c986262a92be3cf9f290e3522be2c3b9076e2f32be1c1e306cd5f0637297be824b0494362578f8d9e5e3abdfc33906d15ef6196832b178925e64bc858312e55eee9f09174af730c4ca4b50078e02401abdbc3b72b455ed639482c6995b32b49a957b380e603741ee8366af6302840db57af8cd24eeab7bc37d2ded5696ad294d6af5b1ca4982528187964a02bd5c3ad01420c7416857a98cfe42cabd3c3af118d4fce11d93f2af43144424e579d89a21c5abcdd4f5068159f6b6c83a72cfa1c9c38b86792db2158cb6c83a70e4e1c5c10085cb09b614e224ac49d092a083ab87c2852f3559f6b8783352f3a4d5eb6c83a7030259f401b9356af3b5c3c19a96d9074e0604989839b2cfa0e7c86096b50b1e00a49ba570f874e5e7487386790e2e5c3cbd057a59fc640743509026af47110429c57a1874e060498996b5123d5e7e36b8c86a6af4c4c9ab8572af3b158cb6c579b8942196abccc0d301a20f7a7bdcb6504762eea7b1cf631f0a19447bd57978ba21952bcac1451d815e4e1dc83e6af2319fc9be86f2ae1f5b643938335074e060498985730b22163c2de8093095e06dcb87802301a602caae7c8412b9d5ad61d381792d695e3e36c86db17e15e364098822a1e31b8c391856921e15016391856928095e2e1dc90fb2b451d062bf8740af13) (ReplayFast.packedGroup 6 0x147c86b4941a7ce1fc2454c15b1d2918367da834b1ffd17ee07b807e8a9b01dc0398e830aa23d1212cc6d329d904d608c88f300ee01d403981350aae17ec45494ff10ea41a412c858322e244041d7867b0c1a249c1b886c30c8252644a042598a9a046409a85fb115209642ab88f329fe21d483488770f921b4c37580dd00ee01d4039802706fa0de4a22858322e244041d7867b06e21b0c320897f11f653b48b7812f04724d044f448a7889619d4a09454d823204d42fd88a904b223cc37580e101ba164c1bc855729fe21d483488770f921b4c363807700ea01cc2c1917122020ebc33d83710652153430888a71daa055c1a1460d826a17ec454897304b1153603b807500e63efc752860d0a9a1cc24b9c5fb06922596375837884b3155c47994ff10ea41a407080dd0b2609642ab88f329fe21d4834807500e6160c8b89101075e0d9c33f896484b301d42c1825922e122a62fd81350aae046449889c3025e22a436780dd00ea009c37994ed10ee25cc3e4944527d62572454c8f30aae01d4039898f2da21bcc454832911020dc43fc973a938704d42fd86cf11e6155c29f8447089626ac4e185770cda4eea2fdc5fb026a159c4e848a992ba0cac4c794b32e8517ee47985fb115225322fdc1350ace17ec0a280e101ba164c479807326e652e476145fb9a2a04d407080dd0b260464479807500e601c42b3937312d23a7c71485fb13b633ec7528ec3080a242413d8eb693b701c40ab89db1b0d17ee71486d900ee01d40398e671c9a17ec1fa89f306e138a603994a51d0a38e40ad8e289d0b055c0b08e849d3f23cc06e80cf00e608344d394a503e638e40ab8e849a2b04d44798d150ace4dca68ac027003604ec09780e101ba164c08c88f300ee01d403989b3129a1b642fd94b912d24c4c4c290df0f8e41a48b8871b075e19ec1b886c30c8252644fa49f380ee01d43618335130a437c3e390690e3619ec308864113e9228e36c90cb22e117ee03985fb281625a22fdc94d00ea01cc1b3836d075e0ca486a9170898f44641314135826a14ea1bbc669228909664f98fb6826b038406e859304b204d4a4e89b30ade23cc03984c706ee2334451819f1e9a3b82263d49d0ab215bc0398ee1004e006c09d819f1e9904d64d9812f126227441bb81351a2a334a1bbc0270036497a12cc0e101ba164c479812f004e006c2c1893124be160c2b684a10a7210c409a832d06861f34873881d098e26aa08cc8f30bf604642ab82590dd626cc37283771fde14ec097855b126252ccba842598232096468ac55f11e522fea4997f09147156c47941198bf6046445180e101ba164c4d9837711e6033c10681f306fa3cda451c5fb02320ddc47980df01ba3c5c4e886e507be3fbc1dc85671ffe1be481c437791e6269c45189b2823317ec08c837711e6228e2c1898e82330ddca7d857f0ade05bc08c88f303de23cc2bf86cd0dda21dc3ee8583117e3c8c09a411986ee15fc47994fb0d9a1bb443b877d0fba228c2fd81192a4522fe1db8135917e4c4c4b9411991e61b3437688810ff20fb418981190b0223b208cc8f30dda22043fc83ed062e0c4c2cb870d07d20b740e8807700ea01cc03380cb0ec21d7c84d880f223204649fe960506560cc4a9d858326f6514c2318e9e8233019c0e888110e86032c84d813503a201dc03a807300e201fca6d8ce71a2a34341a5811924c1548e36688f30dda22043fc83ed10fe20ec2d886a32c29228e96f88a2a9f70ddc4798583126153ae2bb883ca967263c1dc895c86ef17ec06780dd041a1bac070807300e2164ca59837729533b0ca548d5ea96703742fd86eb00ea009c44a83af2ded526e80186111ff9412e0c08ee9874e0e6a4bcc4ff042660fa2fdc8f30bf6157c2fd949b12f21b34376889510ee1f24a5985fb0dd6038406e859312f201cc77483bd12e60de4a054ee981ba412c01381891dd2254aa59c0e101ba164c2b6802b004e006ca59549b81c203742c9856d0bf61b34015802700361b9c376887710ea1f24834949b29674c4cafa84aea93703748258979004e0624774949912fd3ba607080dd0b263ba4015801b0052437c097853f088e5f929f3c7dd1e45412e07080dd0b2615ba6c4c4470a7d229e03b80711ae618446c448a3914655dc98988a69f43585c4e14f23865a0e224bccee911e617ec36386cd1e2e3c8c4bc832d0abe4ff4097853f088e112c4d589c30aee5a2a791cf170afe3ba42fd86cd262622fc47980dd019e01d40388027003623b409d82070abe04cc0f68cd52c0a09e47194f178b0623ca774c8f31262038406e807700ea01cc03885930b063ba476a8d731f7e526c0ad8f4711aa101413d8fec9dd323cc498858301c203742c985fb0ab23ba447989310b0601d403980e101ba164c75280711a7a055c0ad8e4d1e2e54942b74ee99dd2250437389270dd622541bc89f29dd3184488049f380e60d2c76148a98b0626ca2fdc259296650fc070802b08bb12bc2b6425981c2037403a807313a227cc12c8e9d0b263c8a12cc9f312122744479807300e2006c014855b04b233c47608ee904f225a47628e9104b6121c12685fb282627d212cc9d1115223cc07080dd00ee01c40338145027e050c4b486e713ea164c9b9825704b2357c22e901293e73e841bc88f301c2037c06e80750dce27d42c993730d36))) (q (ReplayFast.packedGroup 6 0x198484b588d820e040424e588b8dce0dc21c6c32d05120e32c44c6db077a43f2baed75d118d621e11c97baae7b1b7cb9e537f8bae19f49bf427fa2f609fac42c32b0dbe096cb608617310720cc3e3499586022652c40c23729c154e609790df0aae43a281ec5732a7215b2803d007207961f6362864121ea61f2c3fc293214161f617d836104d961ee02c80b6b0f308e4b4958778bb661d633984510c0160b633a86029f4f114429c4f618a2a60b26f9c1df1be534fe7b08d3f1a5d3d867b0827b04f23dca7b0cf6104fa3e9ac39c06930e50fde37f83f69f530b9417082d91f5161ce035806f19e91efe07b82d9042a010414f827d06321efc11f58718b3e07d2c37c715036d61b601b802f005200841d396fab03f086c965405180a2607ac35c05b26a161a63679386b0cf018429c5861877a0ccc1c3585980be42a409d81870735458e28a9162b07f19cc3045835824615bac19c6830dae42cab5fc09105f260cab55c195031a3712217c4ab085d303660683bd17ad55ee27f957aac4b03b403f54af838603f43b0542985f20a6aa04c65f2812214c32a96ab0d6243eaa04c89d10da1abc38e539b9f063f9c13b8fb8a6df524ca144e2f9c5e3652719c4ff26dd38be717818f1c654dbe20d983e9a63106c10b8d0989fe60fa676cb01155a08ec54c4ce5846a08dc5db48b3ad7e1ab23c6c78d16e208d4591478d847208dc5844789a81203a226dc27b1bd9011e0f3872707c6165404a80ef2c4a3424c1a85370b96171cc2c938f11660eacc2b87170ad61e24454804707e6619491098690ea609f43c581f5038261b2023c0ef2c4a60d429b98591a1222cc0f3872707561c5c2e3809530ae15ac3c488a9008e172c26d83e30b2a112c241878d0cf20a7404c87530f1607d40e181c119e51e360ad986e8f13079c39383ab0bfe1e2420982c304951e269c781e70e4e172c07783e30b2a0fcc89a986519ca0a743c481f5018e0704c36803d02ce428c13d8ea28f130ae414e986501de1e243a7878d01320b6416d803d1a6133962ff84db0cf11e363c687c50f121d3c3c3986501de021414e80990632000403d848308de61840ae8cfc91675894c1a853730b234241f1859511660a7484f867519ca21ec45447c383ea1e2c3e14ce581de011c04c874d0ea61e9c3c581f5037a031c0e181bf0382339409188fd06fe4dbc67681671d560e547654ced99e64e6c67648b3ac4a60d429b9859116661ac454538fa95e059c0ad8ec091671c9c0f398350a6e172c241859507c6589468498350a6e079c39385cb0b8e6164c33804711660a8c089987102b605749c78d44b0e361bc9c78cecb0df059c77148b381de22bc459809924fe1d4c3c581f50386070467981671d95619ec2c81e70e4e60d429b85cb1a1258941f1859530ca619cc3588a930d209f4c36c48319f961aec1a806110b1619e0779625306a14dcc2c80611a120f8c2ca81c103ea1e243a7922110b222a2c32d86502ce056c75a5865b0ce33ba454d86502ce22a2c34c0ef244245243a980c70f1607d2c33c15d1a9d6196696815d19d1618e139826f06be43d2a7ad4f50689618667c8d711aee070427b8810b0bf049409d585da1264b2ac2dc11d02e561660f398350e4e14dc8de85c6b0af0eac0db429584520a52c2ac8270a49614e2e598530b8d60d60f387272ff21c9c0f3983530a716cc29d584d8446189413744cf899e6132127c5fd049d471e8e383189a13613c29b806103165894afc8061031e062c09d812119cb33946845851884213dc2304ce582ce05746724d099a12056c739584f8ac614eac26c5032da5612e250856cb0930ccc1c4584783be0622c22c1e302a15fe62b185caafcb02240438dc69c1b13d427f8e0c8f53085414f87a8aeff05546cd574381120b6414f87bcac4b079c3939742a91f5894a4757519f5e0d2c7fe5743890a12242e5480390061d52b9dc055049a092433a8600adef29cc0f98a5cada304240ea820cad3b1c8c2e5568b84460bd41365651aaca0154069820eac471b8cb02c27301c60542ae8d6df03aa06d2ae5c1090419551e285842908d954be0088017112d5256ad183132929549617991e72109548ea9793b50c0d53ee212970ca9cb01ac0368350a9b71a242c3871aa94b0bf4139549d8b1e588c2b65453874615bc2b9850d084a4a04b7554258d965392127c063049d4b762ac92dca82715bc2b9842d2e194f9e335969ca79719fca6b971117f14dee33f95cf29c14dce34189f7228a21041d788632849370675682a31b814d7e61183bd17e5257e1ed96bb075e257a988c4f303a25dfa930c84f1139497e0e883c3219547563e8916ea28b568c8a89388a1f31b1c2bd934ca1ab19fc36786c70bae45d41ed95a52d7621dc43e81d1060e0c5488a884f0e764c44ac286152d6e13e403784210ec2205c9a684b50945432e07f84f30f7926562e8884510a626542f650c98cfe5fe420983012d7540e6363857b2b193fbeae886549f7f018c6fe4f4d89a64d7a7a2c6c927953c5e30890149d4b0b6caa34e9f8db6432c86e4e858cda31d2733c3a7073a0244a3286772191393614896d89c7301a48ea4e29a1ea09c268ad53308da10ac01b835f04e133ee27e927a93e713c42a4927a93d3043403881e521f1276e04882f501d1270e27b842108bd25fe0e7926092e7) (q (ReplayFast.packedGroup 6 0x656e07d80f732b3364433d8cbcb2af64146ce59558c5209baca3d9471979470ecaa8d8d01a2038c8e18cbd041e0084c83826cb2ab654c65e91c3b28e470c6d659538cf63644ca8cdab32170574c85592bb25609ba8e1d1c31b55651eca3994f9b4e4de40b381d51b21651eca799471b21653e0ad8d8d03c236740f1994d8e3236a2ca3cdab328e366aca5c4771b4965262a88462b28f038c8438d990d4212346d25945ad1602246cb594385620c8aca0c34904d964fe07c8e38b27b4ddcc87c15b1b21561e1078cbca55707840a9529785de4ed4139991d1b25485e087921693e713bc20e84a48cf736ac23f8da10cf636b4ac389f309e263ea4f9c48b1b3e4aac6ca867b1b5a4a5cc87927b13e620346c6911902960d249098d930426097413b95879b36561c6cc54aba956369417e8dad01ce038c38c8da90b2616ec2d9993b9b2205746d354ab85de366417e991280270734035834b001a1d6c89e87990026098a006c00d001e52aac9ccd8d06cb0d946ce593782521b1288ed11d00fd64d693c8dacb267368caa38da0b263056cc7b592f8aa263dac96d90520c264ae3128daab2533694c93c4791b5564968379910b24701c408580e8b2430224171875aa3ff0b6c1708d9923fe365ac8fd37709e213bc27a8da11b4636b4c649546b23b09e46cd835d1b294dc62139370b237049c0a659198d3636b2c7ecd8d309b51e46c7529785ae0b6416d82df1b2e3654c268daca513073c0e592971b19451e3508d988f1304249bb8cbd04fa099e0209908844b099c112822304360b2c1d283992512088c10d83a505a619dc1658d9704ce09a43058037006600bc03a91471b4a044c90796190f1236a46d1850902a636b46c686510aa24e8a8a3c2230066364414e8d9704d20dfc10884f101fa451c6d682e531f9451e111821b059609a48a38daab22b0fcc6cd58fd80de02248d0914f0eb20704c7bc1531b1954ae23f8daa93d313f44f48da893e74aac6ca82db00de124c2458da71b3e106c6cd92132116364c01d8491042609dc6d284f101fe27cca958807101a363c8a78791223209741a4834b1b3a63dc1fa93331b2d4aae33d8dad05fa18941378021211519ee33d99151b1a4aacc7e8d98a557122c6cf84ff255649ec4069119242a364cc8d82ef3231646e6ca82e90c22084c1318d9b069610149458d9cb22b63ec6d6810903aa644c6cc908b003a64540739919a31a645e2028d9ab22b01c48f991fb1b2a38346cb59138d4236b2c88c6a11b494aae2498da70a924aaac87d90f25574aac6c6590f8a9264366d384890a7d642e2498da6b21303e403f590786ba366ac82c3571b35640e210841d1b4211d46cf54f9811253e2c80c27b31ff36ac65e98fd8d4263ee2488da4b1f303fc174827b2af527a627b84f11b46369404989e8a55f000c00792aeb193188c6d55297a6b2363a89dc1bd02a138366d5848b1b3e11fc2488da11c1a184420d913b0916367c04482e900da184444284ff08360d240a58d911b364a5c6ce849108c263246d258f7842a0a7c11f91a122834cdc79147c3a2820f940e187c28c37188430d55b1ab623152606cc0d17aa0ef46054c0d87720edc5e34bc9981a0ee41db8bc8b1eb3cd4688815f1cf563ce5e983bd1811387e0af816502ce387a6d8cdb105460a7c6da4db19b620a847474e69b1e639a425d8da4b1e713042598da2b1e3208c40984a4b1df0d2444258ed8a2611b2c75d3b7276a0b4a00ac01508bd63a67c18fb904f2358226dcdff09b6333aa37d46f1a39639e1db83b917896396c7281f303da2812c72cad503d6282a72dd3e301d1393e72d8ce304f6393ac71c12b0311638654f8a8b15ad546e0f9951b0b55637e1db9080b1bb11bc30057598aee5d62c6dc08d011e615a99dc56326756366375837cb1af03fc3d4536fa6de560ac6ac08d01221c4438982d2b1a70a8c1508e40a8931b24a2458d18cee41faba0c03108d918de36086c30c6d4e063359380ac4f15e4b1353e99e56056c75d4eed807a428a716c32d2e8137669f48e2c8323376477681911c613f4633a909e9bb719cc224982299930cd47e84cc78322376a660ccc119a9330e66398d119860a7c66458d185420a8c692554b8d82552ac67c0cd003a083ac66c3bd22a5632e8a68460b193203ca5758c781b6035c2c958c58772355a902c091011e348a6a1c091011e0e941ce4d2387460e72441c883240a554a663ccc71a460a946a153238ce64c8aae1d5c322e9630e33f89c0b18319cc30058bf8cc615ec41e574d8cc25d32ad5d43b270e211c35a95aab08f00d42b998470ad962f6513893f140959deb3b943ab1771c34c3c5767875a5d9ac5cc4eb09ce10c4250935cb16f0e94c5a82932df562d601c81872dd562ce22084ab257962c6254858f0ad962be2bb857b1495398e33a84571cc562b616998ab820a02c2c54c5df048a45f2c53c45129926104b0484512992610428180ad074a4c4c0c09223036d629632f93bab14715e441e494192825fc2c44c67f311141d683a9388b1431b549dc9632b13f2a945d58237162559c6b42967116ad627611c8a12a25f44bc575589b8d720d02c4cc1812c5d5d9ec1c9766b12f199cb49589581fe0c62c49c2010b8d446e88d85eab11b44a43fe44dd89361274c4684dd2599624610e8fbeb11f199c3348c5ca12f) (ReplayFast.packedGroup 6 0x1eb46cb85750eea36844478dad0a2a143c6d48da303961084065875b0ec244cc8a688172aa605ccc8389c3094e128c1c2860f0c261932447d9011b32366c94983f321420c7a3bac57505d63654c7787ad1b2e085c276879b1b3a01b40938d8f010e031408b85110a16144c6d48da31b5a072c32887610eea205c1bf888f320632f413d8d9b252636622bac12724023684288850b0ae948061758d9531de1eb46cb821709da01b40938d8f010e031408b8c9f323a36b428a850f1b52368c0e5842101961d6c3b088972266453440b860f0c26554c0b989c3094e128c1c2864d8a961934900591d842e13b40938d8f018a51d4308879f29f2203c0e599071b5210842868da2b1df049c9cf8da50a0e140c2ba47ad8f3636743d68d9b06b244ea3d6c4ed01aa1e6c6ce82eb1b2a01b40938d8f010e0314065875f0eb644cc88c914d0f5a36b4c77850b1b421844c83801728ea64046cc99150649641e2768460b1df049c6c78087018a13b41758d9500da032c89987ad1b5a1d6c8a681170066368c14d837f2aa636a42888da10c22108423047ad822e00cc28a8da9215e554a3cdc1271b1e04a408b8033075e1eb43cd9133320e14546d49553070663bac83c7ad0252641c30d8daab20f1a6c3d6479b8f5a63c40938d8f03920bac6ca806d010e04a406280cb0f3613c42778da11b4618acaa3479b82521eb40938d8f0392021c06282eb1b2a01b4c7880cb005a009c0ed84ed01d2641c6d4879b075e00cc6d2920f021a366465e827b0d36182c40498eeb20f13cc27e98fdb2523682c78c027005a076c075939f01d214246d247ad804e00b40ed8dad0f5a03ac9cf80e91b4a141cca658ef852e365a8ffc4ff09f664ca3d6cdad024e363c0e483af05d6365403680870252031408b8033052e365c10b83830f5a0a3c3288da331de47fc06558ef806a009c01681db09da13d425795e71b491eb608b87ad23ff44cc0ba4297853651ec14b42ebb20e0baa31ac62f0c6a1b12857c37f05351de60ed8150874300cc13742eb806609b2062c0c505ae00cc13680c5074236b417599568743031416b803332550e3ea3d90bb0741031616b8d9505d236b434c8d9505c2365c16b803305360ba46d6850f1b46144c6d084210a2a36a401391ff1b4a0b846cb82db1b320b9c6ce80c50182045c01a801f005a0dfcb708395071e363caa987730ef2205ca888d9f215e364c1098019008232f42458daaa3ff0ba46d681db0a1247fac26c1d122760d646ce509b839e072cc7e461d80d201dc2cd855709e64e7c0ed88111042426c9bc80930852142c236984d02a2187400f97c4b09b01a42cd939f03b620bc2a39383829a3632734c4f50a32368c734909b0ca21074c7844a5806e11b4aa398ed09da14446d18dad1b5212946ca82231b2e19446d5847b08fe11cc6d38cbd1b3e4e0c2cd841d31e22242252c5111b5213b46d5847b08fe11cc6d38cbd1b3e4e0c2cd841d0086224492b882304f2204c6c984a5043a19446cb56838c9636aaa95c3372d0521ce27a84ff09f636946d08da3012621ca9cac4f505d61d6a94bcd9d251707346c681c9309949360ed814ca35f13fc3088460a337059c6c845fb84f617ea8b2c60b2a5544d63119546a1374e7c28c8da31cd213bc2924d3185fe042c8d7485f85e64592399c1671b221ccc6ca82bf32023662399c41b09fe182c230914d00de155c3998d9901ee09f46c99379226a0d746ce968b227664846cb473382ce466c6c842bf8cf632f408981db1b2a1ccc13c8d9b1b264e5420282c3057e4932399cd950c16366c843939505da0a746cb885f1a6219446cf84cf1b45005600a81d1038a36746c89915251500569cf84ff00de0b9404480cb10221d8484d8743101e647439986111b2a4ed4aac8d930692010403f92971b1a154400a897e8e67022417284ff323a01bc9cf875f22321d8440781db0e6665246c692971b2a63bc0a8591d80de4e7c3b0880f03b6182c39999491b1a05340a88339323a5c0caaa8d92b1d70bbc19183250a1a42146d191e5100e204cc759919911a365ac75c50d1b464794407874b07524e7c158968b04460ad46c9982700820f2403f8d9d323a0bac6c681cd0e690a36172828ca10b182c8428d9505de55641928323075263ac33a864b06e6366a842c60b0c2236b428a9084aa5718449db8d94a73f03e407e995883b7076c6d0939f2a5632f29cfd39f329d64362398daaa73f076c6d091c388f636aa0edd9631b4a470c6ca806d037a039407184f1321a36340f081db03c607546ce8d8f1b523644173808701fa1d6c8a6939f0a8a369cc8c8dad238a118420d8dab090e367ac8cd919328d4e7e8e18d95321a36340f08d9d05ce06f40ed8d8f010e658c6d281d51b2203f403684f10eb6453407280e3273d6466cb18da509e264346c681db1b1e021c0de91c31b2a01b40ea8d9101fa07846ce82e70eb645340f18da901ca038ccb58da70a8a4e7e231939f0c166462cb4d96b1979659e8ef8d96b21b65a46c8815b197a659cc86596b892636aacb4d9631b4a13c48e18d950cf6074c0ec81d7197a363c6d48d9d01f215444455967b2c6369427891c31b2a15240ae8d910cf6074c0eb8cbd1b1e367407c888ab2c736accb18491197965962468da6b2c736ac246994eb2c3056c6c6595f84520a6acaec37f02e9))))) (q (q (q (ReplayFast.packedGroup 6 0x11941a4834b1b2236741fc810f07ae05f41024171802e363c019808902e2365a232c12d1b320bccc78807d1b1a073c3ba8da10aa2031408b913d02b65dfc1a58cbd1a623672096c07d1b1a04b4ca98cbc825b656c03e8d8d039e1dd46d08551002e363c062803304f6049c3088dad1b5604b40448d9705f205c60c3829a825b01f46c680c5039e366c3ba8da10aa2045c89e815b26f20d241a58d911b3a0fd48e84127a5aa54bc232401782e2367401680171b32049c01381db32b6184c074807d0eea36846c6812d09e227a40ba412d82e2367400b8d99024e076ccad807d1b1a071c043806b018a045c3ac87710c9a021c0968d9500fa36340e380171b32656c2ba860b0eea36840628117227a224c2a4827b32d2369a0b8c0171b3204b46ca807d1b1a0d2c0b84017802e36b403e8d8d004e00b40ed82f331e21d5c309c0171b5a01f46c681c7010e1dd46d0806b018a13b428785150ec2368c6d4880f0c4d15d600b8dad00fa36340e380870eea368403580c51b32656c3098761101e15d428785151b4636a4313c4210aa2117a2bac1db002e36b46cc8127005a009c2ba46139b32049c00b8dad004e00b40ed84ed0aeb48a407442bfa4f236a20b8c12732b600cc15f91c302e242bc6cb42bf8eea368403e8d8d004e00b40ed84ed09e203a46d2810d02eb4ddc3134127802e36b40968d9500fa36340e380c5022e0bfc17c8d9d1b2e0e0c0938174802f04b46ca807d1b1a071c3ba8da1018a184427f8017057e3664cad8613101632f41a5888f1b390afe00b87751b4204b46ca807d1b1a071c08b82ed05e2365c6ce838306960afc44240178eea36840968d950c2201f46c68117004e00b40ed8575002e03ac9cf995b04ea03a46d28d990696141c2818d9d1b3636a46d183f324b2220a00bc7751b4213fc0968d950c2201f46c681c7010e01ac062875f0ec24464407880b23fe3664c809475002e051423251ff80fa36340968d951016366c1a58d9d0aea076c4e1480b8eea368427f807d1b1a071c062808700d61d84407875f223204b46ca861105d515d63ba8da109fe04b46ca861100fa36340e3808700d603141a4827507431d7c3b09119101e0bae131801708c109d63ba8da100fa363408b8027005a076c075939f01d2369428385031b52202c6d1412d806615d4096995b2a5a3662096c16f0aea04b4019827505ea0bec1778d971b3a366417591c284eb15d41d0412d8eea368403e803309fe36b417e8275067204b22bac0330aea0becc82826c8aeb01f40b79821006636ac2ba939f32b636946cc918305de1244952833906d632f420280f51b2115d66d5861f006a007c013802d006615d46cc97c5230515d66ce8dab0c4a36b42ba87751b4213fc8e18d9702e20dfcac941718eea368403e8d8d010e071c08b80c5227a15246d385511b5201ac3af84150eb21dc496283c702e236441f1818b2449470e3ba8da100fa363404381c7022e031489e85491b4e15446d4806b0ebe10543ac8771250e0e0c91f818b258a0f8c9128d908aeb1dd46d08dad09fe01f46c681c7010e01ac0628117069215d46cc995b2d161d646cb8771070605d2706c5051b49270e1f983de911f0bc417b8d991b2e656c13d94f88f5b13d4c648dac8f3701f46c68027005a076c93f81131b3a47cc1a58d948eef1ddc03f477984f617ec3bbc00704b91dd603e8d8d0eea32f48e193788eeb19ec23e993a8ed31da4a2c475781d2648c0878627b21e32f22bac2ef00666502175c34904e1049e3bb84150f5e1dcc3cc821706960a2c12e830b247d01f6175807d1b5a0bf46ca812705f2365c00f80d305e636641c2910f06921de21c2c27b2b0d049e175807d1b5a049c6c782ff1b3a0be46cb8383070a045c15fc7570f2d01f61c282eb024e363c0438129018a15d46cc82ed05de365c6ca877500fa383465e8dab057e189c6d042bf9b2a01b427f8759273e03d46d282bf1b2101f63ba879705d615d46cc82ef1b2a01b40938d8f05da365c10b8385010e03148ff87590f363684a3a8e0d00fa32f23cdc2eb01ce00d42364775824e363c17585751b320bc46ce82ed1b2e0e0c1c281170eaf1dc40ba45758aea36546cd835d0ef115d6c80857509ea13fcc7e461bb24e36822bad95b0aea63fa309c6a131f636aa2bac385024e363c04380c505d6039c01a81db0aea36843089299112515d6236860b0ead0e1617580e701a6049c6c78129018a00d4013802d0176072c0df81c91b5236446ce908f0cf64e5c17d8dad197a36646ca827b070a55ec6d043859b56189c23642eb805a009c0ed838501d20bac6c893770aea36b490b914685d715d46d6802d004e076c175850109ea21cc6d48da51b326494af393a68c1f183c6d142eb824e363c0df86131b42186c6d182eb0c1f182caa342eb85d6365403681271b1e021c062802d004e076c1c280e901d6032c899860f0f36367408b88930c9b0d24cae83e08c2715d46d6860f005a009c0ed838501d203ac3cd8d9d05d636540938d8f018a184427f864d1b2206fc309464d81d619ecabd8cbc8c37128409385728c27021c4498349245d183e016802703b60e14074879b1b3a0bac6ca85751b5a64046cc8d9b06b20fccbcc4575870a36ac094861b0d350e163cd8d9d05d6365403681271b1e021c09480c5022e327c06a84ed31de) (q (ReplayFast.packedGroup 6 0x14346d480151b2e51ac313c3250c3b4a6c6cd461389da368403e83d7197a03146d2939f25921cb46d694751b2a36ac25098eb0a2d119e3098d9c80fb189c6ca807d241636b430884671b411296c988d9088cf189c6ca8dab00fa482c6d682e908f211ec2398da51b3e119c0ed807723f6365c6d3860b2a8e36940ed8e690b2a169c1068d9088cf14442858da91b46022c252407d8c4e365423392911b5a18446d08dab07ae32f423d8da702ce01f2233c6271b2a182c6d581db063603146d2864d1b4201dc2338d9701120b842528da90a225d0407444a588e6367c23d8da707ae32f484d861c88cf36ac239807707ae00340ed82b123f6019423384a5213119363138d950c1618443498dac8c4f182c6d582ef276a4edcaac86271b4a4a9419183a905a619d4b41848d21c5189e3058dab276e365c0ed86931b5a0bbca2186271b420f5c65e8015210a36a2313c2ef05d6383230fd0f504dd184e1fc8d9080af015c10743d787ae36aa2bacd991b26153e176994288cb0b7c3ad445b86460a7414643d78cf6364403d990b1b190e860c48d8e870313c492742579b42365416d806f273e13b400681db0d4236b428785151b4636a4045842121361d7c408875b22321d0c8a68dab08be64bc2a2834904ae369a1b2cdad0a1e368c28a8da90842022c108806f273e13b400681db193e094c10d82231b26365c16c829f07421d7c3ad93ad0f5e45349b3845f08c2194cc97854f0a96154435e8d8d07020d921d0d289039e0744c9c42eb9b561294caa42619b360d74cb0425584f60b6ccad80690c164abc3d6881082e30b7ccad81711b2a6404abd4171aaa20d749bc40c59b5665946d58491197a03148cd412d85fa1894a2140c5891a369c33d8cbd001a076c2ab814d26f101f6c8b8d9080f7003492640178ff6646421084fb2252459423040138226217a006c7751b42005c6c7800d09fa13dc1c28da8801b00341308d90801b1dd46d084651b2a00b401382551b5a00346d48f611b320bac33d8cbd1d4a182c03e8d8d018a01ac03d8013025a05c493481cd24f23672175c2551b5a11946ca800d1b52009c01682611b2219ec7b08cbd04f63662130c07d1b1a056cca88cbc84ab01f46c6801f04aa36641308d9102b642b465e4261802600346d482551b3201ec03e8d8d08ca365409680c50eea3684308857484ab1dd46d084651b2a18440068da9002604b403d807d1b1a0314013802d3202049c0e08d910cf64b1c65e98f91b49004e03d84651b2a00346d480171b1e01f46c680c5022e15ac6d1808b04aa004c6d682ff1b3a07348f5401384aa005c6c7800d1b5215ac6d1807b08ca36543ba8da100fa3634062861100264e8c6ce865105ee365a12ac0e700f600346d4807d1b1a045c05d939f32b636946cc879b05e60bb40a38dad1b2e1d94409861280f711946ca800d1b521dd46d0807b273e656c0968da51b32039c3cd82f305da36b46cb861128b2537c309407b8eea368403e8d8d0a92369c2328d95001a36a4013802d00f607040e68d911b3a19ec2db8275197a36b412a92c71b4a63e46cc939307f251b212ac0e7244501ee2328d950eea368403d8d9d04aa0bc417b82ff1b32365c6d68089042e1844c80947e84ab187c03e8d8d08ca36541308d9b069201ec6ce87751b4215246d3800d1b52005c6c7806b018a076c3ac914f05d60e8412a845b1b320fcc99983d71b2e0dfc8d0829d0641116e13d9968874311946ca80171b1e01f46c6806b018a00cca7c88971b2e084c1ca90bf2666364c9c6829d07c61ef46cc42eb8c161844c9a4261801a36a413083a11b5a05c428a91c505d501ee3ba8da100fa36342a48da708ca365403580c5069609840b8875b0eb21d1c3cc82eb08b636ac03d82578eee189a03dc4651b2a01f46c6806b022e095c397807b32d10bae03e8d8d018a01ac3ad8799229a11946ca877505d63682313c49319790e862328d950eea368403e8d8d00d6031430883a10c3f00346d480170c3e363a130c00d1b52005c6c782610c3f022c1c2c56b1b45098630f8d9901a611946ca807d1b1a01ac062801f0eb61e641308dad05f2365c1c2910e84c31dd46d080c50c226404130461f88ca36543ba8da100fa363403580c505e60bb46d68d970c220224888945888cb00346d4846505ea365c17e8dad011203141778d9932b601f46c6806b05f636740e68761102e184e00b8d8f0eea36842b5888d1b45119601a801f004e00b4019826d04de5f1430f8daa84eb1454911412d804e00b40ed80eb273e03a42838da4801b00cc0068d95025a0becca0800d1b2a04b417d807d1b1a073c3ba8da10aa2005c6c780c5022e09d489e80891b2e0e54ac94275806609d2096c00d1b2a00cc6ce812d08ca656c6cc82ef04eb09d4305826e88cb36743ba8da1022e01f46c6812d12fe1d9c0068d95039e154403580c5227a64846cb82f502e104b60068d95069201f46c68033295609b2006c07d1b1a00341a586271b3900360968d990eea36842328dad0c22184c03e8d8d039e1544062811704ea003489e4627825a36643ba8da108ca36b4308861303b60d244e18d9a8c271dd46d0807d1b1a045c17682f11b2e36741a5876912fd15d60098d9d1b360fcc8c64465825a366403e8d8d039e1dd46d08551002e363c062811703b60bccc788171227a) (ReplayFast.packedGroup 6 0x1ec6c68d9d039a01f43ad879910221d0c0018d9506961de2001c00300f636346ce81cd07ae32f4034801501d601f4408874301a600340ed99311b2255940648d9280fb000c6ce807b1b1a005406980cf001a0224045800f1b2e368c03e8d93043a3efc6cf8217025a1d0c89582252aca3652112c34b04b9085e00a80d307ae32f413d826d1b2904b600a83d7197a00340ed825726ee129203ec00300f636346ce83d7197a09f403e8d950696237203ed94500073674001807d1b2903263c4801480fb01ec6c6801507ae32f403e80c59b32043cc87407d80fa02246cb807b1b1a00541eb8cbd327a36ac09693b680fb01ec6c681cd002a03ac06983d7197a01a4408875b0e864534062807d019236646cf825704fa36ac6c99471275636843058380819301ec6c681cd07ae32f4034801501d620443a180cf019a003428c807d1b3204546cd835506be03243c48d928193086c9b8407d802a0f5c65e810f0449000e1a4807b1b1a36740e6801501d60f5c65e937902b636449bb810f1b3209ec03e8d9f08e2368410b8003001e4a9c2fd407d8086095c71c8743001e44ac12e40178c16118a00ac01704aa369403e8da100ee005403d8d8d039a071c0e78d9d1b1e36a4047908f3225005e064807d1b42005400b8d9505b60f5c65e827b32b60a2c6cf80431c724abc045860e851701f4c868da084af010cc84425580fa186a064c3d7197a01ec9bc807d1b4211c46cf994b07ae32f402180c900fa368400a80171b2a09ec27799091b461d0c12a954682830d2400681db028263da0b8c00d03b6050c9c1407d818a116400a80171b2a0b6c1eb8cbd04f6656c0ed98f904ae13c46d6947d0c1601f46cb809105f203a40398d8d02e2229410bc0690eb638e49348799000e051412e4171839a085c6ce407d802e36541eb8cbd002a09ec16d84f132b651f430598f91b5a116412b800d00fa367417f8171042e3634950808f1b1e072c8dd8da8842f073c15f4171802e365410b808909e20f5c65e801505b609eccad8069001a076c3ad92690f3209740a2938280fb005c6ca8217011213c41eb8cbd002a0b6c13d995b00d200340ed928b0eb61e64326825c802f005403e82fd1b5a644403e82fb1b3a0bd46cb82fd1b5a0b5c00a995b07ae32f41458d93002e36ac6cd8479091a120c6d08da71b3e1ccc0b8401785ea365c04482fb1b3a0bf46d682d732b60f5c65e8dab08f2120c6d08d9f09fe010c03f8e390e8607440e480171b520e146c7428b811201a4020827d053e085403f87430e921e9c3e2936723420c641da8681102101f603e80c5818a369203ecdab002a01f4096c625322501f61458da1002a0c040ed914704de0d94a2140159b3236ac00a812d1b4a01f46ca82ef051718a4175407d825a36946cc801500ee076c1d0807d09ea13bc6d68da305e6024c074407d8742366400a807703b601f46d682f327b203a203ecd9900fa0a2c6cb82e1025a36949cf83d7197a01a422d80890eb61e64a2c83490742005403b800d03b60a346d1809301d20bc43138d9c851b366403e828b1b2e0b840968da5273e0f5c65e806908b602243ad879928b21d7c3d78217051a1944178828f077a367222dcd9b1b324a0c94b43a18516365c10b82e107ae32f46cd812d1b4a4e7c6cc801500d2039c27685110a16144c6d48da31b5a0a34c2681cf1b190a36044875f0f5e116a145c3d7197a0a2c13c8574851704b46d2939f1b32005403b807d03b6366c14691fb051613b4288850b0a26364c6d48da31b5a084c045947705d244642338896851b366c0968da5273e366400a807700fa36ac1eb8cbd00d2076c6cb808905c220243cc911907420a3407484ed0a221d7c6d48467b09a51846c6428d9b2e024c47f828d1b450e866cb8089273e0f5c65e806905e60bc46d68d9d252e4e52146c6231b5a1944482428b8a9e3662096cd991b5611e400ac0c5002a368403e81db1b4a0a2c6d1812d1b2e02448fd91f31b2a18740398d8d07ae32f4146873505ce0e82146c1c1039a119a096cda100fa0f5c65e8da50516368c8f2880d22320a340968d9505c251643098735069244ec6c6412d9b4201f41eb8cbd1b4a0a2c6d191e5100e204c00a8dab03b604b44468dac851b0a2c6d18da11b4a0a348c48d94851b01f41eb8cbd23ca201c8a7821705c21cd49058dad252e0a3417891c0851736846d284f107ae32f49cf801500d200340ed809323e63654145861d1b2e0c9490582f11b5a367494b99210f322214326c3490c4f0d2cc7b461d83b6522c8fd428b802a076c04991f31b2a368403e828b1b5a0bcc07480731b1a659c309c4f107ae32f49cf80691b360fcc6ce9297069664843cc9458851713c41eb8cbd273e01a400681db05d20a2c13c8d931b3610141f98d911b3a070c2a78d9732421e64442834932610e86c8a8d9c85170f5c65e939f2af50986b45910705a508961308d90802b36840738015064613b407383d7197a01a400681db053a184c38a8325056a0b0c6cb8d930112085413c8d951b36421c1f98d910376367407a81c304c20b8c3af955923061ebc112828b0741184e0738626802b01f46d083d7197a03146d280152522482c2878da323ca203c3a599090082364c161861c802b13b46d083d7197a01f40628da5273e1cb496480e71b5a51d46ca86131b46))) (q (ReplayFast.packedGroup 6 0x5c0cac44ff9866a412a7e9c18107353d9e09797629e071b1c3518e0d26991a8e386917510fa1cec0f4857f2b4a53c435186ad0d062ee444087f9075e1a2c34486eb128a25247818b912bb20edc1f686e7170652bc19a88271ece15ec1be8a3306d206041c74f6781fa16542924f038e1a45d443e873b03d215fca7886a30d5a14643938f032ff13c3e2ed917c9e0707a42db8201146615ec6fbd0e717391a8e1d78df717221c9c555830d1e062c6410083a9146615ec8388b9c83d33c3c3938b911bee07a20f8c68307b507a63518f0f0e462ef43678727172207a41f596bd0fe507a63518f0f0e462ef43678727172216544a2894907ce1fcc3f781f103d221e483486f10e3a1c7c344868b105d1a8e3518b9d1e1e1c8c5de872717221c4c1d795d9076e2e0c19a839b0c4e060451946a39e1e1c8c5de86cf0e4e2e443518aab06261bbc43e88810e761fe435685192caa3c3c3938b9115560c4c3918bbd0d9e3d9c8d48f0f0e4e2e4455583130e462ef436786ef0d4621f439d86ad2d761a2c34484b10b2a25144a48fd29ecf3c3c3938b9115560c4c3918bbd0d9e1ce2351cf670d461a7c2588f0f0e462ef43678727172216544a289490dde0f6cad28881077613cc3fc83ed1fa703f4c2a94ae9ecf3c3c3918bbd2b121b3c3938b9115560c4c377887d11021cec3fc86ab2f2646643418b7517062ee47a2c3352e053c3e2b18ea50b853c16a4a8aaa9e070c04186841307522c62754d73315553a9629c84cf0ad93a36a8a8b189cd319dc9824e618b9e5cf2706c65d0cd6427c58c4dff8aba5e526fbc313155536c63218f929b5b19acb7f4dab8cbe5e422fbc2210bee4b2a6c6c5ed27e236326d4c67f0d0632726d3d3e91aad369679d8ec702b6358a6d1c6730956110c2744da18bae1a3430b4d9f812e15ec83982ae8d7b0c3435e4d9d874e0604b824d9b8b9e526493095049b33199c33f95cf2875365ea0186a486cb1a0c1b24401835a10041044d958112457a3d6c7ad1b6236ca6c9c10f041936460a2835082d305140b44d8f8b0615526c6c32d068936062bc94069a6358fc4fb4cddac7e4e22666c2392c7e24fa65ec36b06da0bec30f4c9f9e223a740ad8d3497a356b441f49e98afe15ba4e1c239120925fe432884d2e79200e02484351006026a482c6cb2ef523fe337823b108217be3e485ee914b08e45474897a7c21bca449c431025e4e12447c0c50c7122362ac94fe910b0edc8b848839eae3ddc1a58e9090e704e429b96da90bf06041f0481782b60574666480b89da1794861945c90130cb4bcd47c58c4a52923d7c449307d1eb604a8db11d1a0a9475447a7ae224544a1d479f8e4e4be23cdc67f2ea51e261c187a88ef303949d24777836e01640da477580be016c0dc476b819a035c10547698cae4f3c1c347678d3a49741cc476580b258723acc1030eaf01640584169826605a43b593ea8e93472c5e842b38302507c15998568e671644bf1472d8e5a1ccc68782791e1d1cce13e82771a191cb67828d0b04f63c0a35ec66b0d0654f4aad467ba62a1812329c51f0d49193642087c9287a17b2313c66921f1188e3308f448c3b1b2c840461b9f9a3e6c13c8d8a8c27114c29f460f83d604ccae045fb8af61c3a2bac1eb2619153e37981690e7a21fa285d7470d4d13b601a8023027512965ae851f16951206049850d272100360068dff1bca0a7c6fb44678e221c5420744659d7e397c0ab8d5a88c71a847fc445b9cc2116c712816519e1116e0af815919b90f5e39383ab26590ed66c08d850e32359a1d0c6e5070b51e41b543658cce173c35294210bd50d7e9c798f4869f1b3c29d853f0aae10c4b3b4319865660ba17ec2a724720d0217ac65f2de90bae33e86a485c30cd40b842bf8cea181a147c29d2db10a3609794ec85174254b544171874e05c212ac43109426102112c3bd0666085e0a2855d069d076e144986082eb14ec240853e82e34c4cb168df32de505060f28592825b19dcb6c40c98cee5f32062c6c30d7e0da203ec4f303a2204203dc0fb08c900561d58412801b00347e982a31ee5003615282a11ecd001e07e92a2800701ec6c683d7197a643c0018015021e366416e8d9d05b2365c16f8dad05b664b46ca4003802a000cc8f800307ae003400a8115000e186a006c003000e368400a80d501a6076c08988731b4a36b42778da3085249bc6d5400780f6363400a83d709e205d2001c0071b2a000c03d8d8d07ae32f40ad8d9b1b220d5c924400780f636340038d93042601f40068743225609746cd8003002a03ac1eb8cbd00d2056c0a08d9110220fd4062400d800e364c1eb8cbd008201f403d8d8d002a056c6c8990926ed001e03e807b1b1a005406783d7197a00340ad8d9126ee03243a182571b3e001c3cf8799101e04b4044808b1b2e62446d1412d87ae32f400a807b1b1a056c6c8937704ae367c9bc80eb00d21d6c0b884711b42499cc84400780fa005403d8d8d07ae32f40ad8d9126ee03243a180070006366c1fa937904ba0d248e88daa800f0f5c65e80073211032600183d7197a01ec6c68d9b02b636441fa807d002a03ac034912b018a20440a081c7221e363c6cb839524d903160448087001e365c6c7951d04b901f603d8d8d002a0f5c65e827b0189000e03d8d8d002a0f5c65e80c5002a03ac1eb8cbd00d2) (q (ReplayFast.packedGroup 6 0xc4c93852978a3e1ab2949c6c729d14a463229490a30f0edc8c3528b9efe3f8c13b8fb49b2b03ec6ca525d81e64972944ce1f02c633460ae8cd0a50f0c4c509518787d2461c8ba52838cbe07a293fc02d027549ee110824ca4f319fc32f93d0a4df199c4e15269b0265c82933c47931b9202611c88088f1303dc3c452618392071c765525d896e13bc3ca5259a882308a927cc110af2291a926c1ef2fe138ee71d8ed91d0d49263618cbca47f0cb4912c2391769482e36183392e41480616593b71a7d47fe3338ae2a3ef123c27551f383e607ac52551eb85ce0b8c7ce51df831a5fc28e8c129255545c61de9170a38b0ef486e51c38862278a8e0c66b2e2d368636b8da0a3431b64b23519b8956611a8c4c6e52c45460e1d596c4a2cb197cba742a98cca0aa28afc6673065443e0ec929e972300cc5c851078ce64c82870c5e72cf942be2b190e689ef13dca6049f3896627ca832c72731253d36278927a9d5302348fb4e8d807a5892732c5031e9933ee28791de93b7151467d403180ea276a012c03100491d660d587589c0f0214bf24d6d80e260f268cc3a730212ef61d49826977319847324bb58cc25d225d7c6612ebd2e9e36592e2973b07640a64b91803e5fa25c1c6652e952dd6337956e9633056468c4025803a0092519c577263925261d196ea928b092c11646a382064b322d8c05f21c116bec33813a87e30fc41fd871685f30be497745818aca1c8c2e14435827204dca9a43b385f609ca0f4cba70d462ef40f48baf0ab21b4c1d9858117390ece3518bbd0da607a45d785590dda21dc3be887f107616bc51983b3177222043fc8435172216c44a285190b4a111ca648e8c928b07a45d786a3177a156436986ed10ee1df443f883b0b5e28cc1d98bb90b621c3421a8ea9172116c63518bbd220e4eea2d7c1e9175e1a8c5de8559086a2e442bc81ef305616c42bf851f0ade2e740b784472d190ece3518bbd0da607a45d7855916ea2e0c1d985818aee5eba1d9c6a3177a1b4c0f48baf0ab21bb444087f9086a2e445ce83b30a32111ca64910e87672e7421a8b910d462ef436981e9175e156437688810ff221fc41d887d0e7625148328b19015a252422398412992582424781f328a242f42468d6d0b5e07441d98e070b0250724a4c6a3177a1b4c0f48baf0ab21bb443e873b086a2e448328b1911021fe443f883b0e7a252421894c902ea04bc0f99451217a05b48d485af03a20ecc02183130b0238e25bac6a3177a1b4c0f48baf0ab21bb443e873b10ee21041d396d916ea2e7433b80ad314e2ed4ac485cf13ee553c117843105aa42bc782c3010a321ab25bac6a3177a1b4c0f48baf0ab21bb443f883b0b5315dc28f85a9155715fc98946a38d4607a45d78577287e2e72351caab16ea19a4ac48b9d03d22ebc7828bb90d261a0c36b8ba70b061a8c324905c9e0b1c44a854b75974e2aac5ba8f050e22610a782c6d903d22ebc2c186a317721a4c3419725197243ea5bac1e9175e160c5ba843517222ed40f9901e936b160c4da4aab83d22ebca1f8b9d0a3e19a42bb84351722159c5558f050e052aae21a8b910c922aac5da83130d924d4a770c3b1210d37de4a596d896eb37dc5d3494b8cee51924a3c4312a4d20c618996a4886b07a45d78ba70ab62e9c36c81e9175e160c3518435177a22544188b75077a2e0c4a38579262628ca4a3c1e9175e2e9c2c18435177a440436388390d3e5632418c435177a07a45d78ba70b0620c45ce91010d062ee436c86ed10ee1b1c3519107107a07a45d78947129615e4519856d2ffe57f425595352f8910d67708b7521c62e9c36c81e9175e160c21a4ee1974e1b640f48baf0b061a8c1a481450ade4d647708ee70e02502a8a7c3af0ed9451e25097daa27b61240b7856e8a9f05142a7513b8b0663322aac1450aa944463418d96a21f5bb458c5107ab1219a4aed8b9ca17f1edc15750afa9925b6284dc5791059045605081149e07127c92d849c9bef07a42ad8bae914703442c9483183d22ebc2bb851f10711a8e0f48ba7175e251c4a584350d462ef429d853921ce0184225843d173a5624b86851f0ae660cc0ef81231772164ca9a86470a2a1444ae4465383b220c22aac3bd0666228a21ac567177a155435b85350a6607a45d7855b0de221fc41d8877108244044a289490d0637dc5dc870d0aee2e74aed8bb50bda553c02784350ffa1cac1188aaa8aab07a45d7855b0ace2ef4378887f107643bc5198875105244044a3894b0aaa154c5ba84590d062ee4a958df70aee2e7422395fd0a7e04dca9a86529bef07a45d791010b521a7c9dd46a383d22ebc2ac94ff10fe20ec35185a90aee37da351c1e9175e147c6fb4653af0a21ca30cc6690ca507a65d386a3177a186485b8649176a2aac8788bb903d215fc84d461983d215fc3518bbd0dc62ee4a4c889b109a1a0c3498f03174e1b945ba86cd0ad22aac12d908f0c322ed43248eeb0a92416a782c6e50dc657647828bb8a1371b74847c68313be5262843c3330ed9421636c83b72332524c38f508189b25c32839c8410b9a17aa781c6a3177a07a40f18565029a048429d4ca18e4e0eac65083d69c1b4df437746a383d215fc8ba94f110ee1a8c7818b83076e2e443638e0d10793c0e35181e90afe56943418bb929e245d443c86c71e062e44aec8335105a) (ReplayFast.packedGroup 6 0x1d4038854d01be033c19281ad11c601cc1898db506fa39c4a37896330c939c606e80cf041a254c1024db58a9a01d403880df019e0c94a408d3e9aeb0ebc8254d3d80ee01d40388d3d09fa34da533c08b010e39c24ebc0b3036523ce33a907e8a9b04d46da854d0ad224222a6c8f30a9a23ec6da8647121126ce32288fa91e723cc06f807700ea18ec070869891e723ec2a6cfa111f2153447989b313ae037c30580e10d36037406786e5216e1a0c1068f5493af153406f860b01c21a6c03a807313ae299c6ba8ea70c223baa6bac0df01ba0f7c038815f0a9252cc6b54a6780ee01cc0388d7502be3b5a4d9c0df019e0c942a688e300ee01cc0389865093a1b5c341866707ca299a479cdb5121115366da854d121122ae03980711c3e339c0ac8cd48a9b3e840d688e301ba033c37e88f90b9e3b24468904731a20814455940503d623cc4d988ed0ab61532764c66701be033c19288e300ee01cc03894f31d92619490387f10a32210424b84312a9d411e4748fa111f2240433386c900ee01c433e934d10c61a9428c84970862574c25a935a9f4336d47d0864912113e8603b8071282d3b26471807300e20c3cc3295149d830ec4c0490629b6b63640d649f580ea01c413e82771a7527463258d3e92d31b444b449ab90821f24c4d893e930b1744377938710ee470c43a49698cbe19f4706495d9b6a3b324abc3ad015a19dc16a4953875a19d4af2492b8aa23ad2493c5b7283d06b64ab88e300e601c40d6894d123e116c9c7812f1c5a26144958969124e2742495c07500e60d9cb1d83af240627d2493c8e301be03741a483b907be24aa0d6c07300e206b41af891f8ac604d20d6c0df01ba033c03a8073041a158c0d6834907be247c306c60d1d81247e06f80dd035a0d241ef88e300e601c4c6283b902be3aea0d6c0dd019e08140398071041a158c22d819f035a04bc0f388e31356249c3678e2d12a6247c19493fd0aba25724d5c0dd019e01cc106856303ce01d41b397b3075e14e4873963b0862112c3678ec90aba271c7d089aa9d934c3c471492b80e624ac75d85491ffd255e4ab8d552cba5eca4d3d0471ef124ae03b807500e624aa4c7c6e30e0d258e2b2813492af255c32380df01c21a6c0678325131e258c46d868329a63fa24c7c8e312ae191c06f80dd07be038434d80cf064a0ee403b807500e23f648018ffd1aae3eac1898309062e55ea495d7511d91238e4c780df019e01d4038801b005224ac4d389570c92238c192899f849a521a4abd089026924ae826899f131e037c067807500e601c447183252c6a521c43b8875045e1f24834892b12ae0d9c1d795a2925758cc495504da09a263c06f80cf00ea01c447183252fa5413606f80cf003600a432288e3064a09344c7807500e2521a823c6111f09275e03b8075208d0bae32f82ea931f04d44eb898f06f9412613e8d3a933736d4765498f81c2037c03b807321e215a44cf869b0dae1a0c4c790491dca15444cd905a93af038406f807700e6263c9c189a721e241344cf869b0a8a151c4eb53838aba263a826c98f01c2037c878899f0d361a0c36c807700e6266c82685491dd5266e324899b211e238a9bfc1fd2f6118f60309722852b1b141cb82948c6f1b0c360863d2e6e18da9bec67d097f12fc35253778ace43da9add43b26b65e5a6ecd671313d06466ec8191032a06346e1531d8f760aa282acf530b4e41528c5c4c10092106c1c0988d086d3746042808b1ba140de33f9408a0630e941cc46518ca227ca04ec4ef096e14948c5809c9be30224042808b1be140be2b185409fdb15242a38fec9b6b36d42a88547205d36d68188549206d36be6da8e7901e236ba6dac0fb01de36d2317cebf0c5e3aba75ec5451d7918be3508ec68c5b409c3508fe28c4b015410780d327564ddc10d862f0c4a18b4b9d462fa63a11fc317531daca2015410780d32756086c98e824c8c5f015410780d327564ddc10d862f2e754de654c830f15b94dde02a821b089609329b8c4ef01954d9e2e581d90b854d4e3778877222a383414f8656a69b210488a883d287612e4ac2532d8da24dfa994c05b04994c862bb966a91470354451531f9aa61a846be4e6d9cda06fc0e38e769cdb53647364f5182be3d4278ac15f1e294c763229540a5cb143c25751e9812255ca835c08723d10e4e0ee839331c512fe25f84b30ca9419e833906b2bc50bd687692e505e94c360e281cf1d0d4be697c8f4b0b365bf297cc59d2df93c5e8168f171f714b8ec698002a5ab10ecbf752c581120b643ad4def811202146f7517ba2f60a0a957d5950af24ca2901d2032b454aae2a285471d91139e273931f09c54a8ebb88b630cca326a94fc4ed2afd299e28c8d9686b7299c1ad4d01aac6437a533c3ad1a02299c1d28a53146a10c450986691012112c53e52878cd2221a680c3ad253e29f41d68a35074a294c1d48a5f142634043e487f1250e466294fc45106b74fd4951835b253e0ea41d68a5f146a0e9452992872b824a9e097933ea5474a7c1d483ad14be28d41d28a5314fa284c68087c90fe24a1c1f6494182de25021adc3ad146a0e9452986cb186a299c1ad8a7d0cda1c3c3e88d0114250d6e1d68a67186a4a7c53b8a350d9619a428f835b2543155c87b529f875a0ea494cca5f03e629da923c6c9248d425e3649096a4e3)))) (q (q (ReplayFast.packedGroup 6 0x249e00d92d2923f006c985491d80364b1a488c01b241d03a600d80e89213006c8374039803600e2480d115109523ee18988f983d60fb2476c671302923a6a3986a491bf07ac099948891b70f9c1428301089d233646694e091ab19dc05682d291a31cec33389950d4d233698e8846918b02dca1388b580b214fa40bc5150b251cb6493853a86af218c8e04135867a04ea03ad5152e6a4702039c5650b8d01c628e993e80cf074c0cf820480570d5cb454029821e5662013d9370299006e48f8029026a00ac033801b004e01c409d820101c25a72038c91f0a7500a6015891f00ce1c9438186e3026a00a403a807300e2009c00d85390a7604ec1d595e504024194b4e857f0a3243dc3968d3f1ce20b3c02388171b7d1cb647d915f11f100a6033802b0e4a00a203bc41b12f100ae09a872d025e00ac484807700ce01d403988b503ce10141fc836711b623b42a7c55d0a9d22d6015856300ce1c9c4848077060201cc038835f0b964a6c28c865d2a921574476472d80e601c409a8911026a00ac484807700ce101403980710ac623b42ae8cde81bf04bca7e407780ce01cc0388027003601dc48f845b06be1cb409d4077916a037c015890906f2247c46a807700e2126c21881350a5623a422588f92c2e234447d48b581be123445a81350056242403383ab0e4e08048328119082522d606f8027003604ec2418540823315fca8b40df8056235403b807101be247c24e40df918a00ac45a88db119a019c48089b30cea1b4437788770f92247446f80df213e046248ec67500ce0ea41bf916f045e56e41664901918a00ac45a88db005623e432588d18dce037c46f86c70d9e261448048cd91a2247c03b8071092e4f9c22588f8918b22d4015807700e2247c24b844b00e201dc24b84310daa1bbc43b884111f250ec48048b7a0223ed43089026916b00ac48448af8e4e0eac89c48ab8cbe5bba396c20102690c462bf906481bf019c03a8073066a0f241b8402b805604d206ec3790819033e12d95308053006c014891d049100ae03a80710052006c188802b0492037c06783231a7e037445588cc81bb0374097872d115e22d49f3933b11891cb609780290036092406f80cf0646019c10085630e59037603a80710052006c12480df019e0c8c69f80dd1157019c10087270ac606b62e580e1890614e206ec0290036092401388af027622d411a88aa8057019c84f80670e4e22dc48e807500e601c40158405058a158c29c85cb090639c40238fc902ba36fa015c02b0cee038425780670e4e06b448e80df00520374100801507920a6c49882ca8e5b01d4038872d00e661944548cdf04ee528a498c5632fb9037633a807500e234fc32586e70cee019c06e80cf004e006c05882cb288a56e248ec0670752006c0148d1a916f06b4033872700ea01c400d8029123a0ea438b8675116e267a48ec0df019e01d4038801b00520c8c1249486916f355407080df00ee01d403882c30d3263a475c864a835b06b418888b700ce08040398071063f0de42b1835e862324741bc8311123a019c4e3831f0036009c0c5813b00e601c449889d11156388466b840502b638c2498c133205e253449e893108621b4c4fad38703d1274600d80670316033c4e8922d0161274603380270316037403a807300e233044fa818925ce0cd41e482b5311627424fac01b00ce009c0c5813b0006037c03a8071005258bc14d89f50595330684f806693eb10144fa431f8036009c0c5831e93eb38bc13c8cc0938f006c013818b027600a499d824c923b062c0398071004e006c09d89118ac6116a188c0df019e0c8c0c58027003600a418882490276244409988aa9223006c1888027031604ec99d891c915701d40388e3d19ae09ec720431181be033c1918911025e253445585630622157449849118316037c067832300ea01c4013801b00520924455813b11c7391c66d82791c8122ae1868910835b52e42b181ac863f04ec99d41ad80ce006c039807108b6009c1af82010275019e0d6831f231e019a2a6c57f21dd019e73c8066862301cc0388d4f060b5d5472c406780ce153403883051a5a27d4a458d4e860b0c142a6827b29163a9a182c0670a9a037c03a94bb1ebe46344fa8fa480cf153406f88ab1cf246340338ea704f609f4690406781be22ac2a68e79231a01d4039807100ce33bc0a3cceb04ee33a2033c0df1156153406e8e791d92463406782050356067c0c5813511c601dc03a807100ce051c6998d371a0633146908311060a021c0e392210e9a20442788d3d0b763e8a0a3c0df1156153406e8e791d9246340678205033e062c18f81ad00ee01c469282771a9634142a481470692096c1bd8647138d051e08e81c7237e051a792c77102e5349606f88ab0a9a39e48c688e300e20c4c6924ec98a9a037c039807129463c948c68ec904ee5312792c16502be09e47104ec980e601c4a5f4e798052006c126831f1cf206b2455c31f035a01cc03880291e4a3b2494488aa9e4b522c2a6807500e601c476bc72d30ca059c0ae88a904ee33aa764d2cb1cf319241be4d0f9a1e39e40af8f249d4f153403a8ea702be3dbc13c8fa49d4f01d40398e8f1bc709e474d49639986378c0af87ac863f00a400d89630a9a01d403880cf01be0c7c1248d3e9ce301d40388db59e1a347413c8f1892c7) (q (ReplayFast.packedGroup 6 0x53e2a9bc665314505de0a78151025205daa9ac663143553fea7f8a36aa17542c0f596011891060e0168182aa631b2cc5f488f85de223a6a0c6cb1a814dfe1d4937ea11f1b5c847532d8cbe4cb293ec0fd24f93b8607e8ee0a1ab197c86a499fa3a2267a866c7272199512e33394dca21f04448874b91806a2e428e8c5dd289537460438dd093c70d8c8e843a18d96278a1b9c37307414dee364882c9a434f64690493780d224da7f7c65f1fdd0c6636a8318800f071400347c381f61f0a6dfd3d91b7d49f6278927c9dc30714c384e218cce4dea6a1cd431c4134ceb738d32967f1bcc43a87d327ce3b8459f552f8cce197c5fe552d8cbe314aa8ec8d52e1e6102770d0e1164e2d4c7708b32aa2f0ec4599550b94b607cc53854ff83e628f2a7cc1f314593e8e37988770f9221042e88fa3287553cebbb943aa7d340f425780e511fa4fa2a76d4290c7502a68ba8f3d10f901960548064a9d3055c77154c1a982323212fc53504bd2fa6b7791810abe2fa2850d69b214215ec63454e7840260640919856a9bf49ac8b454d98ac60de46504dff8ac652bc6ff54d38abe5e22a62cc770af229a2a60c57914f51cc6534857b18b9176653d857b18dd097e3e981450eda0d4410982e704be1e5c39785d90a661cc2217c5e108d210ec21754bb877a231a833c67f20cd52e6c068aa4a7c303449f054b38e221c4c166432785820c9aa57d1770a7552ae2b1853921ce5274b699470a94719dc27584e3015602942548d031c4151f6a3e8a58a9271284997547da8fa28bc2bc8baaa8fb111c87394910aae51f4a73813314e152465f98579147d522e506857b15c552265f0857b147d52062ae8beaa8ff048c2d7547d8af228bc51f853f025e539aa3bc6d30daa2faa777c44709d538be09d8039087a14fa0c1c3a5006a007c69989b30522060c0744cc79c5e5aac6638eeea8eb061cbb04a39947215e42bd8bdea6434c845708579140d515eb089456a80f157460d52218746488251cca390aee28f2850d69b14e93466573857b142102d605a940695cb283c2bd8ae494f329e42bd8c6c92f315ecb3943fd875a05f468c81b9214206d405085bf07fa51b44bc5473ad96451c9975471a07a14ea901d2030b5e14eaa35c37907ad0f8608283e1241d480e0c3856f0ae6163c9015461984615dc609545d84025b62a2ccb8b0aee2e1aa29c44519b5512e22198c0a8874edca2142039a4a080c1d48412a87b1114a1e50fb8aee43ec8d0465985120e34a258658a8a31c9c83e4e718cea39c2a22d8c1197a4cfaa10c0e708d932f635f86c3197a04840a680e303c25082a21c26f05de0b32935c0d301ce14c21f7c3ef24d550f62ed84571bf950d65bf83b71715509e06a8f02a843177c13780c4a83b07acb7b541788ae3552a05c2ef30c550268618124912f1bcc44087f910ee1f741db8897300a4662a03d42700a2127a9c8d3911ff1500e21e8cdaa7e319b4a7553e98ade143481e53e183ee0eac0bd87770166615a135d0bb04d548362c18aec84d758bc0c2944482931b9c1b4836b04d6052490653db889a127c029854087ab515c24c43d387a60f540744995a72e26529ddc59303be15ca9d2c4350a754e8e75f815b1ab50e3e19a933d070a0e3a9cfc2cd26520b429cbd8670a754e561d79626a72707940745391ac86507a9c7ccc1271b113498b4d9f8ce2367a9c2c5cb0b8e1644484488f8dce0bc4179888ea5d345bc9749198a707158c9c1843d0a714e0e2b193232a5604e466d53758b1e15b4c589567095a58629add47906e14d361349816a64754ac29f844d088e10f45c88038a63b0ebc7fc5315abfa4c3e09b803884b3605412c8c37261704bc6c452d38cd25d62963c55915d94ae616e807ca53f0a14818528987a203a2188c2010e4e1b3c18885cb075e1464907830111654a06692920ea4d319fc30c52219a0634ca90fd3eb03d11cb63969312a4370eb489ec0ad036d3a7e0a28333077a3a7c3b650dd877a41a48ab913d21b93a7e3ea8e9f0fba44f62bf913ca41f1c9c1008014a417199cacd4f3d8cfe2342650c20127ba32848324311862253c26b3cecb1ace056c79e5203a53e5c328fdc2d121264ca28f4c6c92799417e82f955aa38715e48c0416983da156c0b451bf907e2124ba9518f83d620c289fd8350b5d183e189860e9ceb15040dd805d25d9342e4548d0b1e16057c73a4d0b9152342a89cd2b9082141be1968b82a0c7173c666504d9d5e3a4413e8cf0a08f4d442e54fc9845e3e82782cf0529913efeb1993eb045e04bc7d04fa3886257aca124fa19f9658e44ab4f61ad264f6c0f448d5875a2352764d21f05993ae6a3c95d09d4f4d64ae84e798da6460200dc01b23d116c600d85b09293006c4a44e71803649a272dc01b241510d600d84349943006c6504873803621ca33dc01b0cf5120600d84809cb3006ca9a4e47803644fa720c01b1f7d004e00d80129c63006cbb34e21803662da6fec01b2f8936fe00d98b49aab006c98a4d4f8036396a69ec01b2d7d34ce00d96fa9a4b006cc1c4d218036514a68dc01b1ec1346600d8d189a0b006c6fe4d0380364a0266dc01b2f9d330600d97d493a3006caf349c780365b824d9c01b2dd5267e00d9322932b006c90d4985803654da21fc01b087d25e600d9434929b006c8fd493d80364e4a498c01b26e9) (ReplayFast.packedGroup 6 0x44429851df8b06423a77fc41708223bfc17892b292ff25fc30c50ed86260c3c546506788ae4c5a81cd6450ddd3e8e609857b14993cf6420911528765ca4bcb4f05869a10942b9457d8afa1fec2514ec1866a466c6604dffa6da39646fe4d0192ae2354176995e902b4b6cba9841d09f620525f7c70d2856451cb294bd992ae113ca6480c9043a5ffc7204bd58cd22f925e9d80123be437a5e7c5cd2bad2f2eaa384e2899b10c42664bbf8dde21e49bd4b8f812202349e44a1185ea28425b4c18128252cfe048808d05a52ce62bb91808f574d2cbcb92db05ca1eaa58ec6750e5241fa56dd547092d26862e889a091f7197c41e443f887e0afa1a6d7e70add096612c834d11f615745f748fb869a096436a86ef10ee1f242ab895503d10d3612c855721ee09641a6855d0aae52045b6853b0a7204bc21895aa869b096495082590aae23ec2ae834c91f723ec12c434d8daa2b6c1a68ba295b71b5451fc6ef10ee1f244aad78727d523ee2af855d0daa1bbc43b87c91082155cb788c7727d604bca79434daad24e1a12cc259069a2af45ec88fb164e25540f448fb84b20d345ec88fb17962af437988810ff22566189919891f709641a68abd17b21bcc44087f910fe1cf443b87c911f6290c0f588f9147e07a247dc25903d209641a68bd9157a1bcc44087f911f623cca5a81f3171e2fda47dc259069a2af45fe952f30f10d3647d834d04b21b5437688750fa621dc3e481e927de2b6c508434d92b223ec36a86ed11021fe443a87d310ee1f743e4825903d22c74b198b39069a5aa4a8b4b39952e3b045664b1d8daa1bb443b87c904b207a458e89591f465b6258ec9590daa1bb443b87c904b207a459f8aff2d522d824acc25903d21b5437688770f923c1436a86ed10ee1f2447d88750fa6256456dc3b90699256647d86d50dda21dc3e488810ff23efc375837b04b2550c57396ef0aee2bc46ff8af891f7096436a86ed10ee1f2447d8f0503d123ee56d86d50dda21dc3e48c5303d20bd611c963284b3096417a895911f528fe0998bd3068d23ee47d82f504b228dc5588b1d16d204cc11a968e91f70bd412c88fb12b3256451f49558de622043fc887d0f46255251fca87061e36aa4aac30b233a08d414181612d1d23ee47d8ab116d22c7411a86f32d1e21dc09787c92fc22efc99d96d891f723ec379887710fa220442087c90f461fe44aa878d29c22c8c5b8830b233a0d1c0b0828292ab2ae454393e7153523ee5588b6916722f5217ac2f512aa096447d865f147e256437988770d8e280cc5f8ab316f311449fa4a3f8de622043fc8d01296a2de247dc6f311021fe447d952f147d23ee51288fb153528feb7786f310ee1f2443e8959147e2f3c55c8ab3074a3c3e33b8f3c9a0307aca7f4bd384fa05b251fcbd3167228fc099960697a7280cc1b8aae979f12c481c94891672280a5bccab7284a280a17ac95504b22da45588a3702662ce45ea86750de65a3c6698877045e2efca9883a5179e3c3c17a495592aa1bcc43a906912b22de25c7d3132c5a163c2da96d50a712de688196cb15562b024acc3131b55255612c8ab116f22f54379887520d221f439d88770f92197c4ac895516d22e3c881867f1b565b2c16e81d10d4a0c54279875f082a0f1c79a90de971f09645bc8bd50de621dc3638bd316d21f2432f883d0aee2f3cc5384511a022efa5bccab116d22ce62e886610472542212cd06716f2096436a86ed10ee1f24ab99549241129760f68b3884b32de412c86d50dda21f442788770f9255ccb9f88a714ba4fbc5c7434d8daa58cc39c8277069934461868b368053255c01488d496f3419c12c8d1121da2de2904d8c316192de636a86ed10ea41a488196cb077a15fc9898b78a1db1b5437688770f923e8e9f58f35825e4cea796c4512991344632f82590daa1bb443e884f10ee1f24688973f314a3c145c795db28b13c169f5812f2681344636a86ed10ee1f2454f8ad52d4e4fac2bb812f267e2b4212cd06704b23444375837b1bfe3102688c2590daa1bb443b88412ad250ea2d2c2d32be60b5212cc2590daa1694688947d27ed3446375837b1a221b54376887710821984a70943b30f210c48764d118412639479c8f350c96124c246848708f6182c6888f331e5a3cbc12b92090701169636a86ed10ee1f24420953d2ae6197c2e898bd284a4df212fc5a529690966833825f0daa1bb443b884126fa1f247d18f05171a310432f93eb04b260540978c0b268630dcae68b86a6fb3124ae68b8a84bf1b54376887710821f247d1887d0e76445443a88e515ae2a7c32f85d129c250eca8e823d15a24df412f5549ad525522ab9ca9f27de2812ab7c139026e35527ecc27b1fb143b636a86ed11021fe4375837b041253e479c8f35092643b468854e58d2a3764a12c5792ddd43b6a7c90ed14562a8c13e88f8a1db558c2a74fa39f462b5c59d96a917193e8ea708a8b9516638411b8b0c9e0b1b543768877222a21e4a8e8fa284bf17443e986d50d8e0caca12921929ca097c5694bd79e0a255a17acbd721da197c33e82f510fa0a1439d942305994c4698886a4aaa719f430c5549a7d604cc50c5541ab0a12d4175553d971a4fbc52d551d8cc25da42e89677045e10c4a8e53df8aee4f7a4ebc15126b245dc06881d513ad3e8e33086c71f46516441654f983d6))) (q (ReplayFast.packedGroup 6 0x41fcc6a8a63088a115c1fe8293059a0fc469943fd938e336c01c853707f90f861f08319172209641d693f931aa22ac5128b1e91570604a098f05057d0f8618c83e111562d2436a86ef230221dc3e48bd50a7e04bc9f594b897ab1b54b6c86ef10fa1cec43b87dd1e0a05bc8b58acd158649a456349659cc6514a1f0c31907c2155c12c896519410f861f08675213e09621f0c31904b2080436a86ed10ee1f2474b83e110ee1f245ea4e9786320964393820117cb0eac5a490c903d10f86b3a93e10a7e0f84c0c4bd5acea507a1f0d3b301a60f825d3c483090e170a5a1c44b14c70afc51fd56f0a7d22ae45586d514c6155c51f4a63a7b20c648338b911aaa2b844558a63163f112c15f4a638daa1bb443e873b27f65b645318b33165649a45974a638daa1bb486e8874944b19d42ef8d55014e2ef2455c1e911562894ae888a71735289636a831904b222ac377887d0e76298c0f488a724d2289251cc44b143922ae36a8ae103d228e4455857731862c4a570c31904b229ce37594d894c707a432f83ab0e4e08048644a39b1862c3a510d5351441286e32f8bd4942f1c9c375867f12bf0de44af431988960c644b4c5570a7122ae9fb81e88633112c50e93010dd6285c33a82bf0c121afc7148a1b25160c04379887710fa1f2439d8319147225a453188ab17ca59ac94b4a63ad062f7a4b4cb7312d207a218cc6f310fa1cec43b87c915c229cc58f865f2ba24a5c18c8a62963f594453ac669252d29ce18c8a732ba229d2570d665115607a2512d5d11759286e2258a1d26021bcc43b887d15c21cec50d8a251566280ca988abc944b112c50e93010de621dc570887d0e76286c3e493212cd65a9a50dcaa103d2554c5544a17a602112c50b967d2ce61c543888a1d04b21bac29c8a1b06f23a5c5a1939a943b1914b834a1796921b1c37988770f925a6c50e8a25174e2c9c50b9531163d28965848a252a6e07a2b4dca87156e280ca9b8abcace74a4422586070d7e38a430493010dd659f49458a1b86021b54376887d0e7621dc3e48b49143a59cc5d386ad0a3e0c6450d528b96860de49454b4389260de4a434a1d8f921b1cb4d8ba716b62874a988b42ad3728b45cb968db17e07a2b3ec6d516924c848c04ae1954a282cb3e8ae0ad0728f4a988bf6acfb54c457c50bfa17e1f329fdc6d527f65aa25d3c2352d5228e45d35673ac625994b774d5d9efe357413e8fe2ace313b49f4566b8cbe19a4b2856558b2e1a92b28c1e914ca4fbc5f256478d8e20f2b22c1df01d1132e2bd84caac8753fc3ab80d3053547066028b2b23ea4702b1dd3b72e3528162bd8a04ac735b741f98398ac6b19b43378b1eac4b19b43378a8cac4745d443a86cf2c4658ac8c056239f464374a44561f8d9e45d48c088772c2e59643368a8cac3b156cb4f5617952619c4571524fb15e493aaecc66b0cd22caa9bcd5d926f152b64e884eaa3ef12248fb4b4d969a52b28fbc715224247da90ad121242a0b42b05d26b2549580615a920eabff56e4579855b15f5352e5098ae9012e2a6269bcf5b1a6e09dc6a555d986265762153d773054d46fe8df94e0abfb1dd4b8255f3ad163a8aaf7d559002957aeae88c26864f016c19355e78cd23192aecc30d168147fe33491fea80f157ca0355d78cd6199c54955d393fe15e45484901ab0a2404b9f55d1ad5e5914b9f4acb958e2b345659553158555aeab9956a921324242e555cfab9e2fc436e8c00ab9f1b7c3708c86ab932d24b774b4d8abe15745a655b98abe15745754e97aab209cc17d95b89a5f3c3474b815b1a5d55268c89549041d56e69598412ab5b19ac3348b4aab33157463d55958cd619a4546558f950615e464a558d8cbe563aac3ca230af22d72abdca7d0af2323aab9d7a11e055536540857b18e551be47e856ea48b1b2492247658eae1d9406a946e9c7f4b8c71f5049a0920e6a1eed5ef07ba15baa76c1f329d941b6175906d2a9953ce2e78616a59f14649674f3d8a323cf256dcadb09c553b60f58a1c94ef07cc0f58a76a53319b43874ecfb1ce63ca742d4f3253139f6b0f8e849c57635c3534d13ab2653b21efd2ef07bd33ce689816702ba33ca689cd1302be39f2671c73301d10f7e1cc83df073207741cf4cc382b63b3a3d6c7ad02ae330a663ce2b198e338aaa4c52f0b9554f624185caaa3b05946ab5517a6ce08142e55509a6b261142b751cb81ce57fa3a4c749077a472c60354ffb15a0b32a79c1ed03d6313aa74c6690cce31c2a68cbdb1b4d52de6498583190d52063918706a8fb1b24b05546f88da125aa2ccc950b063222a15c57f2bb9444636b9110a84b5c642b753c98816615a9becd611e72056c7624daba14236ac61a51cfb2be0b2a735cff31f8609dc7c74d839cd653a46c14ed985de519a65fc097239d06460c88cbe9c77531c13c94b69c5738ec0b0815b1c55335e66b827719b132f62ed8cbc998f3b6467e4191832209e4663537b846e367a98bc57b2cb14126a3c8366931f1c944c74fa59f6a057c74e4f6f8c2236127a7cf4f1b06056c7714d2d9f4a5344696827b1edd3e967d290491ebd0c1698b827b06094c5e72581571d454ace06980e3040d0ac61589708a3b7476c103516185fe4582829c5070b8d136ea37804709b5365e33f8d969fef416c7fb86a120a545a68b191690b89205e8e48816a413) (q (ReplayFast.packedGroup 6 0x2b9c47588e7118e5cacbc0867f2621287e8ba887d0e7621dc88a86cf30f2566c68c83198ba20c649c34a17aa8645d443a906910ee44541d48a1f142e31ba50fc3a9142a550c8ba887520d221dc88a857b14f6285e50b964928e5285636795432301270639394650792580497348e98abe56623ffcdf30b250a0e141889722ea21dc43e8841222a1cec0f4958928765384027867f11d25e5a18cc67f097d0a0e112889722ea21f439d8b9905060c645d5926903d10c6644b8b9907521c9c10081e90cc64322141c8971732189c5174263850a51ca112ca1f044a225c13193e706320a0c546988731322caa141c89705064f9c3ff8b4d15211ffe44b962b30f117be11c85ee86330a0c5ea962b16910a0e56582828623210411c864d0be204bc218902e85074f9c1418a8d2c562852141d3e70cda0a0c87c89fe850719b49f38a1484c708948ba887d0f4621dc42086cf143e0d24510866f06220c645508237281e556c83b85d30baa0c344e0868b233e0a0c13180430ffe1e5a18cc66f22ea21dc36383190cde45d443b8841281e5bc452a84bd2e5929568ba965910ed0c4650f8a210cde0c4450f8a2122ea21dc4208a5516462a8252ad17510ee210498b8b23140128868ba88790d8e2c3c3368a2127ae2c4a510cb0f0cda0c44587866d142a2a12135d2e72c5e061c1354a1f844a45d443b87c90f661b3c44b8a1f14aa58ac5108897159758ac188c563062128865ad8acb046a5f848c08a2128c12b2e5cc8a251755295644b8225143e45d443b87c90f661b3cb1591812916598c11a97e11f46288697382851b59287e5a28b1f168a158cb158311143d1ade530961d18b9089656588970d8e2d1c1128a2122ea21dc5f28a91151a4f7c5434225912e2b2c5a386cf22ea21dc43a87c9105229545ab93e7046e41dc35b8225172e2dac6c78b94844b1b3c5a3917510ee1f2452a93e716722dbc8298ba1044a41245bf5053acca59625abc89715962d1c8ba88770f9229545ab9879161d2d5e44b8acb168e45d443b87c914aa1b3c59c8b56a0934f845f7c18128492d5e6ec969316252d1e5ad917510ee1f245ab8b4716892d5e8ba88770f921b3c58f8671167237645d5963317e52c7e5ab857717dd2c56186929695972c5444b86eb29b22b2a58ac6eb29b22c548ba88771082225c58f8b23aad2503a58ac6eb29b245d443b87c9112e2c5452a8a14962b45d443a87d30e4e1bac58a8b23168a0cacb158a1f075608041bc8b4f229e104250fd0f9143d36ae18682ae97df58acacd4be5a7ce0c6618c8aa497ab4c84b0f4b5b95ea2b8c5a6c5772c3d2d26acd98792cc92d1e5cc96a917c12b2e510917510ee1f245658b4711fe2a8498b8a00968f27fc54293ef150d2856c3c959b142a15ec5874b1fac462b2c32e879e959745d443b87c92b365224b3193ef2c95295633796350cda0bd45874a21ac4a585a476c6752521225e51c80c487f34f64a1e8538851b4f646fe40c5851a031498083f9075a112cb728a6287f34c0406286eb07f25bc45a6832106fa56e418682351ed10fe62259301051a03149ec8a3f0c0a1bac1be83210de621d4834887d0e7621dc88a96d92b9214fc29c83f9025e12342bb88972e263f8425e8fda912f2c4caef8b2e8fb30cd49ad839a813b03cc04e43f9a3820fe45f797b718751bb682985ca87ff0164b21428da542031437586f310ee4c04146964714aa36ac1899320851b112c06286eb051a1974303837d197a14fa1fdc1871e090fe65a38c151736225c61c43e18b260504be1435381ce1f62062ca39018a112c1a9867507c2298c017808d17790d4e22580c507560a341ff83af079e0f241e886cf144223b4ae486ed06a621dc43e887507f20fec29f87c90e7641a40978be515961c72476c6eb11d90d4e062828d079e0f4451083c908960eac9ec8a3f0c12181c3888353082d2886393820127ba24262b1890887ff112c06286eb27ea5b64476828d1442031422591dd277e28fc9fa96d90d9e181c38895c907fe182458f43ff8dda21f439d88770f925b641808b490756101470683ff2ac62b2e5a4834719a62b2c8fa90c9046a15dc5ad48ed969a5bc4a0388ed2b71288622580c5241e5b641d593d9147e181c388841303ee182629f92b728490ffeb9581e8818b112c14680c507922d0a062c44b12d2112c50e93010dd60a3482483011b560ffc5108675018a1822510cbe914410ffe82483ff080e4fe498086eb20920ffc1808dab051a47748f88a21066a58e401b8bd4a093112c50e9301051a4e6c1d1928b20914e6e2258b42a517112c50e8335074658bcb1d947906e21afc3038711082614fc84e81d309da2f52062c675018a0afa824c33525ce4edc824516b857e121cc1650e98cbe5caa85dd4710a7614e421293e89d2f51fc29d4be9866a0e8c1e492e721764122510d6ef0d9e43a45104bd58b26117258fc4110e2a181c30480c5aa460312510cb1f14412f06ac994290c812d0eb38853e944358c451098312bb12c7eb1895d90cca19c4bf08ae695c35efc8dd83669437078c2b748ed846a5eea1f8c4872a790c66a758aa0851b1bac18c8259051a53649f18b4287c319d41d583f0851b0f8418c8ae12db2286c476844b17d214e429f86cf163e155c1464b1f978215dc5e24a258aee566a476cb6b16122dbc4768b6c87e3) (ReplayFast.packedGroup 6 0x4e5c5284b0ba2a2512a584c68321f5114e11494fe87a70f4c0c1406588a60192565ca910ab22a3a545c5e7151529fe33f81e894f36234a654a6d812202341684a65852661b2530c84b11322ce252dd3d9316203a2528d4030a71293638996de948f226431cc7c90fba2842227c33f04b11106320847b0c710ffe33f88c71b2e3cf444c438fa246104219fc38f215e0e3c2238219067e07f40fb838f07fe19dcc2094c93046140c7238d25089e3934304433f871e08641ff917510ee21041d598db1f96291c0978137067e10c4220943b00721f240f4863f0472437c11788d505262b3219fc219071e0ffc375917510ee5324c20850309423f2c09780ad30ae636c88a833f02f234942278957050a08bc96d863f03d10cfea648fcb3082582424780ad30ae4d6409b98db143e11dcc68833f0dd24df4203844f12ae0874689433f9a02424c2d8833f28bd291e09c9764948712a42724a29942a16c250fc487091a53221c7c04d045e625c026822f0cce1b3c1c74a15806e56f2508d0df1ece3c8a0a9d35902a60cf47744a05a36a444c0da490f8906189e24685388b17092c02642f5a06618447de421984b245d417a83ff075221f4787821885eb45d443b87c90bce07a42c58627121e0bd4333959b0af22be2487cbf72a5e23262bc959a8c4f0ffc1d482190cee420a2c5ca4303d245d443b87c914210ffe2f3969722ea21d4834887d0e7621dc88a88410d9e0f8c2c5837f07fe189c2e894e10cfe5e04b9588c722ca1a9407f81d1042a13cc3d493ad2b9a243a313c3ff22ea21dc3e481e9164e0bd454b458b8bce5a5c8ba887520d221dc36783ff0b1617449c384310c4e52ec1d08b088c4f45d443b884129c2174443e873b222a2c2c33f972b2b9a4594119976b0d49162e59990dd164d0ffe8ba887710824f9c0f485d129c21b3c33f8aca8433086410b822f312d0866333821916d61b5410b822f071f41dc2e881e8844b490c09d4219842e08bc336917510ee21042f884312d2660ec9fa9664842f089444b838f0b16085c62e870d009a30dc5cc89b114c21bac367917510ee21d41ff911520d23e8c10c8c6e842f089444b804d071e30dc5cc8be1042e31722c5c89714290e3e3348225009a225c3758627169a4d142bd88c314d229ec3699175119221dc43a837f222a41a410cc38f0afe162c2c4856d09425cac33f9473062e0c3c32a821927590e3eb29871f14f20ebc373837d071d085e19583b9042d189e0268897044a189c52d48c990ea41a443b87dd145e2934c0090eb0f5705bc4f443ff90ee22043e487dd0ff22f4a172c3ff0b4908961728225143e1eacc3c932130f223223d5ca1f05ca0894b3287ab172d23268c086d315bd1eaeac58b94844b0b940268225069f158c9014225a2ea22043fc88770fba1f2443a86cf044a23243d58bd3069e305a112ca651452089452348c9970e3014460c1332bbd1eae5bd81eb230d12e611b82ac85cb2d3417283350cda2d242bd88c909725104c348a7f22ea1b9c43b90730d8912e63369693047a4f9c2bd857706fe10c421984b927ea428446086cf22ea14fc43b812f222a53f419887aa919319b4b32917510ee2104ab494410bd62cac2e6936a85cb2efc3368a0516924f9cb49857b046629445ad986911921b3c86783b7230e29b4a7883db0e7207142c482e51b2929461a78a50977f07a41a7d671069d2d6e21895632bbd2d26336959a940b0134502866d30f2289c2bd91810da62e22502c04d140a19b45a496ef0862155c54f951925252d5e3418e60969b013412c4b498d8e2efc35993cc897f21dc43e91150e7612fa5a3c30d26f52d1696092cd092d2ce6a4c85452a092cae5cd857b14612c8e2b1872707ea06b258fc5e71cf92c3e22894448cb3199432c4acb8cca4d4a0a4c33902912aae33496d694ab1b2488d4a258db244ea439c13710e5285e32f90c8936f199c9b94203819a080a4dac7151ce925a61f1941c91d74f6499148098cce2022473c6d9136919362bf92f88bdf0cdc72d45d5a27e14ea2d4c1d30add0c6611c98a0844b1744112938686230cac1968aae85070c346cf422588620e82098c23927c901361418225053a0f8c44b917510ee21044758311009a550c0988319144a285a18cd17510ee1f244208319310e437c57c812f069d0c6656395cd184d04c6aa1917510ea41a443e873b0d9e04c45128c6f0cfe5b2cb2a9180826345d443a906910ee1f2436789d915ea323461188c721aa437c9af8c8b025e4c8a026c31111d645d443b88410d9e0a0c112829d07c6225caa185a90632239c11c921929c217c432685d30baa26e44db804d026242d218cd17510fa1cec43b91150d9e0c648ba887f107617bcb1693130afe53ec4b495708bdf45d443b88410bde2be22d4d17510ea41a42d48a5518dd16a68ba887f107621d483485a914ab2aacb6545a9991a157c2d4431191d645d443b87dd0f920a0c11283a9112e1c9c100954315962c3c52a831121922b32587c2010e4e0ea486f812f303206d40b78f23075e483c162907e95971bac4e094d894ab43246154a21a7ba4dd467148eb91d62884333959b16924c82510c6cf112e29648c08a1f912e550a475c72711d652aa50bc8e7310e08e4a708c1691d70a0c112829d07c6225caa18a17143e61e4473d17510ea41a443e873b0d9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12842b9816f1e462eea5a3c66b1b551ed63648b4683b736a45b281db0f6a2a046498579160a3cf46d6c6cb1775076e85787b503b642fc33c879e9b575aa411a87cd0f6e36aa0edcbbb0f6a2a045b28131180232746d68c2f27de1f1c8ab81daa17f2d945408c73012e2eec46296710266000a7bdc6db077a36a487e4dad96ca32743328bbb0d961c9c3da813118020e8c91e954d21a51ed65dd813118020cac3da8b65193a36b43ef8f7b185e1cb409783430f8e1f4c643813118020cac3b683af030242fa6d6c1311b5a3002869c82d1b5b4314b548b048f6b2d940988c01193a5b646178da90cb31b6c6d6413182624c2c8698b650f6a30bc5dd90df0f8e455c83487cd10a632746d482890cb215fc98150d3a1a64c2c09887b5185e4be45dd90df0f9a211419689f921a22ccc7ad8c99193a4c56ae68b04a1a72eec09890d3193232742e88ccd1609434e97c8bbb193a434c5b293118cea5142869d2f90f6a30bc86f90d31ef54c2e32f8c9c82634c3c9858b3318e604bc29f87b5185e2eec582844b193219b4098530f825e613a97cd30f18e619a43da8c2f17760cb4aa692f915014c3e3da8c2f193a4c3c5b28bbb05522c12987ca8117761ed4617832d193a0ea433b865f1b024be609990d09b0315e48418c928f6b4b9c64e828517762c146c08da90cbe626454081330f3e4b8caa68673245a32643da8b64a5c71b2c9e186b921a136066438c930ab652dc5dd86cb193a197c6c0989915013dee1968289071a0e1c0b783af217d399e90782010e4e0eac3bb81b7020a3dec61792e3073a02cc1768e66a17f483c10083ab036a04bc0db8105012a1ddc180872725c62d94059866b247a326411d90bf068d4b8e9078201075606dc16294509ef72eec10083ab036a04bc86f87cd0f6e483c0db81050eee0c043938f7b058a41f27bdc09516ca02cc33582af247a3dec64c483595ea2bb497c883520d24b8a97ccaf515da4be49718b0115da2bd444d887911194be657a8aed0b0650fc571855b2ae14b8eb668afe99bf197cbd4499b99be34b24aec95d13351a7e2c1869ea59f160cb0191a09c7f141c9c94be5a71a4c3a3d6c7ad17ca38fa94ec0212539355607a80f91d0133b66aa98c099cb33b49678ce52d022c6a96dc32d06662a6a967cb0119ca2d8a94bc6c7252d2c263348b08a59b1b8cb6452ab8cd65cba94bc70f2c9e4602449c56526c6224c29c48bf917e2212948c22f009909fe186825b04fe5aa2947c3bd0ed14a2e3328289288e437a91cc3352c761f627f6c2391fd90d5e47f835685530c3415451978d5212d432a4dad83b60ef48cb47b5847236b43da90c510865b0435c893e855308d415492392fc1490e1dc975b2e3d3d561898aea96773d5456b830d16752f4e3fc87d10fc62f4a90cc247048a00e2901c3750dca0df27f5cce71fd539063629093025639028fac3bd17f1479e0819628a3830b6c13b950689d71c4427551b59bb207cc545ca8b31c22e3411a8b3a802b1c9400a4969adee25a40f68c4aa33f1c4c38883212326253416951518c8660b28a7c06300ba169214cd6d9053144fe21a853e9feb05740af8d1c96172c2ca4c4fed86264ba27b5c6cb046a54027adc0ad1b464cfcc5493149d6f08dc55f4eb184764a3a745c7272479388e36595009c3f08ec19685d102de0e34b3787de9bc75cfcc4193ea8b7334dcbc6951080b7016c9d4986b059216e26b3d17d112d34de27784b3112134a616395fc99df053c0a8801f01a2083a674cff519cf3fb475b85451d61337e6778cdf19ce09dc69b854919d5339e694854919d1337e7ad827d04f63a2a66ac165298633460af8e229633337c70f8cd11632058c6734cd19c3e334466a4cef9ed615247478de319dd33ce6798d6692bb4aac4ae4ed79dae34b272ac2c30641351672a8d4502ae3aaa688cd11151e0c3c5694d1186263442727c0e723cd364e6c980e32319360e7278d8302b2059467e513bad1655641655123b01651ea88dcab7028a2baa7b5cd371ed5444e558814515a543ae3729480a18f01a40378d5889ff140427f90129c6f1c4c71b81b903a6572a032c13900c90ce619c90c6818b1ebc06250cf8ac655aa3aec5150eb943267d784fd1f6d3d56189830f15253d2e7a58f550d423ca2861c44b147e18025dec56721c5267ec098039048e267a41cc6750042091c0558bbc8bbf19d42ef82450c0d14f6276853c8d3f562cb5885590d3e20e2229d09308a542862bf90b2a0ef11445314d8f8dca363a839c57b215e31c2829c58315554126091962ea067175c9e14e75895639d27f7c57f10a93ef6b3096ac9ecf10c49674f3d8cd64ef4b974f0fa82e28fa2fac5f5147d3ae62bf97fe870b0cd41c2839a9cfb1b2c5534e75afde396e318856c9ca32bec509961d15e539363258f729be71b249f84d99824600e26cacafb0af2284a6c7c723282909566cc82551fdd346633f91be9a0308e4b9c4b17acf62c5a671c1e90472338a19bc33706724e5c29d8a510275338e0f4823b152d3016372861f06cd2f9600192e3054a39425ead14303752f468a18eb8977f009c861814c86e70cd41e483732c5d2dee276978296d72d740f68a2296b71c4438a8416969b5e7c38f45a98ca616a25a4c1390c7a14fa59cd47928492cce649857718e5286ea3c8a1b28492cae5e8944a964f) (ReplayFast.packedGroup 6 0x29426b82f91f5a521c12b458d9f6e16343f68fb10d16551c3158fba93e7063c77947ed96f23ecc27980d10fda209441187471002204c3a789f31f3e0414087810b1bd23c4425b8045143d27ce5bc8fb305be0b644f98de92a223eb42398c9308ea34d2649d7d11d1927ce0808d351f722de47d984731f5a010c2598257083a27cc21b827d237d1fb65bc8fb301d614942598c991f5916365bc8fb31f6e16346f48101020a040c69a8f9f19261fb47dc8fb108e634dc7d64c939a6a01a45bc8fb309e603ac4108c57a0d6327464f47ed96f23ecc3508fbb226a3ee22c6cb791f663edc27980eb010a315c74e806b039e20443b088210fda14942608fad0b1a151c238c4711f69315e5bc8fb31f6e13cc07580d501a6033462b8f110212485c69a8f9f00d2324c6c0d06b193b51e47794c9988e63ee2649c03d16f23ecc0758743104201fc29297d1098211cc7d64c879a6a00f40348f9f010a2de47d984f301d6034c25b809d0a4a495c14e82a11042521c7ce906b00fa4e2c77983951f55315e0428b791f663edc2798c57000e01a469a8c7388fe3ee262bcb791f6603ac410852509823eb42388fb508ea059c69a4c2f80d63a72600cfb117df063c2b58ef297770be47ce4bb9a2863a725bcc10d1a6a04447888b0581a22c125b2cc9f02c246f47244b4d891a3ee2599cd351e222c1664f816113d12a062b58fb094b73bcca3c8e9c943f327c4f4d1431c91255e29b8e4892833c4469a8c9f02c2447c72442558ba202b4c5c851904a9236e36f83b90d065b0a3b4c30d046e417a1c3c67f0e1a0e1c3b487e30d66236a466c30d046e233246fc7252481236e45088c68193120448e80c88b831c3433f96552d9511260dc828525e10d2e1d8834a87ff17443868bb90d6a1da21bbc24b06423dca0edc65f278504c603e91cc805300a47e583ad227a048c04780ad03b600a47e583ad227a048c04780ad0262255c17683ad005244f41bb818132bd0dde35f837708920afa1bbc0291f960eb489e8123011e02b409841db91aa04c66d19218805300a41d686750b823cb2014c131115619248e88ddb03b604c490c802883b704c4a3691952ffd04c609881db0bfa287c29c4131826241da0edc1db0263024c09841dba3a20eb44cf81db1f96048c89e41db83ee02b48e8899f29ce05fca1241318892610203ac3ff03b630bc03a83a506ee41c4098872916f20dda1ffc37700ea19dc0988c571932199c46d8c0107721b6c1ff8c9c91b7326446f866711b601d46d481db185e0cd41bb8677074a04c462b90312cd2583c1d78a5b2f3e0294b1096c291bf076c6178075074a0ddc83881310e510dde6d68c9d18e60ddcaa69287109241a40ed8c2f0262315cb8f8c01066a19fc03a979f118e1c6c1d7857f206215b414294928e5b5e8c9cb8d4280eb0ddc5408b650262315c6d481eb00e90dde0ed8c2f0e5a5b64098872d06ee22ae39498d086ef1cb46498c7311be10c44558c990d920dda46fc9e912810dde46f837693d353240ed8c2f074e04c40c09313221e44f24a0c8ab19321b24098872d1926315c6398c8703e6156c96948ab8e5a250458289e903b630bc45596d8960b076c617872d2db2629c59949e98262315c0ed8c2f160a0c4c5dd822f1b5a327432f861d0e1e0ebc3e896331ff230024a0c1db185e1cb409896f891bf076c6c0472d8e5a2eea46dc28519322c140988c57193a36a4189955d0f351cb639683af03b630bc0988c571ff20ee4600472d8262315c36581db185e1cb446d8c730cd248440f3941f025e4c4c86886b50d9615fc8a948db8e5a1b2c0988c5727022d9498586cb2422187438781e706021f447e596b912ad1cb638681db185e1cb4989962d190e04bc2bf84a10db232746d48b4d10aa226435c948c86970d2c09790df0f8e1f248ab87f111b649d21a5c0ad075a3f2c0dc81e71281076e5dd834b0262315c0ed830f16c90d2e0988c57076e0f9c3fc88de83b704c462b83b706960eb44f481db0ff21f8cbf889f983ce28420edc13118ae0edc4508da903b5237e450813118ae0edc1f387f10fba3c8c0b7813118ae0edc46f49e98262315c1db8bbb0f8e41a48ab8f2302de237e4f48b4c869704c462b83b71776237c54041dbaf3e1c72098cbbb06962a040988c010d9627e40ed8c930af24c2c387882d0fa2210c64e93eb160a04bcae6933f1931076e4fc922d03b527e65dd834b0d9631ccaa68669212a0d2c5408bbb02624fbc600434b93f236ac61781db07521a4c5f780d101ca05e40fb8e67192644f463985310a3e36ac61789f902f2348c0989061180236a47e2903506963b7c0f1931297df38ac6d58bef185d38ae4fc813128d5360661784a12c5927e66d58c2f03b604c460083af07960f3436d8e2b193219d464e8da90cbe231c44e873b1b022a04a288c931eb60a14ad384a113f23cf430c8c729eb736ac61781db0cea27e4bd580e91eb614349894f5b9b5658b46174f3d93a203226c0c13118021b6c5dd86cb03b60ea46c090fc9c5704c460086db075e2eec64e88c71132210498a4d97918e227439d8bb90cce5d747158d969b57076c6d58dad0cea0ea479e8a811b0204c4600930b1ef53cf65dd8c9d0262300436581db1b5619d44fc865f1ef651447ad8b329b57326464e8131180236a436d83bd0e3a22643ee91152f2e)) (q (ReplayFast.packedGroup 6 0x20040408d351f3e37a404d809d89821d44434950d0d420a741508f5717763eea04dcf9f1a6a130402480091e221d1c7468c93290e026c72494cb1f5e46c423d8fa481370024788816502ae3ed474e809b08f63eba04dc41b086e179caaa91b2810337a47dc849308fe3ed44028fae804f13d42798fbb1a363eda004c005001234d40138e9d02aa475c7244045800a083a013d479001234d400280271c92058c7da929509123eb47798e49031a46ec7db848f08fa3ecc86480fd0b3e028c8908de8804f002469a80050101002603c81e7013a15bc03c81e728f2327a002c0270ade00240c5800501a204ac0c48335008a37a408081031281011634580050012062c09580d103120e5c7ce808907263eac8f580271f6e074418082a1008a34d40848f11032a04d4724404596f23ecc0138fb709e6001436186c101d601e4034803d327e49743ca94871f6213047208fac80132de47d980271f6e13cc00280eb008a37a4042809b1e2204240878d351f3e01a401e8173031e3a740e7985b1de600240e080991f564ae43a641cf807a01a4042877322661d1c3a980cb1d1a0c0c04c41c1821234d40028393033e055c724418f825246ca0b9c0271f6e00140e581cf03a23bcc74e8fab06c64d6204dc0451bd22de47d980271f6e13cc00280eb03ce167c04d8fab13c63a740518fad193e057414a40a389825db4939409b804e3edc38c92bb1f7501165bc8fb3004e3edc279800501d6040408281031a6a3e7c7888069008a278c7d583e505ba3b846c08786808b040c0808c9e804f026c05180451e22001406881011bd2009c0c781951de63924c71813580a604d2013c1731f5a2de47d981011bd2028c00280451e220704939874d0ede009c4f183931d3a616c779402782163e7c0518005008a3c4436186c101a23eac20683e514ae009c5708e9d028a28da051c1731f5a00140228f1103822de47d980eb031609d4779809b021604047cf8de930de0124260927301461d4c3c586a11f76458c7d5840d07ca0b744c581f50f3a169c2788fb508fa3eba13ac09b031605cc7d68005008a3c440e086c30d822de47d980eb01a2042c0808f9f1bd20124260927300121d4c3c586a11f76458c7d583e505ba07d428e8027185e1e520b9c1731a6a09d414ac4891f6907060e181c11f56278c74e4275808a3c4400286c30d8203440ae80271d3905ce03c809b808a1062003c0071f49011606880d301aa2de47d981091a6a033449e8f9f000a1b0c36080271f4a1a8413a8fba8013001436186c101a60a7415082951f39001e0ab8956800b001c69a80051f6a03447d2816513d1001e0038c731f5d001e0808de9010a0424788810b1f3e00147da800716f23ecc0758009096e3ec42b58ef3031e06fc0228173022e04748dd8e9c808b13c403785a722661dbc0658787061207d2004cb791f6613c40848f11020237a40028fb5000e034493e882510464534409874f008a392404d800908be15245dc409b820237a4084809b1e210016003809f1f5e0aec6f482df05f23eb45bc8fb30982001217cc48905bd00160848f1116f23ecc27880eb1146165429288230ee2204c3a7809b09ee01140028fb11c9215ac5f791bd1de639b40b942df800e035416f92231e210b7e0f3809c85b32a04779409b81d6026c27b8c008577001c08081030139095e2438fb8813b3c445b28d34800f2de47d98fb7000e166c7da809d1f5e027e23d8fb8813b2de47d98fb70a3e034406980d516f23ecc2cf8f11124e37a40878f9f013a0a7415282a11eae3e7417c82de813b034406980d516f23ecc2cf8f11124e37a40848d35007a01a40878f9f0b363ed427980eb10d21d448a6874719263a3418387950b0a3d342438fac800f2de47d98fb709e616347d782571bd2001c7888109021e34d47cf803d013e3ec425b8c87013a0c0c92b409f821234d401e810f1f3e0aec5bc8fb309e603ac04f852524ae208ca43874f10d20a741508bba813f2de47d980d50962130426b4007810a01bc5bc8fb309e603ac06a809f000e208429284b1096e130426b8fb0813f0aec5bc8fb309e61cd469a810b1f3e0b7416c8fab1f3a188441188130e9e027c7d88421096e128a04fcb791f6603ac06987432a1a3d5c10e92ef28520a741ca89f3013d1d0e25884c10e8518865bc8fb301d6149425884b71f7218847d847439f5a1094972473580f2079c58242bb9f760aec345cf9f0216043c20cc0d116650aee5bc86a11f65095e2c68faf1f6e2de47d981051f3e095c15d82df8d423eea15dcfb71f62040c78881c5020a3e7c0808d3516f23ecc16f8f9d05b20aec39a42df9f6204140808d3516f23ecc06982df04ce0adc97742679a6a521c1338f5685bf2de47d9874322520aec8f24257820a3e7c5bc8fb309e603ac12b87430e9644a441382df0a4a1a8420c84b125ca3eea12bc1031e2207140828f9f00de2de47d984f301d6095c29286a109623ee47dd86211f3a4b14345914d05bd1886a2695450c421b12345c0d50836135eb698fac85bf2de47d981051f3e1a847dd81011a6a21c415dc60b2451095e081810100de2de47d984f301d62094410914d18ae04147cf81011a6a2de47d980d505be0b647dd8f9d04ae12bcaba803708320aeca1488710c161d9a12bc1051f3e0b647ce82df1f76040469a8b791f66) (q (ReplayFast.packedGroup 6 0xeac0bd819f071d13562b984d51e0913961f783f5075e14ec0978539228205bc2b7857330ae109484044d7a6c61594a3f44c7984205145e644c19636456459a44b78cfe4b3a238c5772ef90a5614a8b288383197c0e044558ade14fcb3095f888935b2c0f444438626637a21bd0cd20ca14648504419874e5794b6c440b94fe4b3a201ce61139253721f2d231245e104a1d0c18706990e263628cc11c510e066f28ded04f2333a1b1c5dd0c0d0c8ec018f808613293cbdd8a3086073f646ab42f9806651d2179c84531010bb613c89a685bf1e3454d8a8704762ae216cca35150629f4522974d14250aee6728f82852b3adc5ff428b874a0b54a5980ab052600e212ac67f0cee095213ac097197e06743c187b8818f0ccca0886b1018d099e33f8d9682ef45dc0bb42578ab6160ca4f4231b0ea11446ed8a3e839f0a241c393ae839b079442f40f181de03c479441cb87460a441e5839c839319cc3cf962f25ce0f240c282910392350c2218e74839319cc22a80ab295907062bb96ee837b197c33f950e832b016409181a50275063e7528580831b096c0024189875a02b422488d482e71b4481c8616827f46bc30884c7101904d66b1827b1fd104ae4ee8d62823f35ac6618f4082131b2c14541019e2a343207ec32104960404084811f02564f9c07e830f061a2a7a095c1010212199c08f812b04960c841be8f6906265a4c586412bad262a1208fc12b02022a2c08f830f0626042409a8877108214e4218943b19c504d637786d3151d04ae09585631bb104ae545811f06260c3c08481010b2a2a3c565888d10ee21d43698595061e0c4c095967719c504ae54284310bd257b4ae983a12db22a2208fc11f0212040408d93e71149047e08083210256040408486670da622cc70684f50dde21dcafb832106fa3f9c3258493090e11ec3058d491fb63f7486380410bd2106c2308807101e1d2cc848239046e08c4489872f027e14d4757886f28f2047c77c412b86fa15747f1411b954608dc588410986422cec084811b0c96182c09a824b06fa3c840958d4902be059475791b11cad04ae245849108fe04aa09ac10916760c841be816302ce057472b8d4922963aba095cf691fb63f847ee804f23160e0420d8df9100e4994028411b96760c8408d410996760c84084864b02370df47f3410996760424190860b06fa3f9c7f1848708f612347ed8fdd1fc2013c20d838124c6201a084cb3b04960c8407e41018642092c9bc8ce501fb0df47b440f986220d0c3e387d322ae0e24557876d158903ce7488d2702b63c1a075c8632555031e332828906664a3a05dcdfd28cd028e7fd8d8b04fa3e6a04fc08d01224efc0068924813b1c54388913916b5020632690552df901165ed8f2a804f1a0c5814017a082387425d904e80130e54bfa40079e9a01242608a78800b002478880071a6a02040028b4d1f65001e0028fb309223ee2002c045000e00247888005002e028c04e8d35013e001402280091e22005c0518205004e02ec063872707c6001c04e829d2a520b1c1628f9f290e471c13340a3800e44840048f1103aa34d42b18fa4804f005c022800700123c4400281fb013a34d4013809fa26e5934724801f02ae053474e4027800a00247888007008a005c0fd809d1a6a03e439383e3004e3ebc278806f058e54a47ab82bd058a027a04ed2c124661cda00bc0072242009c7d780091e220014022820703aa3a740ec8fb70aa2074c779808703ae3eac0de909d04124acc278806f000e34d407c81571c924ac47cf86a105ba3eec3ad869b229a005a022c00700123c440d58e49008a34d40ab8e9d013a002478881d51671027e7cf94872e863e7204ec00700123c440d58e49008a34d40b28fb501f2068477981af004e3ebc278806f000a16dc2df8fb70e2e072c04e8fad00ba47b427092ed0166099c7cf82bd0e8e4b147ce409d800e002478881a11de606ac72480451a6a05947da85b71f6e072c2df859502ae3a740ea803f004e046c0438faf013a027c2dc8fb0813f00247888007035e1c5c0228d3501f206ac72481a11de6046c0c580271f5e13c403784d92b0234a47ce9487224e4a347d5409d883603e42788e3924ae24dc16b84b32592249c7d8850f0d0e3eea022d121000d009e0039121000e002478880451c9206ac69a8027000a02740ea93f5040d027669a809f1f49011669a8165013e3ed2013c00700123c4400280271c92059423840278eb206ac89b84e12a52075429b8fa4800f02740228e9d004e3eb40038d34813b009c7d6800500ad0116022809d1a6901160048f1103aa053400f8044813b002478891b11c92009c7d6816504ae3ed204dd3c5145102067da8fa502ca46c472440279bd21304218851900123c44040809b004e0364946809d2319009e0048f11004e34d403484c1251a028c14e92b50eaa209c44885951b260024788840308160a7495a874d1f56009c07591eb056a1c5a075cfab01e6021440881cd0392296a051c0091e224a347d580271a6a01a40798085000a028c0c592730e9a1fec07540a380123c449468fab004e34d403484c101e6021400280a31046208440980eb86460b5c17682f3102201f47ce8fbb03923edc32882d8814722442ca91da813b3eac0478091012648147798f9d09ca0e0c4b8409b810234d46f48f9f013a) (ReplayFast.packedGroup 6 0x3e62b287230a7210c426b80f90baa15fc8798b0b15c903e69b184d70aca1c8c29c8f05033e03e437283f1216d03e60c0873326c6513ca2a819f17aa1c8c2b2874f06be05bc097949d27b20dd4402880d153a2b3418880f911260ebc9408a88901b3a7c1de9141154520160b7870d15362abc55e80f91c3e0ebc9408a8689af4d8c09785650e4614e478284d703024ddc5648aed100a3a7c8718ab8900b2a9c5768ad721be1b641db8e2d0f8e079c83496e90b8d20062b287708ff720f444c87f1105a1f5c1dc965f07d20c5c2df47ed845e04bc99f889689ab135429c47b9ac7e1ee228ec7230a391ee63378eb08f3b554489d47958d7e4922265c6710995080e39382028bc7178c9a6478d8bb645423c3c1c730b51dce36795ce8ee319844d0476780f238ea3aad877161d1d3e02995488e87608ca5642ff85fe45a239bc66916291b46335930684070344101468b84021c9c0d64687826615e40cc465183e622fa326c1771d75190e1d58980826303fc27981308be708d4ae245dd8302615a2dfc32b2bc6560c9a790b10a020714a7744bf97ea0ee462543bf83d217cc2df83bf177a2ec21dfc3bf17561cd42f983a90dd612fc33b80a8877f16fc1a4865f0be60f8c49a8939077e36c45528bb10bba0dfc97382850cfe5cac1ed95a522ea0c5418381d110ee21f41e391150e761f9c99793710d4917762df85f3077e36c45d8868b0e690efe39a86750be60efcafd8bb0877f2eb42df85f30e6a1b449969649077d16fe5528b6f0b7e2ec42ee8bab2ba22eb445387348b7f16fc2eecb6f0be60cfc5d885f30e4a197c39a829d126a24e433f90f30d0e2eb420185dc8be717cc5d581e90c9a19445c545f3971619340f4867f0be61cdc5d687351276176c552831321d22ec43218b911ce119365c5864d16de2a94189963d03d119360f4867f0cbe1cd45c587430d4e142c43183af286a44541d2833507320a1432691648e875f245c547378e6e2ec412c8737176245d443a906910ee44545c587352f6e050c1d2833503d2197c998473797161cdc5b79503113621349bb8bab16ae2a9239bc5bf0d061b5c5c587350cce2a94189949513be1a9ca1a8863074a0cd40f4911526611cd63788bb114fe2c4c552830d03d219943538863108262042df40eba22a03aa378c1e91626630c55246bb877a073a345caa5028645d444087f925061a2c4ac8b8a8d17176c49d868b145a43e45cb8839233637f2345d17510ea41a42ed893b03d25b2c3228eb91ce10efe0a183e30dde21d4834887d0e760a7449a8939175a5264ad1868303a20efc9418e0d2d6e432c86a81e8897f2ec45d086d3172e07a433f84be8d0f10c4b674651972e19fc3284685a8924f4425991e88ca319445d884bf0da62e82340c3370d8912fe2e886690dde12fc4fa46518ba219a42b38aa506261a9c4318841126519362e885d71756576c5d645f3acca07a432f83e30be61ac42e686b30bae43f45d6943507722dbc3738621866a1b122f9cba12cca07a432f8e790db22ec42dc86c90b7f4ddc5d545b9910e47bc424857f309619522c6c6672bcd1616b8e87d88aeb19ac65645538a725a4429f4433a3a2267a198c30d046a45ecb60432f958e00642dc8ac718120c4c5bf8019178a1884614858511b630920a1cac7065e050c611432f865e4ddc614432f803219345bf41438032050c61485e92d8e163218cc667047253d20a1c019178a0c645bf4019803230a40a1812f26c9050e00c8c29065e050c6088669003230a45bf937718462b1c11c83130c7e0d1c43187cd24de1ab442284bd0be10cbe5de8c0882870064a1f8c2880332dfc4bb897b0dd616fc60485f30ca20064258844718361b4c37794fd10ee21f443a88810d721aec197833110821f2488a873b10521fe41a3822f00f6308c9f38667047a553c59790b517ae106c20e8a4b184e501cbcb88150aea47cc85e85530d0207449d691a880f745f41be8cbc803317cc5bf80191846225ca039694803317cc5bf9439047a08cc608866930f21944949924f026e04e44bb897b12fa306ca0386d30de24ff443b887d10fe220435c83290662210439d873d0ff2549c6ff90bd086612f46128019126e1a94356816b02da1a140a1807a8ca32dfc60d86d30dde53f443b86b910821f241a3822f1b12304444b853f128e308a2f9c5f3025e306c36986ef11021fe43288c112682308c3338b7f27ce5a4c7e48b2e8ca304bc2f986690a7e23ac218844b24b230922f9cb7f0266292a2dfcb7f0ca2292c09985bf08962dfc60d86d30dde21dc43e87c90e760d1c1178a391ace013461280c5184e17cca03906c8ca32b1c5bf8c1b0de221dc4208651025e4d04611893f04724ffa328cc1b0de221dc3e48ac716fe25f4add8c23089628fcad08d668c9b188456345bf98462dfc3678ac70cce62ec8c0458d8b7e1632310c6eb0c4230945e285db22aa359a310cc292bd62f122f4c58d158d1776a25884110c620fc83486670d06568c1b294992a06497c35345bf8b0a16e66118bc518123b3c9388b7e8b0b2f1460485db0c86309cb8f924311322cbc3e48585305916366128b7f2f7a53522c2c22f2c662dfa28ec7251d9d143e34196ba89ef07a427b850f28762e02287c1e919e613dca1d83bd16e113de0f4884110c619fc35342cfa19a5144167920e89eb)))) (q (q (ReplayFast.packedGroup 6 0x460c2eac3af019d103e245854086a3103c32483512f0e152a1a8c193081e19240ab83510bae32022a5c6830dae064c39290e317d6173c33382390c7e363421b889110c62f0c6fb861917b90d460c986830dae1c940678157077a30744a5988f18ba10dc2a5415784b60cac36f85cf047224fc41f88470fa61e943e883510502055caf4454b92fe31da207c60b0756438c0bb86930d063bac6c5815f20b50d963468b5284a74d6458c419383261c9438186c121c62db406783af077a412c5be41938c922e8c8718b6d0ed22c4439298d1172a064c33e81e88327173c8718b6d12fe1a2c1df418d84a61c9438590e3031a064c3248b708327094c871818d1536094c0c68365077e32840c9908f0afe17521b2c25321c6064c341872516da1c1c366972513be2a6a0c6c40f04a6064c4c7872521c60d9455186bd031a249c5884365881e064c12987250e161c1c4c790e3028a152c8738539086224941b283be8a970634aa89559231244b4826440f84a6064c392870b0e0e438c3248aa7174606340a286830f8a4624763425383265e1c29c843104a624d4207857f04a614e40c997870e4a263c38590e30c921e9c5768583174e2bd2207c193293222643e4895504a7064c34185392f0e1c94385898f21c6192424584731106094c55c840f2932226444e87c90e76437c5e383a30f6a241434986a7000a09ec095440f8afe160c5d38bf284a7438c39281930e161924441853909161a0c21887070d9a173c333944b161620fc42090691066218c53095a329e6541435383af04a6152c1808a552fe6103c1d18310926b512cad4884691072ad45f586bd04722c841d489b68f6b199c33490e717c11e9e195825b04fe001448283a91bc653545b04193832614e2127c66b0211064e12781930f4e5e1c392870b131e438c3248483049610c444187b516be2c9454a832b06311ed6218893515761ed457e49358cd610c411a893529ee2fea49ac32b21a23dfc2d08f7c91072fd46458b590f6b0cac11d948e89eb322cbae8c90849f1c9412783a920e25b4c0c993bb0ad9093e39290e303260394226853b284a57e40c084f483271c9465093630a72018409d819302460ea48388f0483271e9c39285390e164d8c6508061027600cc1278123126a5e1c4c790e30e9e09c40c9948707e210c495492ad0bf242bc4418bfb14822f8c3da8b2491070cac4418319046a2d7a0c9ca0f152a2bbc55d866b065605141af90d11cde44dc0c98db692670c3465f47a792661c94385898f21c62dcc29c843126ee2ecc5d3857f0f4e07a249ad0e3295d24ce4c7893326ee2eca499c98f21ce2e6c1df89330b061c9438386cd0cda147c53f90b29267263c5d2492787522412492c6830b065c94585889d0c921cec30c8ae2920b0eccaac840e91d3156c47348e3a40642da41cc6c91cf91cc624285388bb34a5c0f4455d8aba176432f959a8abb23a439893010ab91cc62ec920a8abb157464045d98e62155c2ec853b0a7204bc78281811072112c2ae8c1d2bbe2e8a41cc5570a7210c4386844f28821574c3485d927b2155c64293a510711cc685788e28bb3155c39886d30a7614e4873812f0862112c2ec93872cc6085c11795c28bb3085c11781e90bb21c34b494821b0f207a2398c55727b214ec29c90e710420184218843d0896085c1fd80390b62088436687310e1a08649c3828d28823212471c5570abe14ec29c812f077e10c4474844b2b56534a46dd0df0285133686b91d303ce155c0dd8541012a13320dac3ab036a51e48178563219a121458c48bf868607a20a3c8db19aa22fc0ac814691b7238c66b827d04f638f245fccd5297d22ce06d8e590eb90ba6c728f4a827f0ba409f44ef951a0c3c56841bfae262a42080c1011ced01ae0df808700d63b7467c8edb09de64fa035c1bf010e01ac0ad811d1af235dc20e976e914b347c7a88e88913f3c3478c82771e51224ea768a5d14311ade9bb86b717e522464488bdf0cce43cc5fa89f7107e2104424886317ee550448248919bee5ef45da8bf6902f45bc0a146b7877e0cfc5fc85670e4a2adc879823917ea1adc51e813319b91ade19f8bf90e4a2fdca7088470fa245bc0a184d528c9194e2c186b70ca61a262ad8aaa8ca707b42ca86890d6e12c49d3851f0316194c65346898d6e12c4334851f11221a2434185950db2160c2bc8817196a07b465492090a0a140c6588cb3084247f4c2848918b061b6485948178cfe47bc44893a7102e32da448ccb929be32d235bc579117e224434f86b71936223644696cc8d6f50fc35b4891a6ee1adcaed869f112201d235bc8a5112615e40c58583112222cc46d91c51132227c923883b0d6d236e2bc85830ab607b480f8c6d17c2191c7c948b38af222cc4428c37117f491c41b961c916715e444c88a1248e1fe49268c36914b4ddc449c69f0af231d412bc1ed04ad1a7e2bc869e91235c94446c89f10765872438c67f192121be19591d927d521a6885820e90bf15dc94348398dce1a02412c6d52d79208e1898a749043439c85d4815a18a21e4a1b8340901b3e9c44b41318cbe45d4367867f21d2566c43e91c307b6569416e857b0e7604c43524805862643a226ac18109a91cce2bb89c289af0ef4b80436586ca135c28c857f0b01135e2b287231616457c6cd84310a3211642a0874f092d) (q (ReplayFast.packedGroup 6 0x19fc77240ef80be01c4871805d075652bc741806b015e0a7455988d911ba062c1f180151d96070c4c08abd058a0ad46dd8eab01de0264171874d0ea620443c5851b03ea1b642c18cde815f092c16f8e95029e007c4eb405f875601c49ea806b00ba1c948718145156602bc125805f01a6034406a8e31019e2adc83281cd26fd017e0578a15049608bc03590e300ba05145598a9b027a0eac03893d50e4a495458c92cb00be087483e82c730de0b0c0b78413075e033c8ac86b7155e1bb491040af80ba0eac03893d50e4a438c08586ed020e02bc08d801506364e1208dc18d21c601740a28a9b07564f5468184e5155d041e39290cd20ca0eac87180d30226041c20981cd036d042e03590e300ba0514559813d00e2446c06780150236042c18e82df298d046e41c805d028a438c0358ab32236033c28f92d302b604046bc85310a0e14241da410180ae475c2a040af828a04f416f94c71e16475c0aa80ae819f0ebc2bb805d0a3e239a038c18d107201ac02e872521c60f8c0f383f5080a48c40fe8201019e01c414e818b1d963ad416e81011d2a484c67c811b024b3bb46dd411b8592544a080c2dd031645246dd912103560684a8982bd19f239cc3c48d44819f48c40f3818b0496033c74a8ecb1d6a0b748a48dbb03564ecc2a040cf907201c60a2911b25a62aca035c3ab031a017439290e307c605dc46f98d1130201ac1fa840504025174038814515362ae455e8aaf20de2a1a038c24b03163a547658eb51bb20b748a48dbb224206ac0d084df09b233e40578e731dba299c01f926100e101ae39288df31a2092c1d5898121c601740bb80cf015e040408d8125028a3a54755806b150a2a4c54b93eb0f9a21143b8406b842a3a0c0c6829f05463ad46dd83f32156137c0ca84e109b233cc67c8e731da20b8c6aa804100d504961258abd155e2a1c16f82891ec9046e12897fd0029040639281931bed033e09797f7224206ea057c24b1c4e390c0a282de80bb01745518725015e0eac879937715de2bb429d8539025e10c4a2588470fa21c5c26a90df158902be02e8aa321c62ad4504813327d61f3442286cb0fa202bc575937715da200457840af8af24ddcace8aec80bb017439294bc80bb02bc871818d019e439c9bb805d045e046c12d81012aaa053caa8887b024a2c64129840504a9049605790e3019e439c9bb805d045e046c12d81012aaa053caa8887b19b23344725411b96da06cc5ee8beb0cda34c2080c22f00f2550c0808b6d036633745f5410184b61e845d18a69190204cc6f140afa6ee0174067887b21c629ac5d28bed18fe04cc195854108620c6202ed0e300ba2fb45d2937718fe5d34642405d8a7604bc9bb90e721c602bc02e8bdd17d619b405ac2391a61017605790e30a7604bc9bb87250dbe096c02e91912156054c1d48413075e21ba02ec25b015e063487180cf0a764a74138805d26ee02d40928101080a046c0a941259152051c69d815d19d5046e02e818d019e14ec9bb92010df2202c09285ae815f063487180cf0a764a74138805d21ce4ddc05a8b6d172a2e8c12d866d0236051c0578cc503d219f448084bb080502be0c6805d21c64ddc06780b50a764a741388b6d04b602bc1d48725232242ac2ea8412828f01e413e81471a5a10143b3414782be059c73b84051d35046e0a387a0815f2e8c08d80af028f3f1c7af40b5a2b64d648bb814f246233bc019801f006a09c44a48191149228ac51d8a6b14d2096c11c83bd1eb102be5b68ba51622555c5d1405d819e1c948719121016a017483082712aa209ccaac802101a602c491b80ae816b192438184dd0d7e61d405a8675305a499ca13962880bb448406790e300ba21ecaaa814f13d6479c58c405da1ce033c39290e300ba053c182801f075202da02ed121019e051c351805d31563b5a0a3c18d2242033c1578331080a051c6964331855e2c62182c14f07ca007cc5542af89da1d9212ac1650609094e69d816302b234349188cea83672db40998a3a83270804a0240cf819e1c940c994bd1749064e067819304a619243238c7f047206cc62f8255190906ce8718bed0db606ca129c193019e1c9438186cd0dc6634462f937718fe08e40d9cc850cd219fc71084370a3e31e20c9c0cf0e4a438c0c9807903661c0c3718bed16a20c345a3866b2d5204243e6873b04a61aa413fc67f1909094e28c84c3093e111c62f41b3819e438c324864718fe2fb45a8832b170632120c9c0cf21c606cc32381928367033c39290e30e061b8c0c9cbed16a20cac1984157876657ba067c19321c60d44067864902a7055c13f86bd17d5033e1a881930e4a438c38186c1036644841298b21019e0ebc1de8b2d1dd205e40a981a1034a331a129c095046a0c3433582af0d061eec43592aa836706cc207938d2115055e5908157169d06ce871818d06a2182c0d991770a961da42028d3f294a4184051896306c906ce871818d0c1606cc20292311b065294830955101461eb41b241b384a606ca3b4c40f07564f5439287030d7e1b041a8860b21c6152c346955923ba47c47818113129a08b4593468d9a7e0ecc00a454ba1ee092a207c35121c614ec8eb90ab021a005486696d922150d461a8840f0a761c9438186c121c6475c8559183221604348668170881f0d443928649081e04bc8eb90ab0a96) (ReplayFast.packedGroup 6 0x4d2c42e87e32aee261c1e4896b0db6569a167c2cf26220732167c923059327ec485894f0cca0214044823505921ec415642c981160224ab042c7810a02249a592f516e90b0e4a781cd01120b0c7e8890b13de08e468c89fa85870b0c4c381cd241e0c0404280891246242c11a82fd0652412a161d577055f1f8442982558112022c99789fa84a755dc4a74251ad52242a11ed3372aed07360e6822d8ace004a110c08b010a385a10fc5790aee22f20e6c08b0112253c4fd81cd130e55dc0fec9430fc107364fd81cd119e0eac4f296d9313225ac36d8181010e022c04280890cfe07d4ad389bd075e02b4b16839d19f6375a0fac08b010a02245199327265d07364a789e50af21b2c0e1c08b01124bfc4fd41b58862022c042808916ea27bc2658451137906ce2f386eb01f906b69f3829d0de245d443a906910fa1cec0f485c12c19064e1258e448323007493f418d879e4a220bbc8db077d01166928044820f47ec1664045a36e0b52017c3d9008900b6017802d020d055e1a3928282a700e44e3987e81eb03d407d8d52828f5984126412584723e3a08dd44307ee0dc2089d6e50ed5042e1a083be820f00e4b72813a81f30efca7c81ed144d01ae7a78ff500d503be176812a819f1c3c86887d1065a0d1c5678235166902be53296d880c7018c02a849680e35634c1480292d45017e8d3841680bb1c9c484404796aa0cfc5a7403b84364ca2009c53921c601c40c680130e4a1be4a5e844d087a09c49ec82270711004e39294bd031a01c424586f90862033c01d90e300ba0eac0bb804721ce004c3928473133641f4180840507e619742fc93d5136a04e421e8a51045234cc685869309ee08e4679935f0ab6017c3b38d711a763dbc5fd4071819e00ec1d5872521c61c0c36086bf0dc61c5c29d939700e2448402b90ab232210f4066918330de055c66d8869072a08b2038d0e30026011c01d80cf0e4a1c0c371853b026e4e5c21e8071015e1a340cf81f7284902be01d8725272e0eac38187170d7e1b04067804721ce06348718405015e044c9ea853123e2336c15a822c80e300ec39283ab0e061c5c37186bf0d82033c009818d21c63c0c24e80e701aa4264038822d28d234fa067c03b07561c9406785390bfe1c5a067c539031a018c126821f0442033c37c86c4819f1c9487394bd008e14ec06780ef274e55ca077c56d1d4a515a067c7250076092ca5e853b025e0eac38b82c3045e011c03c921324aa121420988a3075e1c9438186cd008e004c8718081077e1adca7184f4815f52f4aac4071819e1b8c314870280773a5c873803a80b7340c1cd40478e4a01c42e385cb26ee0634023824b075257ec161841321e2438caa890e700b6041c00985391646136a023c72500e206b408380f901de1c9403885cb0a5e0174871818d015e43c48738013249614ec226810b1336011c1f982cf0ead042e0ab929d04e1011e6da80470701041e392874f26c503e621e80230e4a01c42e5852f041e03bc24d85410d1613b2077c72500e2172c23793f480e34ddc9b18201031a1014871872500ba02bc87880130e9e13b494e887b04e2266c69f807108f24ce2067c27301ce3452057d231308a171a038c51124ee191c848405f828a1d9c67c4013a1ce004c29d403b9e0a14e200ac6cb1555004e00984ed0b5e14e41fd93e8802714ec02e80130e4a43cc9bb855b075600543a7871715ea2bdc32e80ae802b04bc871805d00261c94879855b20fa197400a8aa915762bdc195819301f2434200ac72521c6063402e83ab027204bc00990f326ee156c02f801507ea08040cf93d915ea0efc528832b006e26cc2f490df0f8e1f4c1de876c802b017c392803b21c601741d5817720fa04e400990f3002a4ddc2ad93d514a200dc03883bf01de150c0678101aa8e49dc2b640ef95ea197419585cf264a2952067ce7f02ce33d2057c5cf14c2210499294dc80e30eac01d90e302ee004c345806b99fa059c743405f80ba004c9bb855b21c62ae455b9065219a15fc28c915e80770174009855b21c6057c0ae911b0402433429781b50d16475c68e4013a6ee004a00ac6dd0dc22aea009d0e3295e01ac0098aa115c6017c038872523fe41f429c84311dc6005424597f6802b2b9c2e885eb108e1f4486f84d51585004e87194af015e017c03883ab0316063402e90e307c63a0c00983af07e63ad407d8015019e3a5401d912119f2190c15e8eab0f521efc84386390fa9033e1f190e3031a017c1f98eb5019e0a740c5910924aa3a8c67c864305b60b2409240cf853a3ad40c580d3014236ec01d8e952aca3a8c16d90a3009200f47688cf909163b8a01dcdbb1d6a08bc8ae95f30595005602f80ef0a32092c74a8013075e017400a8dd90aee23a200ac06b0cf25142009c05f00e20eac00a803b01de044c009912123ae06ea009c05f00e2005401d91dd07564f5407780131dca01ac8f893a121e2044c1258e951632190c067913081df092c74a90cd1dba147c6ec40cf929a50c475581a5054636ea01dc071002a0c74080805f00e2005418e803b053a3a0c0c58cf901ea190c1628dbb01321d443a38e8c807700ec1078cf9008200f474a82c11b7502be02f807100d60eac8718a9b157202bca5780cf002a03bc11e8e9505862602067c05f21c652bc0358ab300e2033c55b82ff157a))) (q (ReplayFast.packedGroup 6 0x21c044896d1346197c02840098022003c00440b9800606d4043808911724d1c45d400f81160224997885d0fc6000c043800f268e02e445c400f836a003a05cc08b01124cbc42e87e30f0a021c0429347125207ac0604009836a004400480870112260c4d189e1268e0edc3f189cd11421b6438f857f014315940c740118012000c1d280a10172004406188cb137227842bd92eb2bc9030e001808b0112197c997867f10ba44543c288630186049cbab88ac824f021c042857b03d6066a061c3a50012000c0438085117a26bcaf281eb0992030609981968023087c060865f03ea004445e40c1919626e496f92d725c10046045808925be1e043c28853002102e605083a5036a268c4c681b5000622ec2bd86630012022c0428089265e19fc0fa885b132e207c391931b27f2264428c8565133a1b642e185d11fdd0286a1f8009800606d404580891352233c00485790af627944de89d30db20b2449189fb2b4e0ebc1db89870ac61cb2004c1c30d96253a001c0090f62212400182548013000c0048923036a0b1c4d440098006021c0428089017206044fd80091b8e374467d867f1bad002600180b9036a27ecaaf8853113a00240c5835b1352020c05093130afe163c2c8958301d225ac1489668817f158c52840b98006261c00182af04a50026001808b011227ec00487f1222a4cba004c003001225ac05c89871ff20ebc0da89a921b6279205cc1b5000626a44a786cb0172248c4f28087011255dc11e95b50fba455c097822f0fe23e8442f89bc8173000c0438089129e0a3c4c395b5046a242a004c003129e000c4f280830012248c05c8987017e15dc4de80ad268662cc0c08139026e054a05fc0030d96022c04489fb263227bc01489bd0cc64bda05cc003036a26a4365808706960ec4c2489bd22ae217a004c003036a26a4042808904a207343e64003836a000c00440738dca48e2004c0092db201cc0048087011202e49a383b70fba1fc41f397f1017e0c2c0f98918817f436c47a40b98012050c48a8085011224a447081f3061608d4153919c80e7002448b896d010e022449695b5046a2392018c08501121b444d140118cb61ac43874009a87e00241d68011003706dc2b781d92849004600d8010801f25b4abb892c80130024056800f017202b40438089006201cc05f80c11dee3bf417b83dc8183021c044851f12de4d1c3f188a1110a26b205fc0ad017e147c1db896e817f0eb404380891dee0af438b8efb0dfa3c0205cce650ef215c2039c087011226344b685770cd2014697d892c80634c4ca09857f2cba00c44c681f5134500c60458089006226e44ad86db0772569a018d2e103ea2064adf8966801f0024056808b0112265c007941313c219fc997965d10a6258444e95e2801f265c043808b0112003a004c087011602240c08009132e003e4f0832f265e4f3c9a34009830202b40078008803700240c0800e8023021c0458089132e2784997885d0fc64d1c0c08142801f021c0458085011228cc40c915703ea260c9a389a28013021c0458089131a26e4997885d0fc606049a3896e800706d4043808b011201441d695e500060af40048ef5034a06847298f1d0aca058c7ea40098e46634400494fb27e900261d695e5001207e41b7936280131c8c03940038e4663444a9808b010a02240018e071be258446f781810ad637d4a3c8db30aa226444e28975139a0edc81b867f07fd000e2b281a91ba2022c04283ad2bca0ae46f082b51bf61c8c70980031c2a171c2e181f91a7a38640078e0b0a8a00446f5822300121c6470240118116021470580b9018602fc06082772586049a007c08b010a11e470b4003810a022c0d48dd1075a579415c8de1056a37ec14e87230b2a062c0ef80111c0a000c705800f0f8637740ff85bb003638443508e18801f022c042827d199611fc70b40039ba2077c042808b1c2616540c5800f1bd6564c0be80031bba1bb42e587c3006209f40868cca800737440458085033e2e7400181591b71003e2ca818b0116021413b800f0f863772008c2f726660e5437291ce801f37440ef8011001e022c04281ff0036342470c41a9875a579415c82b50e4663440078087010a58440d48dc9036e370c6e781f903fe0884ac98dc504ee15bc00d94fb1bae38cc6e6422183fe07e414884811c8e16020d4c1810e4615ac9b192b700e5068e3ac904680a342bc02893770cf1014685790f10ad21c8caf282cf0346171c02881a70352077cc8d8b19092215ac11040518e4615a42e383a721e20b8c0d8805126a2007c8dd8b1885c70e2c04380850112371c6e890792a8a37146eb86111b9e11e46ea41a38a52020caf28723010e021404485bb2a26068c48f8dd31b8e374417b8cfb1b961c646eb42cfabca0e9c1c58723010e0214044969d0b864d9c0ff95130346371c6e8801b20f2375c6e286112a8e373a163c08501121b420e6c7b70da106d60e681b50587159400941b58586233c171892313f6073416789ef0cbe0b1c043808b010a02243cf894f130e0e343f087b7103a214c0da82ad179e196a171c2c7213e0732167c2c713f60734167909f12450b3e9a5885d0f761984167890a858f27ec16188cf039a1c9c38a894f25d615ec4de9071247a248c16389ee859f021404484b8858727ec4a782c3075e022c04482cf13de) (q (ReplayFast.packedGroup 6 0x49bc3f8886304be1ab21b1d11904b9000e364800285cf1a0c36b882d21fa491c9e891ef109a218c0e894f30d4e0b9c12a4357861e60921a8c5d10d09099e36b867f04ce277c9cc432386463e1218cc67f06310d2e8c381e7076e2842198c6cb00075e2c001432f8cd217ea18cc857113658dc3cd430b8a1a4652182c66912e50aee12582ba85fb376440b83be85eb3d8451742a7a8ee0a9c9dc9606854f51dc1df8a2f174615e42ac98a503d109fe334929684a7340c0c2839a83d7257400782f5207505566b98ed502b63d1a050c3bf22de0cba03dc6c70de621dc43e873b10ea41a40f492830b8220f2009c00f077e07a42af86f310ea41a4b66400f8026028403a8259001e31fc03d80a100ea225c117801318862e943658c5f22ea205443b87f30f920d1c8b7812f183e3214c5f939114d503ee47190888143003c9bb8c7e80f72e945778013188601ec3e888810f921fc40508c1f001e31fc13f80290c1e29aa050c00f18fe09fc4e58fa708a24cfc0098c43005229ac1d28e69014260fc21990a9024607ac97e839a8143155c37d86f300e901ee13f800f18fe4cfc0978fa700264fac1a390df17da08bc60f87af1cd21bec03d400f86622bbc0078c79174a49bc2bb943f18bd003e007801318862e9413f8d8f0cce3fb41898c1f074a01cc1d78c850cfe142a007cbed001e31e40098c4307722e940508899113622843e487d70ff24fac995815507d102860098c43174a560c2bf80fb110202848ba807481f7578cac1850107720cac3fc87d10e7e0f9c1f49633216203ec0e28252801f004c6218bed07722e9436482fd18be15dc0078df30cda1874908873f113203ec15342fd8026310c5d282fd2e3e321217ec013188609fc44c88a10f921fe47df966714d509fe5d282fd18fe2d440098c4304fe0d5a17ecb5126ee0d2c03a401395de2e946428013060a0bf46808c7e85fb0ea417e872527f10c16642830b174a1b2ca0c8b5080272e9417e8013063208e4182431986162e9417e8013176a0c1663f830505fa1c942bc857714d6490462f430b974a0bf4195832d17da0dcc60f42fd974a0bf463f830b00ea0bf463f917510ee210418c42fd80ea2e9417e8b5107520d4463c867521050d6e29f980707f90d461988c7f00ea0d44367917510fa1cec1ad8c5f08a200a453585390af2155cc528c8486b749a4642435196a20d2e17e8ba4866301d45d2917510ee2104577823906335384642430b84722bba182c56518f10bf614e89cb060a45d417e88770f920314117916f2db2307a062c0c50bea359a06fc32b0daa6284117889701be4cfa182ca6b0d9645d417e887718f254dc64242fda2ea21dc3e482fd05ff3cd41a342fd846a2bba128c0ff09e607fa0b9c6830b9e199c1a4917502e65774287964107b621f48e0884f0e761e64a8296b709e203fc12842f78cd608d49f242e3888a0d8a167c6e704d50b261d381810eea3672163c329283614fa15ac5db114e359c3738fbc855f07a4b66926917290ab6125821685572b3c56481ad151108f611e951e8007000c3fd4131800604c2153c0030b7d01f6001807c851f000c41742898006449212ac0032195094e00194ee84a3000c9ce423d80061cba111c0030e55088600187608197000c065421f80061d6a0ffc0030ebd07f600187bc83eb31d45a582891831077e33f8b6683b3199c364918e839b3a1444981ad2a150726ad7826e8387619468741b5a39605020d4c2351265068603d933e833719a4c0a419782664f020c7c429085a19020c4c5072c8905f636d9590824f19fc54140f581c60f449d5836681e33c149fa40c3825e0622060d7970173451c38d4097a63a5b0a045c1950add02265cf8a35012e2c6a043c8a502ba059c67f4085a5662472028d5c70ca900c607a80f11bbd002633296f48007002443b80c1000601441f180b913da45d443b877d0f66021401889210052232c96f930113c10216042838b000602e44dc80510d9e1a0c3348e0d0626240a042c003017227b402883e304b2021c044917510ee1f749a38f451305020e2ed86c480a3000c02886ef0d9e000a028c051010621dc0938003067e27b40618877024e21dc0428fd1011502163be8087010a1c34334817d11960674097933f1371022e43b881b10f2000c363808b010a2784519817d2136232a0bec0291371049e88a955e818721dc88a808b01124cbc001833f10ee1f243d980850112259c4f689210cd607a49f587ed0559020e02888770106030633391152696000c0f498791205020e05c8083017207a2041c8770182030c1d181272ada2484041908313c1020e40d80830116021451981c91371049e43b87b3010a022433582ab061a240a061c7dd2aee260a060c9ed0173000c04580892b2e45d2028c08b011202e443b911500a102e600186ef0da62642004d1750007000c0da808b011200243d8884900a34cbc4d14009836a000c4728009122e0214044866b061a0aaa001c00900a2244c02880030012021c04281eb0266065c3c187f7296a234a028c003010a022418786d10f6e1fd447c40118fb64662001c003036a22ec00488b10116021404486d10f62212499788ca801f1b2494c40098022000c04580890012003c46581fd0171003e043808b011215e400792df0f021dec4299157265e4d1c4c1400f836a) (ReplayFast.packedGroup 6 0x47142aa83bd113218e45d44031a1ce00c42468055220e192a02ac4470a7e06542b7857f00620074223853f21ce158c2468493080612a402c84ab08f604bc2ab950906f21ba43498593028246547148da501c636a48ba825910ee21fc4a4840d0f9220eccaf91dd230a05dc87788d500aa01ec6698a4e80ab001434980ef004d00c6223853f0062448403284992a8e0152032c4470a7e134c02ac1950ae500c68738563003a54249ec844706f200c4339910702ae08c402e8455010a4df2018d0e7003a0de42b19509088e14fc8058ec50dd210a434994091c5240548168f170136001420d800f1f06084c0a2813e803b029400e80f5287e03f200ec4470a7201542478557014a03d41258bbd0a56111c9ec853f003a08ac2178076803b2ef402a80f50a5a149c9ec818d088e14fc00e848d08ee123c052824b0a560d2450d869330e60194b6c83ab026e04b495b819502f64df408f8d2f13a218c46ec82d70ada1344bce84ab1112046c01c8031261a161c38c821104ca07fc30d83631f9904b600d84d30ae50196223853f003a155c07a8bbd014a015429595f5209204b200ec055091a123c2ab80a501ea092c5de852b0a4e14b4223801d00ca0634b4b8a1b025a0cd45f483a30b0a094c36682071a5e33946ec91c30d2908ae167812c83430d54aa540f580aa055cb3080f482af111c7d3848d307d03d602a8ddb014a111c968862719d9029622380550a560294873848f0ace11dc24688ab0cee0df4bd6875502ae068407a84d3207a14fa07ac5e306fa1d5468980f50595068644792a482af08241be8d611e72542c07c98e502c2418c4b440a5888e055c052853882db408c6af81671e6d055e1d484470cee608c02a85270a5a0cd4973829104a62742052c055014a011605683a90cee111cc11852b0a4e14fc1b2938d003604dc0bd80450071052620392ad279251e4a5440a580aa029422383a920e203d46c4929d075219dc295852707e639942d2411ba052361c7738409294d03d643d853e814b01542958677088e608c2968527031a229c99f90e7091a521421998750bde048409186bf06e24eac040c0e32849015622380550cee5324c118eef224202ac0408adb02da155c2b3856309322dec115864b0bbe4cfc7178195024202941d4962f245603d40a4916b0d7e046a0a4c64b267e04bc05592270942532411785f730be1b34c1a857f029245d443b887f0f9220ec0bb90ef2b3e0c220a4c0751b5205240ab8347303607a20a4cca50f8d03d63ca917d01ea5092052c055010219dc2238eef22422b6c2b3816d0932192c2b197b50341020637395db00aa19dc77780a50156111cc1192272992439c29f943f25aa12a476085632a5600e409083d32aaa0a641be808102910a661d4818d20e20dac1b884072b2652ca02ac44727b2439c29f943f215e155c02a95db085e54ac07e82cf17ca04b6b4b853f025a45d4b7788770f920bf42bc86950aa60bd2096cce52bee5a5c097903d025a128414c8347019e1f34ac3958f05e655ea14cc1e9176e5f7cb369318825b0aac5568b01160e41bc54c4055881e111c857853f27b2015488390b922fa06542548a3f0ade44342c94055888e42bca1f853f0c9610a402a8499024645e4a124055a87e192c07e840f088e42bc29f90e70852126489091f700a646448bc90ad041e3bbc27595f5284a105c0698413025a0a640b78055075e003467284c08853551c2b685112775103eb30822f088e14fc09790e70aae42bca1f824b049246ac7de95db220e4a743669121226e0654b6c8a1b0ade15fc20791010aa629fa207c6931b52103cb4397de881f351c78f815b1d59100e85c864a855f576c07e424d962206b45d1422b916a33020b6c44708ee2f2a040d0e507ea51ba03bc065086a37f202ac05531b10176777808109d101562ae917510fe1cf443b87c92242633c02a804d088e0abc845820f01a6034406a805d0e86164c95d8715088e448410780d301a2043427591072116633c02e822b049a01e402f841307920bf4873853f225a11f4097816d00ee167c231905c80ef41147e1903f20ae39ac03b8f8e855f0154026844700a614fa126d0ab0a7d08ae22391210cee4af47778081891e582202ac0550c4a02041e492e7074646ac10e82b9049a1f64225912d2c350206909925501a2633c069805d00aa45d443a906910fa1cec20183bf01021224249840f075208ac126821d26d20aba115d25501a608aa207c24b25a233b41574403a426495406898cf01a6017406a8055045e45d443b87c922de050c04084890926164c201824b21fe4b44676845c8807495406980550752100c115c67504564852201c0d5142a093410e936908b90206909925501a2633c069805d021a03542c9808107ff122c29c43fd895e228c2b643fb8e4e63421fbc6e50e090fd60a081dd83ba15ba1f9c56d0b6a4eea1f2c44508ae33021eec38d062650ca12fc23904bd0f6e2188b0a817f4e3405f43d1a0ea45d21e7c3010a3215fc5ec43c3a2ea21d4834887d0e761b3c46390e90cbe235cb8883c5078609520fbc3a703ee57821dac57b04fd0ec64069539267d0e3611c89aa865f1f44197438b86920962110c1d109fa08844ed43898cfe30c2110c80f04410e0633f8c9686df0edc90843658cee02b4255843b09d1097e33383131356))))) (q (q (q (ReplayFast.packedGroup 6 0x559c297852901df06341bc40c586360c749ee82010756427c16281b70ac643340c49064812f025c0628bb701de30b453e813321be4314ac6812d0d9641cc416412d81de30b45db812d027d03160628c54827f055453e40ef825a03bcabd8c8f012e315453e8bb72b1a04ccb85968917fe5a640cc40ef812e31545db80ef025a29f4ac690730ac65c2c74b977481df03bc096c0c5012e3152062c13f07c60314096413f827e031600e8149191e31c42bb8c830ab6031209fc13f2db230b209fcb63176e04fc64d412d98aa0eac5db8b63025a1c9c1008bff06562c041bc96a908221f1c1d787d30eda320a0aac32d02660d0c3e7883b0f06323c343816f191e320c2ad854d0add05261fd9829193619fc1f1812d28d62ffc1d786db118e227439d942306f222ba096cc55025a31545b18bb719366264616813f85522c02096c9c1185a326c1d58201176e19fc1fd982913e204b42bf858f0b22320c69286d9241e1c6c1d78a46825b559c9ba812d241e080c18d8a20825b146410083ab075e18e4497411fa282437c0b787c70e8215ba08dc6cb110d0316638851f193612dc64140c38cfe0f9cb61861d0fe21fd435991150e76465a04bcb01018a0f8c07e80c3075e0ee404b8bfe8187030c8b94097866a2c04189809714fa0e941cc82851936563433f972700ea1b9c08d87f111f1046e88a916501eb173436240979906326c36c963d0cfe025c5ff40c587c656c406180c481df04cc53e40c587c656c48b940c399361fbc83488c70db2320a008c011300102a60c082b31a45029632f8c830d8e157433f81bd22021bcc2cb917e810b0074052808517462e6433f851f0aee156c9674085803a029404286cb0cfe0dcc372865f066a1b1417085cd14b2076c2dc82850db240c4620939514d1029632f833518ee0294372867f0db20efc36586c505c2173452c85b8814b0cd40428c8f22ea157443b887522064454834809b875e4a7ca39408580ee31c464196cd05c2226453e9531176d01de33f96b10aba070462e40658cea0d6ca32405595162ac456b8a9f299e2b62023c23b0f7101160238b89008a01dc61f806521e2015203bc57717120194620926f15a501969bb8045808a311a02ed16f21be08bc0614045808a0174620404584b245d443b87c9171201144c982b5018a08bc8b78c07001e4c740f8405d8dd63114623917510ee210402e94e080ab0154569405d80ca2e2202acc410472003c02a83d1188d01562b29787188208e43338c411a62003a022ca57008a15e461f930100aa3102022c05d260230fc2af86f3008a21da032c23915a5017652b8c4100aa199c00e8217045e4a5c5c440558af630cc5c493e70266577c59b8c070cee0e940548c44808f007461940458d8e23ec622401da87e0072018c6e11b2100be1bc8efe803b011401895db088e14fc09790e70ac6155c00e950900aa017403b8085014a011c1bd81cd005d011e03286c92d2e011c032978f239203d443d809a80bb111c29f80312bb6011402a805d2cc2089202ec0312bb60154b4b804521ce158c2ab801d2a12017407e80ef2f1e0194364804701ea2fe457d8c7d028a08dc1868e8e81eb03d46ca958f0af208dc5378583175d03d6b2c80f32c1a3222079c899106e4684b0e8126808f011c5b595872c262d72077c0312bb601548738563008a111c29f812f0aae0074052c44f0de621fc39e86cf2d2e4604a6294912982153c0a2816b00d2029406ec13114e102962cc95b280bb111c02a80450a7e00c4aed90e70ac6155c00e950906420e8c17c805c81372fe457d8b5d18fa32540a282370cfe3a62032cc9b191e320c53e957b04ad01768ee91f92d2e0de409d805301e653946724055808a00c421790e70ac6111c29f93d9003a19dc02a83a920e20174a51929d0a5a149c23b848d00ca340c0c1985905160b4c18d8d250c6e061414b405d803a439c2b180450062576c223853f00ba113c09782a680bb111c8738563008a01dc00e867700aa14fc81e84a9010a0fd4a8483a920e2017406e91c9080e45e46d38da5024e0e240f691f4810b23f4a1240778b52182202ec01d06f2111c29f8045207a12a48738563003a542473d84c700ba4a740ca856f284a3bc40a080e31e560a6c1c18f1a80bb19dc2238eef00ba12349be405584b20dec3948e8504124c140174045a1ce158c2238055299201144554055a1ce111c29f80312bb604bc2b18557003a5b64b4b8055089e1bcc04288772b361f240bb96070b322dc42a7824c80ab01540b790e70ac65b6401895db003a026ca2c97c700ee19fc0be409b888e14fc873856300aa5b649ec938d006210bc09b8039086a576c00e809b22da458496c82fb08821b044a2409b8136439c2b1805502f6111c29f8195014a164c0d3819f2db2062c01895db003a542425880ef0e2213ac02e814908ee055407a811b1b5e36f4769841b1005046e26383bd00ed03d67668f3f02b635a2077c379071d02962938a4281370abc0184055a1ce158cb6c84470a7e00c4aed812f0aae0074a84856f0ae615fc2868141232a021402a8715296206c41d5805d29a1021622786f310ee21d43e490692c0e112202ac573094215bc2bf96972db25e3c02a8c31185a0e242e8885480ab15cc2b7850d232a15fc03b8e9f00aa31f203bcb2918062ffc8378b7680ab) (q (ReplayFast.packedGroup 6 0x6264032804d01ea00640f4805d18550066032802f009a01dc06f917510ea41a407a86eb0142017404d8018814345d443a906901ea1bac1df809bad9a029202ed17510ee1f743e497bb00ba4a42032c02f009a01dc06f917510ea41a443e873b10ee1f24b4b96d901360bf403280a081bf45d443b87c90756080402f87273132026c50b80a181ea07a4bf08b6080ef0134375807700be162c29583792ace04641eb4077809a04fc07a8077009a32340508c2b01be0ebc0578c9728564c4a06fc0f525ba320203bd17510ea41a403b80de815f06040e5904b2c5a02bc69186c10d8633ec13693130eba063c8ca921b2e1901de8ba887520d221f439d96cb21d2197c46b83cf00ed037e36780f50dd64f2c463857f26264d7a03bc0f500ed02868ba887520d203d45fe91711901026e07a8c2b31862cc2026c6eb01fa00bc04d80f5009a54b48ba887520d221f439d80f5009a042c629409b805e026c026c6cf04b245d444087f906261ce48cc83af1ff2013204dc6cf2a8609648ba887520d221f439d88770f920d2407a802f18a626645c690e921aa235c46396cb060e31440e88251082a0f1c86f812f11d5013607a8c2b100a302a017c02f22ea21f443a873b20d2013430c80df0cbe01962e0959a809b019402686753086009a032c01d00ca00bc2ca96d9013600bc2ca932113fe281c338959a813700bc04d866b0d3e2a3a04dc8c9005d013607a804d141a0074571917510ee2bfca988aa6809b026c03283a7005e03d400e8ae30aee1bcc43f883b0302483444a85ab01420ebc0f38ad7073a06dc8d6804c8143026c379887520d2019407a88952b060ebc7fc8ab8813700bc07a92c680cb019407a809b159245d443b87c922de08bc43a9069005e00740268aed110a2b5a04dc065005e165400e8897045e56e437988770f9245bc561857704fd019600e8aa1005e066c551402f803a00bc8ba88770d8e0194b468aa080cb019410b822f22ea21dc3e48133068d00be017806522ea21dc3e48a011416007410b822f05fd00be032802f22ea21d48348877222a03d45538a0d0136230456492e704c62bfa04dc06501ea2834553917511022b5c04d8bd31591026e07a802f22ea21d48348877222a1bac19a80fd0d9e2bfc04d88c680cb00bc8ba887520d221dc3ee87c901ea1bac0508aa700ca2b5c07e83ad0d9e0d2c5648ff92f4e2bfa085c8d721d20f3cb65406581ea028403283ab0e4e080450b8afe81bf007457340a1a60201968ba88770f9203d437583bf15ea037c03296f90286028411783b080cb019406f80f515ea0efc8ba88770f92225c11780a1068e04bc164406581be23dc07a8af5077e45d443b87c90052225c1178245048e02841a3812f00c9037e478917510ea41a443e873b07c61b3c57c80df053a197cb6588c721d2235c0e882dd04a9037e07a8af5077e45d443b87c92db2050c8b7822f0762225a017c2590292042c06f802f077e2a4455b814306220ef441287df2ff62be2017c3ab0dd61c9c100802e81bf042c12c81490d8e037c54d8a85153a4b6c35d81e881bf04fc00e80df0099042e12c80f502aa096407a805f0215052612c80f502ae0a740b5818b00be052457a416b82ae096407a8155821648b40aa8fd1009a08bc07a86c715722834571832f2c65055e12c815702d604fc1d18e8b009a56540b980df21f2280206fc22f02e6037c1da8a0282e72a8406f8ab282d703d4085415784b203d4539810b877e042c57a415581ea4c04553414984b20f8c0a4805f11e22adc1e18af882934c04505410b81be2ada07ac44f22ea21dc3e4884101ea0554097810b0a7210c4a1d81492a4d042e0aa853727ea0074085821705c2055429b812f22ea21dc3e4815701e905560aa855d22ea21dc42080f50cda14fc29d84312876549c0f486b3047258542bb856315f1055e9fa8df302ed055607a866d0aba3d82085c0f50cda45d443b8841045e17c421893f50bda1ae43e48df30215052635c88be81eb00742f380f5029203d419f917510ee210400e804d045e0874a7092e702d505260a3804c81eb199c00e80f5042e08bc10c917510ee21042f884310bda17340b996412cc214fc8ba88770f92085c117815509da0a3207ac667003a05cc8ba81492b36165443b9115108203d41d6818b0aba055ca1d867f037a56ccbcb84f3083a15f20a4c87520d221dc88a8173003a15740c4867f029256ca0c4c189187505ce12c9175031a03d41d2833510f205ca0cad13f0d89063600e917510ee07a41c68ae6831331846348885182d05ce367831882d7305c0f4988715cd055e8ba88770fba1f2460b81e9069630ea0aacc1522de2e6a07ad17510ee445407a867f2f0205268a3979681eb199c07a8821152d04fe00e858a81eb03d48ba887711fe29fa07ac1b3067e45d443a906910fa1ceca6b857f02e64aaca908519036606b4ab38727067e45d443b88ff0cde21042f3858b15521b9c2e481fb0ade03d416788fc825b174c20f8d4081eb4f6429f97830c2610c466080f50bd5045600e82ac81df627451a40c59e0a14fa02fc72700be4484c0c85630e9d017e062920f115e2c8c062920f025a08041619163075622bc50293dd027e04540a480ef04020b0c4578727075611ac31d805f06f1052639390ce827f16cc035412d818a0b0c90788af27ba) (ReplayFast.packedGroup 6 0x4fe8498146823f0cb4195813e80070254001809a81e348fc0c640ef812a03d451280dc814b0074079404b8ba2198412881ff0382087411286d90aee160c87d93c1065a4f948a986910d1e04bc025907b04660f0426685350a6614841444029833200a40d8816b01de055c8428313014903be07780f10cea00a4982811f0e5105ae15a811fa60203c6078801d040503c604b84b103d2066c0e6816b0aee069c08f8157030203c208fc097005207a40b58577034e066436c81b1076e4c3c08f419b8af605ae93780a481df066c0e6801d040605ac01481b1061e07a436580ef1b3d066e0cd809705f200a40d8816b061e0f9c3f790692b4601d43f887c9003a112c51c81e9045e4ba4163935702ad066e17c8029036205ac18783e70fde41a4ad180750fe21f2400e8203033637cc0d380bf309e54ac097921f03590be601481b1077206b41db931d02ad03be11a80a48003000407740978002025a15dc001057507d600081f48113000404442f780025f1a093c001024d033e00080ce852b000414a42f58002131a179c0011d09027e000809e85b3000416c4075800201d2170c00119c90b5e0008d4a859f0004bef42c98002394215ac00128b10ace0009680855f000453b42ad80022c7a155c0012b590a9e00094e885370004951429980024de214bc0011b510a3600084a4850300045ed427f80025f5a136c0011869098e000958c84b300044df42578002254212ac00113cd094e00089ce84a300044d2424d80021582122c00117e1090e0008c208463000463e422b80022ea2112c001181d08760008c4e843300045f3421780022d2a107c001173d081e0008c628407000463a41ff800230f20f8c00118d507b600089ba83bf000450941db8002288a0e6c001150507060008b92837b00045c241b380022dda0d8c00118b106b60008c02834f000464a419b800227f20ccc0011911063e0008afa831b000448641898002241a0bbc00116b905ce0008b4082d700045b3416980022fe20abc001186105560008c188293000459a413f80022f32098c001131104660008b28822b000452f410b8002294a07ac001159d03ce0008ae881bf00045aa40dd80022bca065c001163503160008a98815f000451a40a980022ab204dc00115b902560008abe80f70004537407780022912038c0011fa25632032c001305100a6000806500e201dc63a922d2b1e00a203bc00100e22a0c2bd802983d200040148077012d01c604a962d0002019404a818103964c4c2bf937f00be3254c4c8029012e27f428684811a06486c63a851f22be02bc03a4029800201c404a8065075219d48418c95005231d428f807b030262645b481cb18061b6c04d85df04da4c4cb16817128b2459cb0886c1216619046d4409b83024dfc1d4863d1a4101ee04a807b1e8a0004038806500f607a41d48675210632540148c750aee1b2c41690c50bb60254601970b2c6604bc11780c51cc60b8ca7f92d91a8501ee0008065075219d48418c95005231d428f857700e236a4352873b26aa07a2014c00100ca07a4953807100522a0c1d486752106563c365882d218a026caea4071800201c4541800103d201941d4865d2106325404d8001180601ec0f4409b800201941d49083192a0254b17816f0002062c343877d01e6322204ac00100ca025402f8c9503d23224a2c86cb003a1a2463a4095800230c45418095192a194c644409580022a0c0328c311fa248b4ac68c750af6065c0f44065800207a45b38065012e4a8c04a8c31160e49bc1868809071a218c35684bd019501969808065000232542bb80ca80cb00040f48b67012a019461840958002026c64a83a316ce07a436580a5046a02a47458c7505062a0ca2e989918062d1c04a85dc815300040f48b67014a08d436580a915060a0c065c01d18e902a6000809b192a1c9ca2880a10cf102960008b068143000487096b3012d026e000809b2c5e05bc2ca96d915062d9c0f481330d0e2c1c2f9877e813707a40008c03160e00042ca96d92b1e093c5b3407b82d2322203bd26f160d019617b8b0680bb0004038404d8002077a017c3952be1006634183808027147c00e8c6c80170c341898b3c8003007400093010002225c00582452cc208bc9ec917510ee1f24375844b114e14fc29c855d085204bc0098b9111e628fc43992190e5212b400c81772d1e01ea00cd89926260de4911814101521032009d3d91c5e2d0c27683a08017000400580190896000444b90ff069a05ec5c89661045e00bc29c853f029a155c097819f009a0194107805d0c8a5a3c0f490d50025019606a83fc80bb0004375849926fa10a415a8378809b586472d4019a6020002005c001112e598422588590a7d0006000801902290006000801901ea29ec00e82172a8631bc117857b0bb1000603283a506fe01342ca917510ea41a443e873b0d9e0a7400c802f0dd65b2c874865f11ae19fc4638805062a0c1c27981d100020f1c1a4838b0e4e257a000d17510fa1e8c43b80f50fca1fac3f38793104e032c292806d00d2000400588c32a620172032c019003a085c117954301ea01947d192971701019610b822f2a8645d443b87c901ea45bc51780f521f226c4098404da2ea21d4834801901ea013432f96cd119229a202ec2430501013600c80f513aa037200cc04d00ee))) (q (ReplayFast.packedGroup 6 0x1744364801b00620e9414e837f018e21b4443883d105a5124311885320d21fc48628285033640c435a86d9075e0d0402282530e4218741f4821509f20c5c05f4003805209441318251012e1744364801b006221b442280c7127e000a128c0c700361b2c01883a500520954128883d110e0cd47a2889910924cc403a42558cbe00a2128c0c7003600c4365882d218a221c424883d113209441d28029049e4fb2128c03100ee0cc408a424f8d720ca435a819a8493039ca3388b2846b2cfc229803884671b2c9e0870f0292050c11287f92dd907ee213853c83e3085c107815503e207fc0f9830f2b8107e605480c501e611c40c7419d80ea067401441b183620efa0fbc61904a90796079820f02aa056c9f241cb842e03cc10782a902a907160b4824f031d067614b903282f3112c30340a18142064a0a9c0d103f205e4a1840a182a6028400d867882a751440a940d78ade15cc29c858f2da50286388801b0141030e33483a701860ebc7e940cd8326006c04440258302067406680d701b2036c01294511a9d06762b98193033a51441d38717003615bcb5a85bd036e1ddc0d3839f0366271c06984ab0165069e1d3957d218212ac49889b2833b163c989419380365b620a9c01b01f9032614693d0817f07149d640ad857a61ba00dc1810036017c01283a7169202b40a98037017d02b601980be80370e9c0c0801b0cee02b46fb8729279229b4064401b8036064c04b82ad005206042b9856f039612842bf819c803706041d38729260a069c1ce82bd0035069e0c98097055a06041d383af03ca0af41c881b7034e075c0fb87e92af107de01484a1222e01d4373945f28da12ba0f2c3af005206041d3839f0d821b0c19a85730ade1284b0881b323c6445c17d864100e9072e0e583a72c5e15cc2b7961123c25c3428680370bc2595c3ff40c9815a07dc0c0921b03964dfc06480e9095255e20eec57309424c620c9c19326022c720d6cf0f035906ce1d3839f073a0794979419dacb601d20c9c1812626064c286857283274c4c02f818103964dfcc6383a701d2016c681919503ee1b0c19e833b073a1ddc15b85731a0a0afa0a2d219087d02d605a922d00ea025c9878145056633720a2c09700ea03ae05486bd019502d604b82a701d6051403a930f016a031a0a2c05f031200c414e86c900ea0f8c17340eba61e025c03a85cf054e0b840c9864b0496051466e80cb061a393485580ea8327025c06293f30151051632582e103250466236925b006a008c33d40eb8586477498782e10576391420291431a5d027604e98450e4e0c7c2b1874f30a5027604e80890e4e17242e3848f06f20e3c1d580eb257e15ba075d46f1c6902768ee81fb0b220de40ee840c81130274044879f0cba4c3cb1781810062077c0ed8f6b015d0276044809d0062077c0ed80af049e01da04ec3a30402060404e81b6811300a43cf865d261e0464b1792e702de0a140a280eb0366062c01882330196022453f819d25561cec3c04233846a013497141b3831600c405482d72d4103ae0d9820f0152032c18680ea8367062c0188e22828b4b9c142879f0cba0e8c9878e8b012e0b842e891bf009a4fcc53f4119803a062c08c8089023206cc08c818b04660de42b79359028908cec22818b06f205161158145118a36da08cd30f0232062c018823282331b2c04a8219023208d4141423385565c2a082c009019502761d582010e4e0de420b8717020a0b1404e415b812e08e406382e0810f021c4528ee502b63612004ca7f001108860378220843b00848a7405b8746016a0e6c445247502ee05d861e837b48e41c241a7874a448a075c57b04e9031e53f80eb018e025c01495f72506069c1a8820e834f29fc07580c7012e00a494195f710da19dca2484a1212e49e47b388d081d703ac0d383be81d729fc01480c7012e4a0c9fa822b08621b640e640c7803a083c98083bf0aee147c115855b081500261678029037a19640d980c700ea03ac00440c7805206f405488cd012e031c2b183f8818f031c01441cf86ae0edc35786b5039d06c628f820e81d7445443192ab0151031e39a81bd018e06c405740c7859e1cd453f81bd018e06cc0d380a9043a01d40758008843b188c04b906727b25c0ca9583e5049228720d3c577034d031e19983bd070e031a067c6cb019d080e980818f0aee02920f4c577031d06c6329822a835b259429c41a7803a083a0cdd1652612231a099c1a90135049eb668028818304240794031803a03042bd820f036200c40d68133066a5c0c04b86e70c42173466680f280630074060857b041e086401881a721ba1f1c9f74031803a03042bd80f3003a03042bd820f04320cac103950906f24fbc3e58133028a1f1c0ff8e250fa60e8c276929d0eda00c41d798591b7e3a44029827919e103060cd80c126020b62060c01d27b206c406081a7024e025ca1e8b42824f077c057819b2ad22022060c1df015e01ec36c81b10dce0cd431097030b9a025c49f8029024e20fc8348849018107362e885eb26ba20fc2509069266a15b20d8c19b260201d404b819b0e1a4fd421894dd161620fc2bf88490ada1284ac28028835b066c00e85632175069e0aa857b0215066e00e826c833348fc014418d808a0ee455a416b8c46025a0abcdd91516589c34a40f1826200a404b80f104ad) (q (ReplayFast.packedGroup 6 0xeac5e08329020e48940fc408f8a7e1b9c08193e880fb0164003952b028e4a6c1f7801d0362025c373844d087a014436180f1069a00e4a3c817f06e200c4ac9977d246a0a32036c01d000e0fbc94d806d0aae14e429d9397087a01449ec843527d101b600e8059054e57dc036815b01ba03cc0c78577301d01b602c80072a56051c00e82a71eda3e1c03680f3031e15dc0cd406d80b2025c03683bf0332050a036c01d00b20a9c047806d00fa4f942bb8206811f007402c82a72bee083c063830d0aee0134064407d85ba016400e8007054e025c305806d22de4f94bbc87cd0f8e15dc44d884510520c5436c8583078207b4a6d85ed025a087cc6593b080db016400e82a7012e1ccc0aa4059b086001a028d3e31bf9000600080dd031e194c07a404f81de063a024c1692d9a0912003c04f016a001c33a8101303a112c024404f816a001c22585df003a19d41d4853f27f2013cc6a801b14c60b92027c0b5000e112c29f801d00ca0a5c01485df045e091c027834d011e3662027c12f00ea175c05a8007018e07342508050802f03041074007852e1a4c00340098556388c05480cb03620c342ba4007816a001c004801d0e4e158c99d80590345002600e844b001214fc1a681a511890026225801d004602cc05b80d11146064c29f94550add001e00b80b508960024003804988f614e2004c0b500924c0403a80290bae4b449e990ff045e007415580b5089614fcb3085b1025e46ac37492e70012072c711928b0aee050a024c01d0556032c365801d042e012406f4007803a0aac05a80070196037c10b86cb00934c0487d8176800f01d405a80290bae005c00e82ab0dae001c32b8857222a2134431861700921a9c05a802900ea0074155844b054a028c6558f89098a40ca024c029003a0aac32b885d0f76328c6f394011c0209dc10193c2800f112c2f38285050e001c6f38e091c1e013c14f806f083610e470087fd23ba47c48948223022e01b470d84fd08be15440a68dc0800f112c2f382a305423e247c58f75009201bc20d91dd23e210e43fe91290446045c0038f9713b63e64036d3010b25001e2b1848d0b2605347c88f991d3215440034017803a0aac05a844b00ea00a434982970bae32ec0368017013e14e43028f9b0ac628fc29f803130f64f0c06482a31c39005e01485d7003a43fc03e8ffb23e20c9c15884af002e083c052821703966214973821880fb410400e807d095e413c0518017096661ac82b40a3803a0294186821680fb007407380d501ca4bbc7eb807d30d6391c00b8e1d0542085a03ed255093101b622582970d26410403a80290bae007415586d708b2584430a904f1096214442791151076227432b80a321fe11b4073850523e24eac82b8ffb1f523f3425980ff00da081cb92807d0e39028e22582970d26027c29c86050232158c23e8a3f23e2028c16440b5816a01d407580c7053a57dc04b83e3033a00c433380bf006206f69378096833b02d403a80eb018e064c03a80970b9e57dc0ce893f02b6423c42391d505ed067603a80dd031e2c2405240eb812e173c170829b01d617b4a3e883f108e00c483487d1032645bc17b9498833702a49f280f480ef00a40188077028662240b44077806200a403b819b04866224122419b911a00a20c4c0e321b103360ed80cd03bd0616463802883074f0407a416b8286147c0aa40c1842e030410c407780ee01ec2aa810a828b0edc387836f0fa21f8c4fc40c580520aa4004409b8136031433f81ce80fb1b6438d858900fa4732084c23901e901760c9805d0465040e9c78194819b00c40848076816349bc07a40aba73e086ca59409584120ba200fc373003e0e94664801a803f007c7a292e70526051a00fc0950046007c1b983c925ce0a5c066802905260a1401883a5199206f435f814502d502561b992e7019a0a4cb1783a51992061c717405b8062096412b81f70e764d5200dc003012a0f341d28185073a00a4072828501a2016c19d86c30306006c0188573094210fc98c8096812b000c1d2809506360f2c14892e7059a0de423340958036000c06380950d821b0c05880ab066a01940c4946703360774081819d01d1077603286c30d82349476c819b033b1b2c018856d0afe1d740fe419b812e00a401884a123c258443208297289102c60588215033a0192058c023012a006c0ce810301d202c4256819b0595040e00192bb00521b0c360801b074a01940c4809703ba52cc165810308260e4c2b9856f094258442bf965b30fa01d20eec01b00620a141cb81dc842b008c0018095018e0cd419e86c10036349425686cb006215b42bf824903fb1dcc14b91ee833b025400183a50cee02ac25585730ada0e5c16689110876489a055ce690cee0cf41d289c7051602ac69282d30952066e1cb857283131b0c19d833d087d02560638029031223b404b85d10cbe19fc00186cb003600c41d2935524de20f4311885311320a140cd92e70db602520c4c02900060f8c00d83a5053a01d42eb86d7042a062404b86750052197c33f86cb00621a9c18082cd050a06720c4c0750bae1b5c10a865f0cfe0dfc18c8843109a099c6d094e105d61a9c49f950500da0b6cc4a80ff09e21f040fe8799078a54ea05fc18905cd000e12880970052098c0018335017d08564318861222a41a40cd40bf8cfe) (ReplayFast.packedGroup 6 0x439185650a7203ecc6880d7033e0fc202bc04903024c4c2b98189036614348ca80ac809b00042ab8487091a401a025c04300fd012611680008007000411c822f06ea000c1d380732db200043c680851919000e0008239045e0dd419a86cb0092000c3c6950b191a52d432f87f90e1e007452c400380063762024c00106ea01cc1d293771bb100c6a4a9145189100a6763902b0a8e409a012c005116e52842a38ebc803f40440b38f2e80371c647f2401799e2356409580098a92003a003c19f0411000e00086e30105000601280090002000c58e8006801300040018007114e01d41be82f304121a0c3498f3a800f00040038009003a07fa004c007000212c40b98009022a005c1128029018a026a004c0010ce207042bd93550f6e04ca003c0032602001c018801d055600240d8828d0d961c3c3fc82af2a29002600180070062007c00e800900ea0aac003803100061b2c38787d1089628e4b5c853e8013007415580070062182c36b800900520a5c2eb811b20d2212405c8654801300c411583bf015e160c0f785ad2e49001e003800327b2006c0bf8f0f00121c540bc4009803605ec0b7801d002e0414000802500960124097800900b9012629f81bb2dc60122025c0030036067c9a0404980065b542c9856c804b4c04001401b803a001c00193d90ade15cc1a684ad29f60b8c29c87110e2a488ca1780d301a224244514017800200941d38193262606040a98b4901ae163c2db8573286261bc0d380d30365001e87f80068013016c026400780064d04b30822f003a000c9ec82ab000204bc09b80070b6217fc72a9203053246ac1a68fdb1f9e06040d281f5059e37e42628e22800f0074012822f000204dc09780030b62480c14c832108964c048618fdb03e2243c7f084bd0011000e00e801b002e025c014923f0092025c00b80030d92015c0508001000e0eb4014804b054e006c02c814480b70edc8a04057812e081c33680010092006c0018007075a005c04b86c9008a081c11885770289012600d8017012e613c9fa812f0862437c3e68845287600a200dc0030142025c024801b00ae158c02d857f0ada15bc29d92b727ea133c2e2405b812e000c05080490036015c03a83db27e9015e121801d02aa19b4364814304fe43ea024c0030142000400383ad05020f64000837b05ea193200dc0030142005c04b81090006028400d801d02a9006e00180a1002e025c33697790cda12c409886c9105a4e0c0264011a10a1eac0084017802e031c0654017853a000c0508104800700040038003003a00c404b86c9054e221c8348017018e006c05880970d922f4c387401b8002000c03d810b0db20edc0c240178002000c1538031022a08940cb80c6800f03f4000c0010e4e001c1d1801720e2017c1a7401780020224003c017020a00a40038001002e4c3c00d8031040202749ee93828037197c067401780024c3c063805f00e23f44018809724de060a000c0170002007402d83ab00360aac0148105023e0124097853f0862112c04b94cd052a08ec0a480df0aaa05da024c11f0091006e02b812f0a7e10c4063801d000e229c1538097002e00a400d806d0099006e2e880c70d96005c000801b2489015e00e8007114e0a9c00b8001018e047c02d83ab00520126868811f009a0d0c33f87c700ae41a4024405b803a005c000800700ca031c45382a700b5019600e801700020aac082805b8d9601da02bc3bd02fa135c0b788990ade15cc1858638809f0624240404d828615dc0aa401b8472013a00bc01d00ca00a400b80c70746000436581930062221c424883d11321c3c3e8978f0cfe093c02d91ef0afe15b42b78187003612841179797068a025c09798072431005e00e82ab032600c400080170d9657dc0d8801f877e08ac01492a1096d005e0188017003e013411583bf14fe43ea026c031107a226438787bb038a03340d4812701b9007e06f8177009a43ea000c0070dce000400f826a8003015c32e80010ce619d4014808f020a1b2c41e889900fa0374b66818e80fb015c0008675020a19cc014808f039601f428f86cb24f1023e0e580590aee01f61df8143055205da000c01d00fa025c02b800100b2056c7108028800357dc38a865d03ca023c05480dd031e03d40cd85832782000409784cc811f025c0de83bf018e032c39b965910c501f604b80570cba00740d8802900fa079404f815b27ca05aa03ec16b00db48fc02cc1e901e5000604b815b0001015e003952b003a01f40d8806d00b2028c04980a50ade2654a3c80b301aa12b4047844d0a6e015c01c8e352ffe4272059d6110052001ca9581470dce12bcabf80230bc24db4c2f81a506520eac0598bc105a502ce04b82e117690296049801d00da228c0c4850d090203a40f180290d3255fc8bc867f1b49028e003952b003a01f403680590dce15b40c493bb0a2a00a4caf81471ec6056c079809f8a3e063a03ec007003a01b403e952b00b257dc0a38f7d02b60374079818f2bfe414a03ed52b0dce4e9c9358779121e05d42b6856f0246024c2818e4711fa4adc4ca945b274210d42068477032a0d84c0b406d803a001c03e806d274e1de42b6856f02ea243ca95809311fa2654091813908ee06846ff407d803a016403e853f27b2001ca95929b0362025c3738029011e13b42f0846926da)))) (q (q (ReplayFast.packedGroup 6 0x1a4019815530ba0124019806d02aa01c48a58065319e0cdc1b891d72242464406f90ab00d2013406e83a7005d013603280df0a720134245889e805f06dc01782cb2db10136032853901f2040c2458124809300cc036804923ae034c026986300da019400e98cf00a609a452884ed0276048c1a6404980da00b40348033303e01246be80af00fa38a4062c0332a664edc0168d4d00ca35e400e806d06ba33dc06280d901a6039c132842b1ade125c2a4806102e629445a282ca818b618c019404980ca35e40348033303e0bbc024835d19ee03140a2c15d1a2d012617795592d1602fc388871300f6051416940038092000a018c049006105ee024971482f301240c641578092055a02ac04900a9002e024800a82ef01248da4001883200020bac04906a505ce0248d10805f0124017416b809256da089c049022505a602481be81f3012407c4165809213ba0b0c51d0001056e02484be82b301248cf41558092480a0a9c0491675052e0249730829301246c941458092487209ec04906ed04ce0248e4e82630124560412d8092464a093c04907bd047e9668000823743ac000411980922f4208bcc05000104560248b8e82170124b0541098092472a082c0490e91040e024950a80cf012403340fd8092468a07dc581000103d60248c0c81e701245e440f1809254fa077c04931c903b60248a8a81d70124a9240e98092572a06fd69d00010376024926c81af0124bcc40d1809251b2067d7c10001033602497d8819743c400040c980925b92063d5e500010316024918c8183012494240bfa1e6000205ed0a5000102e68468000816f1c2c00040b58e060002059c6fd000102c63918000815f1be400040ad8dee0002054c6e50001029637180008147012462540a180922b4204fc049170d02760248c388137012461b409980920f6204bc049041502560248c4881270124192408f80920832045c049040902260248208810b01245c640838092313203ec647000101ee024832080f3012456a407780922b6203ac649000101ce384800080831c1c000403f8dfe0002016c06d008201d4016803f009200cc901806930b900fe01f8f8e805b0004016804100da01342b3800100921b9485b8079093e12740308423278e393c0398cc10d8a10d4215402d805a01047f94075808200b40198ff328160104036804d006601e41aa863507a90106000802d00da00cc38086470082013403a835d28163fc40af8eb280eb0004019870100ed0106036804104f2000401986490df21c04c2e807a808300043238649005a010403a863f10c61ab435586670d062bf203acaa9154e199cba29388808301240198041042601d43c7879122561d1403f80bd24a501d602480010426010432480330e0200b403a824115ae0a7433583210aea481c7f881e70b465a746ec407580020124109804100661c04016866700ea08fc14e83211fe21ab443587f9153e059c1f640758002199c01686ad10ca00cc3809325269100b6016806d00ea00040248567006601ec928807c80f73e3403d815f23623a4a03ec27b01ee010488e91c080f73e340b38f0880eb0004024937700da00cc9e28a152aaa480c2d8402d80da00b400093770066607c7e186f930b900b6016827d1f1e3d74000864700661be42b38f8d1c520d740af8e92805b0c04036802d0002191c01986fd0df2159c03b8539000201242b38061087a187c03a80d3026e545c03940779f82059c0af8f1323623a8203ad0f5039101ce02498e5214e08247a4815f1d0100b600080490ace01e4036849f093a4f6c21e804d0dca42dc3818713005a0cdc36280730c5610d404a40738092496cc76946d1fee059c7a5407180920dd2036d365000101a69bb8000809b0124026405f809206d2022c049008901361ba8032800f0124003403f9f8609e413b8d7d21563fca01ec56f0ae614340a040338002017c6ad80331e66059c03640338002012403881d500be356ca3c91b1029a397c0b2901d0ad20824adb8d931fc200cc807847b204100ce000804900be356c72f8165203a15a401f803d006629341fb40338002045c019805f1ab600f41a480690c8e1924026826f2aaa106c00296791efa0b6c109823c80e3000402f8d5b1d7e057c036c5672039017e02f8f3300ca40740ae81631d7e452c72f40658ace000202fc00100ca017c02480012322448410495b72b965b4471b81d707ee191c6024065a322052c72f8ebf02b240742499020807b012403c806d1e6601940398e032b6e364c7f08071007901ce0248209035606bc753846480db01e40b093a322ee397a01ec03d24623afa01ec049041200f40768079027a11940cf806d1df501c603c967904fa55947be406d8092364c7f082090316444c18780990e9a1dbc3c340658002017e2b28001203a43ac02f8e5f22ee3afc0ae815f1ab64644799405f82c605940ac8f331ab6052c75f405b806e016a02ec2290b620b2a02dc9c7052640c202cc711027e016a02bc0010a7201641d6813727b2015c38886f500ba06b42fe805b8452016a02ec059075a04e49ec813f00b608a4528405b80923b2416981890115015e02485390916016409c93d911e641fcc68805714a210f41a69479034a067c02d920306bd016e000804928f24f64383985d045243d41ba82cb066e46941b840598092) (q (ReplayFast.packedGroup 6 0x1c44010811b025a004caa3925b08da10ac27180370046285419a85a501fa62ac08c83668027002408d80a9008204b42c9805301d60c04019807300ea1c4438981150092008400284970862005c00994a10256166c1768279142a018c6608369075e00c2009c009015201cc03a80530236006c0098c8a80370024029811b025a164c00d8093077e028c00e8fed18ce050c989897880370c0433386c924de29fc4334017801202a403980750236008441a8017075e0d9c067814c802f199c029811b165601dc5548af701261872004c009002e03940a84017802e00249ac802d0042014cc22814f02a245dc01a812901c604b4236947b0d36006cbf68e5d0262547200dc005060602bc0794017a45e002601680090212035c04c83a501820d7c498808b011e116c0cf80b1073e1b0402040098012014c349400980a6002406c8009005a03540728017011e0d7a00bc5110a0a03ea004c02d00420014029800900ba009cbf6801b002d009e01480e501aa01740108053004a00b4283850d004e58b404b835e804f0e9405880410d8240c4063803300420ae4a4380270c5a18bc0af8d62805300840298025074a00a405880410d820e6c8258e96805301740108053000a00240168049002e006c8ca835e803700a409a827b003501760108053004a0014004802d025a04cc055894d20621b0402080b10092164c00b802900e609e403a832305820172014c027005205e2055c10f06bd0176099812d129a40c4360833b0082051c0ac405b80a60362012c0050012041407981311e2e009403a857f211e03d2004cebb29363ff40048ffe8077169c2cd8f36805b1cc402983ff016e14e423a80bd009201cc3608021092a33bc91480d7114607ac78b802d0ab6003a010c0c901565a2c0658021014a047c020803b2965008606480ab01965a2c04682710766554401794a52c0a0084a59805b016e0314066805d204e3dfc05c8ffe819b031480b8f791ffa02e653f823900ea03d202ec0c5017229fc0668f7704720172066c68301e502e680180b91d8d031601380c48157032405580cb825a04cc75440ab819602a402087130e2201cc03a80aa819702a4066807281930324054804100e61c4438980cb019b01f49db40cb85a60b4403e93b481935a2c3ce80a5023e0104388871304c202aa062c131200503060eb81e106bd02ee00e804e8173152408240af800a04d409586112905024e2d08048803301d4b15800500a613ec049801f0842184423088071026129ca8884a30c9e12d48f48018812711fc2888593232a078c1af406f80a609bc1398021006e089c05480ba8097184481484610922120c4078d5f20121d2c13d804a809f01bc02793a724d61de480c8e47021a04440b6404f8092014c00f806f012600cc07f84f101720304451802b2036013c28680af0b2605740f18ec681831a4c81540b98066012403786a1012502be0248f371e620624286856b0282164c7788f2b03c6045c73d82730a92222c00240939fbe3f9428688a3009e164c79081e302ba3aba037c01f00de014c02484fd0a8a003c04980af006649ac34b86831fd102be022859b18b62bac291949507760744147409380a6007c0248545001e01140b980930066166c7aa409380a6146493586970126001478b82db0c2201d424884831ac604d480680f723fe08848884093a76e09cc9d580a92966010200fc093006640542488d590296007a049cfdd0d42405480b807d0d25019e2a2817280930124029c07d017101260249023114606240158093204e014cbd2405d80ea0062029c8a30312024cc6386311c7e24740f197cb022e09cc30680cc80930124349805d0266019c0298033003a042a029c00f0a32014c03a8f0280a7014c2bf8583077e028c645838d2fd61fc48b9406780ba1a4c2bf80f105e25fb202ec6930092003c029857f00ce01746ae91052fd90176024800f0d26019c9db80531fc6002c31294b300ba02da033c0532fe6409402ec4912f49014e2c18af680931a4c024404d82e6160c0bd40498d06409a017c27104e600dca10402d875e1c4c0b0815b0732418478b402b83124d82003c02b00ca01b4003919101be00bc8eb8069003a14e423a88a3005a3d2482190510aa22bac0f98044805b05746538f430a922bac56f804515da15dc336836f0ade2b140b78181255e2822015c03300da001c89080652322037c01798cf2296014c85580691d0203bc09b8a5102aa00dc6b6805d02ee3a4a003c02d00da001c06e8cf6800f01940168d79005e01b40198049009a02bc3198d7f018a35ec03387191a2e3594044816b000e00ac0eb80c0818b0194069807d11460624049931e815f01b40348033303e019424e80af00fa43d4a0580c504e101360328d79009a0512033c5470b3a2baa026cd390092019401980890802001c0c581390192341c0388a51023a071c1a481490422353416d825d1e4a1e5a024c0651af201a400e80cb01f615fc8ff9833001e152407c402f805a01b40248065005e34e46bc80dd19ee01342ca80cb01f6037c03380f99ade034e28880d880cf1524126800f105618443b18d7f04b6518c683922900cd013606e8cf7009a034c68b40dd824251e48dd856e81a7019406940d9a4b614e2069c15d1af1013669c8069006605540a48d4d04ee6174695402f80da) (ReplayFast.packedGroup 5 0x1c4c01380b10042004c904808901b2006424e4003803e14ea000c003000100a61ae8000804f02cc0004025815a0002011c3590001008601f8000803f10f4030801d069a067cafc401380fa004a00dcfeb19d2339c4954019a242464407481d30371004e0328012802f30749378ac48027029405a80b10e26044c04493a50d020012007d0d7009a160cb5280448017147c04f400983861a84043400580e200060328001000a02f424193f4800b00140708000800b01240298001016e01cc38986c10152001400484590a8a002c814850700be18c401587ff03c60092005c005009200242a2854900e602a402982732c0a062476140098012003c02980010a0a0362002c009000a05cc7f34009800a01ea000c0530002002405e80750026005c0054013800a000400480bd00ea004c02a4017816215fc2e140138162170c29d853901be15fc097843103ce4dbc54d8a871576011c55c4009806600040348009000a01ec12580130016015441c95d7003a005c7b4949705bd005e0b9816902ca1a8487d400b800a092c03d800b02a63da416f97b901d9002e002807b211e002c7b48237162d002606c85130a220424073802f000a01ec0048075016e01cc38887130d821afc3018601024e11d4be980c480130124002824b06460b7c0768dd90772166c800400180660014054811b00e6012403a824b00021a4c06c851101a200ec6ec80091f09000600280a900e601d4125811b00f600cc0008013002e3f947c0817b003a03b428f90ec802f046c0c485930282078c08b4013800a092c024807b0b3637647bc80671ed1000608d800500f6000425080ba800302a403980750d26039406a80e701b6145c0008175177e045a000c11b000a02a403980752d2e0104389871100f600ccb3f8001075e139c027801300de0062009c005049632bc0ab8f8480131a0c4384005800a039400480a900e601d40298021002605d419a8bbf06d9004e00480a90082001409980e700e601d4389871100424cf4caf8106800b002408d80270026001400e93a0800b00240548073004e004c23c811b000a003e00e801e800b002401080050236012402980a900e6009c00984790906005c00d8029004615144ed8045001e203c057812b0c221d2c0218fe9062e01fa014d0132056357c8048fe5083613fc07b804a802f014c0758016804f0024054912d00e5008e802900d0a8a1844007401b8012046c01083e0802f0024054807300ea014c02087130e221a740834013801202a402087110e260454029807300ea004c02d8497087a02a419c81070452179401c86210439004e00480a900e601d402980410e26))) (q (ReplayFast.packedGroup 4 0x4605880d10025002e00780010d9202c400580a100f2156c829400b801e00040348027016200840088519002a002c2ad91df0a3e08e47ca809d27b6285493d8050802b004428c800100d21c4c01380b10e2200841df823927b6005489090ad002e46e416a4017804e02c40bd813c802b02c41df8713004e0094010849f0862000c404806b0286008c01487d8802300440588021274e5e1c00340118002003c0588011077e08e471080828023009c010855b0b064162007c0450002199c36480b1001e0efc5518b9503e60c4c2bb882303b2110c4358a2b16fa1fe419a8d7507d5003e02280010cce01a4058800f15d644bc62d83dd24de12d425e942d18f5003e02280010cce1b24034871301620094388802103e6097c4778adf0aee147c182836f001e15fc00b8337262615bc0fd8187027e4e5c11a400180d202c4000804518ba2e8c63b988f15da15dc36581f3106100060588021002a156c1df89d9012a2bd42c686cb066e0c4c008814300565a9430e8163075e000471140158162006404a80850136160c00a40198162006455383bf17320c4c2c185772a35006605886cb00322bd42c68c65062600440a1833500565a9400f81028057319452c801f8186323200cc6cb016207cc328858325a6304c57183350626546c0b88a588027) (q (ReplayFast.packedGroup 3 0x3c01e8370801f003422695f900024a7405f808104dd0036032853880175fe4000c005003a009c058802100220004451853b23ae46f40354001804e02c4010800102664e849ed90ad093a58442b6400180d2009409f80690002003c00a80130ab6005c00580110e26009c38882d5224200641898f532242156c00680b10e26009401080ef02ce058c0538ce100b2294200ccf2702ce354200bc0b1077e01ec125817b2d0a3dc2006c713004e02c43888091011a04549e293bf001a246a00ac713016200940108583281a14ec2b7856d0a724e5ca3c8123084a2654660898500b2040403d817b0035004e013802120b1) (ReplayFast.packedGroup 2 0xca0004003800327e900060038001000a02a403280b5121e002a003c001000a02a403280b50a72000c8968001000a0074032800d0a7210f4036812f015202d44878007017e1a4c00080b500ae0d3403d947900110036032853b000a02a40328191066e003422695f9214e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38572 : (runProg 6 (evenMask 217) (s38572,get4 s38572 0) p38572).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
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
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h56 h63 h64 h76 h84 h90 h100 h106 h107 h109 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s38572 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R Z7738 u28 28),(R u1 Z3 1)⟩,⟨Z800,(R (R Z4905 u84 84) u90 90),Z800,Z800⟩,⟨Z1644,Z5501,Z1644,Z1644⟩,⟨(R Z2607 u122 122),Z6991,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3864,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z994 u28 28) u52 52),Z5049,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u100 Z1855 100),(R (R Z5803 u107 107) u117 117),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u56 Z2828 56),Z7197,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4174 u84 84) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,(R Z5181 u84 84),Z1182,Z1182⟩,⟨(R u7 Z1997 7),Z6764,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3117,(R Z7390 u52 52),Z3117,Z3117⟩⟩,⟨⟨(R u109 Z635 109),Z4403,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1458,(R Z5334 u90 90),Z1458,Z1458⟩,⟨Z2406,Z6878,Z2406,Z2406⟩,⟨Z3455,(R Z7528 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3689,(R (R Z7761 u28 28) u52 52),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),(R Z4933 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1672 1),(R Z5557 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2644,Z7039,Z2644,Z2644⟩⟩,⟨⟨Z287,Z3886,Z287,Z287⟩,⟨Z1079,(R (R Z5077 u84 84) u90 90),Z1079,Z1079⟩,⟨Z1871,Z6037,Z1871,Z1871⟩,⟨(R u56 Z2888 56),Z7222,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4239 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5213 u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2045,Z6793,Z2045,Z2045⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7434 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z680,Z4451,Z680,Z680⟩,⟨(R Z1499 u125 125),(R (R Z5383 u90 90) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2465,Z6894,Z2465,Z2465⟩,⟨Z3509,Z7581,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3776,(R Z7817 u52 52),(R u1 Z38 1)⟩,⟨Z887,Z4961,Z887,Z887⟩,⟨(R u106 Z1743 106),(R Z5619 u107 107),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2665,Z7084,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z309 7),Z4093,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1114,(R Z5102 u84 84),Z1114,Z1114⟩,⟨Z1937,Z6716,Z1937,Z1937⟩,⟨(R u121 Z2957 121),(R Z7253 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4294 u90 90),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5245,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6817,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3341,(R Z7459 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z710 7),(R Z4594 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u63 Z1569 63),Z5420,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2500,Z6916,Z2500,Z2500⟩,⟨Z3547,Z7623,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z942,Z5006,Z942,Z942⟩,⟨(R Z1788 u36 36),(R (R Z5721 u107 107) u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u62 Z2777 62),(R Z7133 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4135 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),(R Z5141 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1969,Z6745,Z1969,Z1969⟩,⟨(R u57 Z3034 57),Z7287,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z557 12),Z4343,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1378,(R Z5299 u117 117),Z1378,Z1378⟩,⟨(R (R Z2263 u36 36) u42 42),(R (R Z6846 u28 28) u52 52),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3390,(R Z7499 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z748 71),(R Z4659 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1605 u127 127),Z5458,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2547 121),Z6953,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3594,(R Z7692 u28 28),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R Z7745 u28 28),(R u1 Z7 1)⟩,⟨(R Z807 u76 76),(R (R Z4912 u84 84) u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1651,Z5514,Z1651,Z1651⟩,⟨(R Z2612 u122 122),Z7015,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3874,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1032,(R Z5059 u84 84),Z1032,Z1032⟩,⟨(R u100 Z1859 100),(R (R Z5812 u107 107) u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7201,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4182 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u56 Z1191 56),(R Z5193 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2013 71),Z6775,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3121 u122 122),Z7406,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z646,Z4416,Z646,Z646⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5343 u90 90) u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u63 Z2418 63),Z6882,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3470,Z7545,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3716,(R (R Z7766 u28 28) u52 52),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),(R Z4941 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),Z5570,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,Z7050,Z2649,Z2649⟩⟩,⟨⟨Z291,Z3967,Z291,Z291⟩,⟨(R Z1098 u30 30),(R (R Z5083 u84 84) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u109 Z1899 109),Z6337,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R (R u56 Z2902 56) u64 64),Z7227,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4259 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,Z5220,Z1235,Z1235⟩,⟨(R u100 Z2061 100),Z6799,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7442 u52 52),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z686,Z4463,Z686,Z686⟩,⟨(R u126 Z1541 126),(R (R Z5388 u90 90) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2475 u64 64),Z6898,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3519,Z7587,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3784,Z7829,(R u1 Z42 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4970 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1750 100),Z5632,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u100 Z2706 100),(R Z7097 u28 28),(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4105 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1121,(R Z5109 u84 84),Z1121,Z1121⟩,⟨Z1948,Z6720,Z1948,Z1948⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7258,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z531,(R (R Z4299 u90 90) u117 117),Z531,Z531⟩,⟨Z1341,(R Z5264 u117 117),Z1341,Z1341⟩,⟨Z2198,(R Z6829 u28 28),Z2198,Z2198⟩,⟨Z3357,Z7479,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z719 7),(R Z4603 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1580,Z5426,Z1580,Z1580⟩,⟨(R Z2504 u110 110),Z6921,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3564,(R Z7628 u52 52),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3830,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,(R Z5023 u107 107),Z958,Z958⟩,⟨(R u100 Z1794 100),(R Z5734 u117 117),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7158,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4146 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1148 7),(R Z5146 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1975 u110 110),Z6750,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7291,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4362,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1389,(R Z5314 u90 90),Z1389,Z1389⟩,⟨(R u100 Z2285 100),Z6853,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3427,(R Z7512 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u12 Z764 12),Z4674,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5474 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2570,(R Z6961 u28 28),Z2570,Z2570⟩,⟨Z3611,(R Z7696 u28 28),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3661,(R Z7750 u28 28),(R u1 Z14 1)⟩,⟨Z811,(R (R Z4917 u84 84) u117 117),Z811,Z811⟩,⟨Z1655,Z5535,Z1655,Z1655⟩,⟨Z2632,Z7022,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3878,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1051,(R Z5066 u84 84),Z1051,Z1051⟩,⟨(R u100 Z1863 100),(R Z5843 u117 117),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u63 Z2840 63),(R Z7205 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4190 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1199,(R (R Z5199 u90 90) u107 107),Z1199,Z1199⟩,⟨(R u71 Z2021 71),(R Z6783 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3201 126),(R Z7413 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z657,(R Z4435 u107 107),Z657,Z657⟩,⟨Z1484,(R (R Z5348 u90 90) u117 117),Z1484,Z1484⟩,⟨(R u109 Z2431 109),Z6886,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3489,Z7560,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,Z7779,(R u65 Z30 65)⟩,⟨Z868,(R Z4947 u90 90),Z868,Z868⟩,⟨Z1712,(R Z5582 u117 117),Z1712,Z1712⟩,⟨Z2656,Z7068,Z2656,Z2656⟩⟩,⟨⟨Z295,Z4055,Z295,Z295⟩,⟨Z1103,(R Z5089 u84 84),Z1103,Z1103⟩,⟨Z1924,Z6641,Z1924,Z1924⟩,⟨(R u57 Z2935 57),Z7241,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u12 Z443 12),(R (R Z4278 u90 90) u107 107),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u57 Z1245 57),Z5229,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2080 u120 120),Z6806,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3321,(R Z7447 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z695,Z4529,Z695,Z695⟩,⟨Z1554,(R Z5401 u90 90),Z1554,Z1554⟩,⟨(R Z2480 u64 64),Z6903,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3527,(R Z7591 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3791,Z7843,(R u65 Z62 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4975 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u106 Z1755 106),Z5638,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2735,Z7107,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z320 71),(R Z4122 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1126,(R Z5116 u84 84),Z1126,Z1126⟩,⟨Z1953,Z6731,Z1953,Z1953⟩,⟨(R u57 Z3020 57),Z7268,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4308 u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1365 u28 28),(R Z5280 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2207,Z6836,Z2207,Z2207⟩,⟨Z3375,Z7485,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),(R Z4614 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1585,(R Z5434 u107 107),Z1585,Z1585⟩,⟨(R u57 Z2512 57),Z6926,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3570,Z7639,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3839,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z967 u84 84),Z5036,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z1846 100),Z5741,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u62 Z2792 62),Z7182,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4161 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1984 7),(R Z6754 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7297 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z620,Z4380,Z620,Z620⟩,⟨Z1393,(R Z5321 u90 90),Z1393,Z1393⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6865,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3443,Z7519,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z775 12),Z4688,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1634,(R Z5479 u107 107),Z1634,Z1634⟩,⟨(R Z2586 u52 52),Z6976,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3615,Z7723,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3671,(R Z7756 u28 28),(R u1 Z18 1)⟩,⟨(R u1 Z830 1),Z4924,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1659,Z5540,Z1659,Z1659⟩,⟨(R Z2638 u52 52),Z7026,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨Z268,Z3882,Z268,Z268⟩,⟨(R Z1073 u117 117),(R Z5071 u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u100 Z1867 100),Z5855,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7214,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4227,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1203,(R (R Z5204 u90 90) u117 117),Z1203,Z1203⟩,⟨Z2030,Z6789,Z2030,Z2030⟩,⟨(R u63 Z3231 63),(R Z7421 u52 52),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z675 u30 30),Z4445,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1495 u125 125),(R Z5367 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2458,Z6890,Z2458,Z2458⟩,⟨Z3501,Z7565,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R Z7792 u52 52),(R u65 Z34 65)⟩,⟨Z879,Z4955,Z879,Z879⟩,⟨(R (R Z1736 u36 36) u42 42),Z5603,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2661,Z7079,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z302 7),Z4067,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1109,(R Z5096 u84 84),Z1109,Z1109⟩,⟨Z1929,Z6705,Z1929,Z1929⟩,⟨(R u57 Z2946 57),Z7247,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4287 u90 90),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u121 Z1277 121),Z5240,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),Z6813,(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122)⟩,⟨Z3333,(R (R Z7451 u28 28) u52 52),Z3333,Z3333⟩⟩,⟨⟨(R Z703 u110 110),(R Z4539 u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u63 Z1560 63),(R (R Z5408 u90 90) u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2488,Z6911,Z2488,Z2488⟩,⟨Z3533,(R (R Z7595 u28 28) u52 52),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3806,(R Z7849 u52 52),(R u65 Z66 65)⟩,⟨Z924,Z4984,Z924,Z924⟩,⟨Z1765,(R Z5648 u117 117),Z1765,Z1765⟩,⟨(R Z2743 u61 61),Z7124,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4129 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),(R Z5122 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1960,Z6735,Z1960,Z1960⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7277,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u12 Z550 12),Z4319,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1373,Z5293,Z1373,Z1373⟩,⟨Z2248,(R Z6841 u28 28),Z2248,Z2248⟩,⟨Z3384,Z7492,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z740 71),Z4652,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1601 u127 127),(R Z5439 u117 117),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u57 Z2524 57),Z6932,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3579,(R Z7688 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨Z973,Z5042,Z973,Z973⟩,⟨(R u100 Z1850 100),(R Z5797 u107 107),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R Z2821 u117 117) u120 120),Z7191,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4166 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),(R (R Z5174 u84 84) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1992 7),Z6760,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3106,(R Z7343 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z628,Z4394,Z628,Z628⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5327 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2364 62),Z6874,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3449,(R Z7524 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z788,Z4704,Z788,Z788⟩,⟨Z1640,Z5492,Z1640,Z1640⟩,⟨Z2598,(R Z6982 u28 28),Z2598,Z2598⟩,⟨Z3619,(R Z7730 u52 52),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R Z7740 u28 28),(R u1 Z4 1)⟩,⟨Z804,(R Z4906 u84 84),Z804,Z804⟩,⟨Z1646,(R Z5504 u117 117),Z1646,Z1646⟩,⟨(R Z2608 u122 122),(R Z6996 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z194,Z3866,Z194,Z194⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5052 u117 117),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u100 Z1856 100),(R Z5805 u107 107),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7198,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4175 u84 84) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1183,(R (R Z5183 u84 84) u117 117),Z1183,Z1183⟩,⟨(R u71 Z2007 71),Z6766,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3118 u122 122),Z7398,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z637,(R Z4407 u117 117),Z637,Z637⟩,⟨Z1461,(R (R Z5336 u90 90) u117 117),Z1461,Z1461⟩,⟨(R u63 Z2407 63),(R Z6879 u52 52),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3456,(R (R Z7529 u28 28) u52 52),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3690,(R Z7763 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),Z4935,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),Z5566,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2645,Z7040,Z2645,Z2645⟩⟩,⟨⟨Z288,Z3899,Z288,Z288⟩,⟨Z1082,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1082,Z1082⟩,⟨(R Z1893 u45 45),Z6097,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u56 Z2894 56),Z7223,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u65 Z418 65),Z4247,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5216,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u56 Z2046 56),Z6794,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u126 Z3302 126),Z7437,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z681,(R Z4455 u117 117),Z681,Z681⟩,⟨(R u126 Z1530 126),(R (R Z5384 u90 90) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2467,Z6895,Z2467,Z2467⟩,⟨Z3512,Z7583,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3778,Z7823,(R u1 Z39 1)⟩,⟨Z889,(R Z4962 u117 117),Z889,Z889⟩,⟨Z1744,(R Z5620 u107 107),Z1744,Z1744⟩,⟨Z2694,Z7091,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z310 7),Z4097,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1115,(R Z5104 u84 84),Z1115,Z1115⟩,⟨Z1939,Z6717,Z1939,Z1939⟩,⟨(R u121 Z2962 121),(R Z7254 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4295 u90 90),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5261,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2191,Z6818,Z2191,Z2191⟩,⟨Z3351,Z7469,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z713 7),(R Z4598 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u63 Z1571 63),(R Z5422 u107 107),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2501 u110 110),Z6918,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3548,(R Z7625 u52 52),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3827,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z943,Z5007,Z943,Z943⟩,⟨(R Z1790 u36 36),(R Z5723 u107 107),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u62 Z2780 62),(R Z7134 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4138 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),(R Z5142 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1971 u110 110),(R Z6746 u52 52),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z3046 121),(R Z7288 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z559 12),Z4350,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1379,Z5301,Z1379,Z1379⟩,⟨(R u106 (R u100 Z2279 100) 106),(R Z6847 u28 28),(R u106 (R u100 Z2279 100) 106),(R u106 (R u100 Z2279 100) 106)⟩,⟨Z3422,(R Z7502 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z749 71),Z4666,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1606,Z5459,Z1606,Z1606⟩,⟨(R u121 Z2548 121),Z6955,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3596,(R Z7693 u28 28),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3647,(R (R Z7746 u28 28) u52 52),(R u1 Z10 1)⟩,⟨Z808,(R Z4914 u84 84),Z808,Z808⟩,⟨Z1652,Z5515,Z1652,Z1652⟩,⟨Z2613,Z7016,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3875,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,(R Z5060 u84 84),Z1044,Z1044⟩,⟨(R u100 Z1860 100),Z5838,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7202,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4183 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1193,(R Z5194 u90 90),Z1193,Z1193⟩,⟨(R u71 Z2016 71),Z6779,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3123 u122 122),Z7407,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z652,Z4425,Z652,Z652⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5345 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u63 Z2420 63),(R Z6883 u52 52),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3472,Z7551,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3725,(R Z7767 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),(R (R Z4943 u90 90) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),(R Z5573 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,(R Z7051 u52 52),Z2651,Z2651⟩⟩,⟨⟨Z292,(R Z4050 u84 84),Z292,Z292⟩,⟨(R Z1100 u30 30),(R (R (R Z5084 u84 84) u90 90) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u109 Z1902 109),Z6397,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z7234,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4262 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),Z5224,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 Z2067 100),Z6801,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3317,(R Z7444 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z689,(R Z4518 u107 107),Z689,Z689⟩,⟨(R u126 Z1542 126),(R Z5397 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2477 u64 64),(R Z6899 u52 52),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3521,(R Z7588 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3786,Z7831,(R u1 Z43 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z4972,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u106 (R u100 Z1752 100) 106),Z5633,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7103,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4107 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1123,(R Z5110 u84 84),Z1123,Z1123⟩,⟨Z1949,Z6725,Z1949,Z1949⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7261,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4300 u90 90) u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1358,Z5266,Z1358,Z1358⟩,⟨Z2200,Z6832,Z2200,Z2200⟩,⟨Z3359,(R Z7481 u52 52),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z720 7),(R Z4604 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1581,(R Z5427 u117 117),Z1581,Z1581⟩,⟨(R Z2506 u110 110),Z6923,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3566,Z7631,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3832,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z961,(R Z5024 u107 107),Z961,Z961⟩,⟨(R u100 Z1797 100),Z5736,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7168 u52 52),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z334,(R Z4147 u84 84),Z334,Z334⟩,⟨(R u7 Z1149 7),(R (R Z5158 u84 84) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1976 u110 110),Z6751,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3071,(R Z7292 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4363,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1390,(R Z5316 u90 90),Z1390,Z1390⟩,⟨(R u109 Z2336 109),(R Z6854 u52 52),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3433,Z7515,Z3433,Z3433⟩⟩,⟨⟨(R u12 Z770 12),Z4675,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5475 u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2581 u52 52),Z6965,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3612,Z7714,Z3612,Z3612⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3663,(R Z7751 u28 28),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R Z4919 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1656,Z5536,Z1656,Z1656⟩,⟨Z2633,Z7023,Z2633,Z2633⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3879,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,(R Z5067 u84 84),Z1054,Z1054⟩,⟨(R u100 Z1864 100),Z5845,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7210,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4191 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u56 Z1200 56),(R Z5201 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u71 Z2022 71),Z6784,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3203 126),Z7418,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z661,(R Z4436 u107 107),Z661,Z661⟩,⟨Z1485,(R Z5350 u90 90),Z1485,Z1485⟩,⟨(R (R Z2452 u107 107) u127 127),Z6887,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3491,Z7561,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3757,(R Z7780 u52 52),(R u65 Z31 65)⟩,⟨Z873,(R (R Z4948 u90 90) u117 117),Z873,Z873⟩,⟨Z1718,(R Z5599 u107 107),Z1718,Z1718⟩,⟨Z2658,Z7069,Z2658,Z2658⟩⟩,⟨⟨Z296,Z4056,Z296,Z296⟩,⟨Z1105,(R Z5091 u84 84),Z1105,Z1105⟩,⟨Z1925,Z6661,Z1925,Z1925⟩,⟨(R u57 Z2939 57),Z7243,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z4279 u90 90) u107 107),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u57 Z1248 57),(R Z5231 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2097 57),Z6807,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3322,(R Z7448 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z700 u110 110),Z4530,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1555,(R Z5403 u90 90),Z1555,Z1555⟩,⟨Z2485,Z6905,Z2485,Z2485⟩,⟨Z3528,(R Z7592 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3801,(R Z7844 u52 52),(R u65 Z63 65)⟩,⟨Z917,Z4977,Z917,Z917⟩,⟨(R u106 Z1756 106),(R Z5639 u117 117),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2738,Z7112,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z321 71),(R Z4123 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1127,(R (R Z5118 u84 84) u107 107),Z1127,Z1127⟩,⟨Z1954,Z6732,Z1954,Z1954⟩,⟨(R u57 Z3021 57),Z7269,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z545 u107 107),Z4314,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1368,(R (R Z5281 u107 107) u117 117),Z1368,Z1368⟩,⟨Z2210,(R Z6837 u52 52),Z2210,Z2210⟩,⟨Z3376,(R Z7486 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z733 71),(R Z4615 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1590,Z5436,Z1590,Z1590⟩,⟨(R u57 Z2515 57),Z6929,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3572,(R Z7641 u52 52),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z968 u84 84),Z5037,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u100 Z1847 100),Z5745,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u126 Z2815 126),Z7184,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4162 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),(R (R Z5163 u84 84) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1986 7),Z6755,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7322 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4386 u107 107),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1427,(R Z5322 u90 90),Z1427,Z1427⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z6866,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,⟨Z3445,(R Z7520 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R u12 Z777 12),(R Z4695 u117 117),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1637,Z5488,Z1637,Z1637⟩,⟨Z2587,Z6978,Z2587,Z2587⟩,⟨Z3616,(R Z7725 u52 52),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R Z7758 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z840 65),Z4926,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),(R Z5552 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2640,Z7035,Z2640,Z2640⟩⟩,⟨⟨Z269,Z3883,Z269,Z269⟩,⟨(R Z1075 u117 117),(R (R Z5073 u84 84) u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u100 Z1868 100),(R Z5858 u117 117),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7216,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4228,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1210,(R Z5206 u90 90),Z1210,Z1210⟩,⟨(R u56 Z2033 56),Z6790,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7424 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z676 u30 30),Z4446,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1496 u125 125),(R Z5368 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2459,(R Z6891 u28 28),Z2459,Z2459⟩,⟨Z3503,(R Z7566 u52 52),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z3762,(R Z7796 u52 52),Z35⟩,⟨Z882,(R Z4957 u107 107),Z882,Z882⟩,⟨(R u100 Z1739 100),(R Z5604 u117 117),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2662,(R Z7080 u52 52),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z304 7),Z4071,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1110,(R Z5097 u84 84),Z1110,Z1110⟩,⟨Z1931,(R Z6709 u52 52),Z1931,Z1931⟩,⟨(R u57 Z2947 57),(R Z7248 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4288 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u121 Z1279 121),Z5241,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),Z6814,(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122)⟩,⟨Z3335,(R Z7452 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z704 u110 110),Z4545,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u63 Z1562 63),(R Z5410 u90 90),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2489,Z6913,Z2489,Z2489⟩,⟨Z3534,(R Z7596 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3808,(R Z7851 u52 52),(R u65 Z67 65)⟩,⟨Z926,Z4985,Z926,Z926⟩,⟨Z1779,(R Z5718 u107 107),Z1779,Z1779⟩,⟨(R Z2744 u61 61),(R Z7126 u52 52),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4130 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),(R (R Z5123 u84 84) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1962,Z6737,Z1962,Z1962⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7279,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u12 Z551 12),Z4327,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1374,(R Z5294 u117 117),Z1374,Z1374⟩,⟨(R u12 Z2249 12),(R Z6843 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3385,Z7494,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z742 71),Z4654,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1602 u127 127),Z5441,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u121 Z2535 121),Z6933,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3589,(R Z7689 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3861,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z976,(R Z5043 u117 117),Z976,Z976⟩,⟨(R u100 Z1852 100),(R (R Z5798 u107 107) u117 117),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2825,(R Z7192 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z342 7),(R Z4170 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),(R Z5176 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1993 7),Z6761,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3114,(R Z7357 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u109 Z629 109),Z4395,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5329 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2368 62),Z6875,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3451,(R Z7525 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z794,(R Z4715 u117 117),Z794,Z794⟩,⟨Z1641,Z5494,Z1641,Z1641⟩,⟨Z2599,Z6986,Z2599,Z2599⟩,⟨Z3620,(R Z7732 u52 52),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R Z7741 u28 28),(R u1 Z5 1)⟩,⟨(R Z805 u76 76),(R Z4908 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1649,Z5510,Z1649,Z1649⟩,⟨(R Z2610 u122 122),Z7003,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3868,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R (R Z5057 u84 84) u90 90),Z1023,Z1023⟩,⟨(R u100 Z1857 100),(R (R Z5807 u107 107) u117 117),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u56 Z2831 56),Z7199,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4176 u84 84) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1187,(R Z5185 u84 84),Z1187,Z1187⟩,⟨(R u71 Z2010 71),Z6768,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3119 u122 122),Z7400,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u109 Z641 109),Z4414,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1464,(R Z5338 u90 90),Z1464,Z1464⟩,⟨Z2408,Z6880,Z2408,Z2408⟩,⟨Z3458,(R Z7530 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3691,(R (R Z7764 u28 28) u52 52),(R u65 Z24 65)⟩,⟨(R u65 Z851 65),(R Z4937 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),Z5567,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2646,(R Z7043 u28 28),Z2646,Z2646⟩⟩,⟨⟨Z289,(R Z3903 u84 84),Z289,Z289⟩,⟨Z1088,(R (R Z5081 u84 84) u90 90),Z1088,Z1088⟩,⟨Z1894,Z6289,Z1894,Z1894⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z7224,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4248,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5217,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2052 u36 36),Z6795,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z3303 126),Z7440,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z683,Z4461,Z683,Z683⟩,⟨(R u126 Z1535 126),(R (R Z5385 u90 90) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2469,Z6896,Z2469,Z2469⟩,⟨Z3515,Z7584,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3780,(R Z7825 u52 52),(R u1 Z40 1)⟩,⟨Z897,Z4964,Z897,Z897⟩,⟨(R u106 Z1746 106),(R (R Z5621 u107 107) u117 117),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u100 Z2695 100),(R Z7093 u52 52),(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u7 Z312 7),Z4098,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1118,(R (R Z5106 u84 84) u107 107),Z1118,Z1118⟩,⟨Z1942,Z6718,Z1942,Z1942⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R Z7255 u28 28) u52 52),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4297 u90 90) u117 117),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1312 u28 28),Z5262,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2194,Z6825,Z2194,Z2194⟩,⟨Z3352,Z7470,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z714 7),(R Z4599 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u63 Z1572 63),Z5424,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2502 u110 110),Z6919,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3550,Z7626,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z87,Z3828,Z87,Z87⟩,⟨Z954,(R Z5008 u117 117),Z954,Z954⟩,⟨Z1791,Z5732,Z1791,Z1791⟩,⟨(R u62 Z2781 62),(R Z7136 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4139 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),(R Z5143 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1972 u110 110),Z6748,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z3048 121),Z7289,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4354 u117 117),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1384,Z5305,Z1384,Z1384⟩,⟨(R u106 Z2280 106),Z6851,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3424,Z7508,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z751 71),Z4667,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1614,(R Z5460 u117 117),Z1614,Z1614⟩,⟨(R Z2556 u117 117),(R Z6957 u52 52),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3609,(R Z7694 u28 28),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R Z7747 u28 28),(R u1 Z12 1)⟩,⟨(R Z809 u76 76),(R Z4915 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1653,Z5516,Z1653,Z1653⟩,⟨Z2625,Z7017,Z2625,Z2625⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3876,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1046,(R Z5062 u84 84),Z1046,Z1046⟩,⟨(R u100 Z1861 100),(R Z5839 u117 117),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u63 Z2836 63),Z7203,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4184 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u56 Z1195 56),(R Z5195 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u71 Z2018 71),Z6780,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z3191 62),(R Z7409 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z653,Z4427,Z653,Z653⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5346 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2423 u45 45),Z6884,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3473,Z7557,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3742,(R (R Z7768 u28 28) u52 52),(R u65 Z28 65)⟩,⟨Z859,(R Z4945 u90 90),Z859,Z859⟩,⟨(R u65 Z1704 65),Z5575,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,Z7054,Z2652,Z2652⟩⟩,⟨⟨Z293,(R Z4051 u84 84),Z293,Z293⟩,⟨(R Z1101 u30 30),(R (R Z5086 u84 84) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u109 Z1908 109),Z6513,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),Z7237,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z436 u105 105),(R Z4263 u90 90),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R u57 Z1242 57),(R Z5226 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2069 100),Z6802,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3318,(R Z7445 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z690,(R Z4519 u107 107),Z690,Z690⟩,⟨(R u126 Z1546 126),(R Z5398 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2478 u64 64),Z6900,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3522,(R Z7589 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3787,(R Z7832 u52 52),(R u1 Z44 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4973,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u106 (R u100 Z1753 100) 106),(R Z5634 u117 117),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨Z2729,Z7104,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z318 71),Z4114,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1124,(R (R Z5111 u84 84) u117 117),Z1124,Z1124⟩,⟨Z1950,Z6727,Z1950,Z1950⟩,⟨Z3018,Z7262,Z3018,Z3018⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4306 u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1363 u28 28),(R Z5278 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2204,Z6834,Z2204,Z2204⟩,⟨Z3372,Z7483,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4607 u107 107) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1582,Z5429,Z1582,Z1582⟩,⟨Z2507,Z6924,Z2507,Z2507⟩,⟨Z3568,(R Z7632 u52 52),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z964 u84 84),(R (R Z5025 u107 107) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1817 u107 107),Z5738,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 Z2789 62),Z7175,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4154 u84 84) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),(R (R Z5159 u84 84) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1977,Z6752,Z1977,Z1977⟩,⟨(R (R Z3092 u52 52) u64 64),Z7293,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4371,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1391,(R (R Z5318 u90 90) u107 107),Z1391,Z1391⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R Z6861 u52 52),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,⟨Z3437,Z7517,Z3437,Z3437⟩⟩,⟨⟨(R u12 Z771 12),(R Z4679 u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5476 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2582 u52 52),(R Z6969 u52 52),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3613,Z7715,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3665,(R (R Z7752 u28 28) u52 52),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R Z4921 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1657,Z5537,Z1657,Z1657⟩,⟨(R Z2634 u52 52),Z7024,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z247,Z3880,Z247,Z247⟩,⟨Z1070,(R Z5068 u84 84),Z1070,Z1070⟩,⟨(R u100 Z1865 100),(R Z5848 u117 117),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7211,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z386,Z4199,Z386,Z386⟩,⟨(R u56 Z1201 56),(R Z5202 u90 90),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u71 Z2023 71),Z6786,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3208 126),Z7419,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z663,Z4442,Z663,Z663⟩,⟨Z1487,(R (R Z5364 u90 90) u107 107),Z1487,Z1487⟩,⟨Z2454,Z6888,Z2454,Z2454⟩,⟨Z3498,(R Z7562 u52 52),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,Z7790,(R u65 Z32 65)⟩,⟨Z875,(R Z4950 u90 90),Z875,Z875⟩,⟨(R (R Z1734 u36 36) u42 42),Z5601,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨Z2659,(R Z7072 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z297,(R Z4058 u90 90),Z297,Z297⟩,⟨Z1106,(R (R Z5093 u84 84) u107 107),Z1106,Z1106⟩,⟨Z1926,Z6677,Z1926,Z1926⟩,⟨(R u57 Z2941 57),Z7244,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z454 12),(R Z4285 u90 90),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R u121 Z1274 121),Z5233,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2099 57),(R Z6808 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3326,(R Z7449 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z701 u110 110),Z4535,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1556,(R (R Z5404 u90 90) u117 117),Z1556,Z1556⟩,⟨Z2486,Z6906,Z2486,Z2486⟩,⟨Z3530,(R Z7593 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3803,(R Z7846 u52 52),(R u65 Z64 65)⟩,⟨Z919,Z4980,Z919,Z919⟩,⟨Z1757,Z5641,Z1757,Z1757⟩,⟨(R Z2740 u61 61),Z7114,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4126 u84 84) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1128,(R Z5120 u84 84),Z1128,Z1128⟩,⟨Z1956,Z6733,Z1956,Z1956⟩,⟨(R u57 Z3022 57),Z7275,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z547 12),Z4317,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1369,(R Z5283 u107 107),Z1369,Z1369⟩,⟨Z2212,Z6838,Z2212,Z2212⟩,⟨Z3380,(R Z7488 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z736 71),Z4649,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1591,Z5437,Z1591,Z1591⟩,⟨(R u57 Z2516 57),(R Z6930 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3574,Z7674,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,(R Z5038 u117 117),Z969,Z969⟩,⟨(R u100 Z1848 100),(R Z5748 u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u126 Z2816 126),Z7188,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4163 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),(R Z5172 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1987 7),Z6757,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3102,Z7337,Z3102,Z3102⟩⟩,⟨⟨(R Z625 u45 45),(R Z4387 u107 107),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5323 u90 90) u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),(R Z6867 u52 52),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨Z3446,Z7521,Z3446,Z3446⟩⟩,⟨⟨Z782,Z4702,Z782,Z782⟩,⟨Z1638,Z5489,Z1638,Z1638⟩,⟨Z2589,Z6979,Z2589,Z2589⟩,⟨Z3617,Z7727,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R Z7759 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),Z4930,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),(R Z5553 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2642,(R Z7036 u52 52),Z2642,Z2642⟩⟩,⟨⟨Z270,Z3884,Z270,Z270⟩,⟨Z1076,(R (R Z5074 u84 84) u90 90),Z1076,Z1076⟩,⟨(R u100 Z1869 100),(R Z5864 u117 117),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7217 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4230,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1222,Z5209,Z1222,Z1222⟩,⟨(R u56 Z2038 56),(R Z6791 u52 52),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7428,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z677 u30 30),Z4447,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1497 u125 125),(R (R Z5369 u90 90) u117 117),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2461,Z6892,Z2461,Z2461⟩,⟨Z3505,(R Z7568 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,Z7808,(R u1 Z36 1)⟩,⟨Z884,Z4959,Z884,Z884⟩,⟨(R u106 (R u100 Z1740 100) 106),Z5606,(R u106 (R u100 Z1740 100) 106),(R u106 (R u100 Z1740 100) 106)⟩,⟨Z2663,Z7082,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z305 7),Z4079,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1112,(R (R Z5098 u84 84) u117 117),Z1112,Z1112⟩,⟨Z1935,Z6713,Z1935,Z1935⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7250 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z493,(R Z4290 u90 90),Z493,Z493⟩,⟨(R u121 Z1280 121),Z5242,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),Z6815,(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,⟨Z3337,Z7457,Z3337,Z3337⟩⟩,⟨⟨Z705,Z4547,Z705,Z705⟩,⟨(R u63 Z1566 63),(R (R Z5413 u90 90) u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2490,Z6914,Z2490,Z2490⟩,⟨Z3545,(R Z7603 u52 52),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3809,(R Z7852 u52 52),(R u65 Z68 65)⟩,⟨Z938,Z4986,Z938,Z938⟩,⟨Z1782,(R Z5719 u107 107),Z1782,Z1782⟩,⟨Z2772,(R Z7128 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z327 71),(R Z4131 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),(R Z5125 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1963,(R Z6738 u28 28),Z1963,Z1963⟩,⟨(R u57 Z3032 57),Z7283,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4334 u107 107),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1375,Z5296,Z1375,Z1375⟩,⟨(R u12 Z2252 12),(R Z6844 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3386,Z7496,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z745 71),Z4655,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1603 u127 127),(R Z5455 u107 107),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2541 121),Z6940,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3591,(R Z7690 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3862,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z982,Z5045,Z982,Z982⟩,⟨(R u100 Z1853 100),(R Z5800 u107 107),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u56 Z2826 56),Z7193,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4171 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),(R Z5178 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1995 7),(R Z6762 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3115,Z7365,Z3115,Z3115⟩⟩,⟨⟨Z631,Z4396,Z631,Z631⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5331 u90 90) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2370 u42 42) u45 45),(R Z6876 u52 52),(R (R Z2370 u42 42) u45 45),(R (R Z2370 u42 42) u45 45)⟩,⟨Z3452,(R Z7526 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z798,(R Z4716 u117 117),Z798,Z798⟩,⟨Z1642,(R Z5495 u117 117),Z1642,Z1642⟩,⟨Z2602,Z6988,Z2602,Z2602⟩,⟨Z3632,(R Z7734 u28 28),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R Z7743 u28 28),(R u1 Z6 1)⟩,⟨(R Z806 u76 76),(R Z4910 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1650,(R Z5512 u107 107),Z1650,Z1650⟩,⟨(R Z2611 u122 122),(R Z7014 u52 52),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3873,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1030,(R Z5058 u84 84),Z1030,Z1030⟩,⟨(R u100 Z1858 100),(R Z5809 u107 107),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u56 Z2832 56),(R Z7200 u52 52),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4181 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u56 Z1189 56),(R (R Z5188 u84 84) u117 117),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u71 Z2012 71),Z6774,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3120 u122 122),(R Z7401 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u109 Z644 109),Z4415,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5341 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u63 Z2409 63),(R Z6881 u52 52),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3469,Z7534,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3696,(R Z7765 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),(R Z4939 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1695 65),(R Z5568 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2647,Z7049,Z2647,Z2647⟩⟩,⟨⟨Z290,Z3919,Z290,Z290⟩,⟨(R Z1097 u30 30),(R (R Z5082 u84 84) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1897 u45 45),Z6329,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z7225 u52 52),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4254 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5218 u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u100 Z2057 100),(R Z6796 u28 28),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u126 Z3306 126),Z7441,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z684,Z4462,Z684,Z684⟩,⟨(R u126 Z1536 126),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2472,Z6897,Z2472,Z2472⟩,⟨Z3517,(R Z7586 u52 52),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3783,(R Z7828 u52 52),(R u1 Z41 1)⟩,⟨Z909,Z4968,Z909,Z909⟩,⟨(R u106 (R u100 Z1749 100) 106),(R Z5623 u107 107),(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨(R u100 Z2700 100),Z7096,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u7 Z314 7),Z4103,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1119,(R Z5108 u84 84),Z1119,Z1119⟩,⟨Z1945,Z6719,Z1945,Z1945⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7256 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z519,(R (R Z4298 u90 90) u117 117),Z519,Z519⟩,⟨(R (R Z1314 u28 28) u30 30),Z5263,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2196,Z6828,Z2196,Z2196⟩,⟨Z3353,Z7471,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z716 7),(R Z4602 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1574,Z5425,Z1574,Z1574⟩,⟨(R Z2503 u110 110),Z6920,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3563,Z7627,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z88,Z3829,Z88,Z88⟩,⟨Z956,Z5010,Z956,Z956⟩,⟨(R u100 Z1792 100),Z5733,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7155,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4145 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),(R (R Z5144 u84 84) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1974 u110 110),Z6749,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z3059 121),(R Z7290 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4355 u117 117),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1388,(R Z5308 u117 117),Z1388,Z1388⟩,⟨(R u106 (R u100 Z2282 100) 106),Z6852,(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,⟨Z3425,(R Z7510 u52 52),Z3425,Z3425⟩⟩,⟨⟨Z758,Z4668,Z758,Z758⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5462,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z6958,Z2560,Z2560⟩,⟨Z3610,(R (R Z7695 u28 28) u52 52),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3651,(R Z7749 u28 28),(R u1 Z13 1)⟩,⟨(R Z810 u76 76),(R Z4916 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1654,Z5519,Z1654,Z1654⟩,⟨Z2629,Z7021,Z2629,Z2629⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3877,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1049,(R (R Z5064 u84 84) u107 107),Z1049,Z1049⟩,⟨(R u100 Z1862 100),Z5841,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u63 Z2839 63),Z7204,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4189 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u56 Z1197 56),(R Z5197 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2019 71),Z6782,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z7412,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z654,(R Z4434 u107 107),Z654,Z654⟩,⟨Z1475,(R Z5347 u90 90),Z1475,Z1475⟩,⟨(R u109 Z2429 109),Z6885,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3488,(R Z7559 u52 52),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3754,Z7778,(R u65 Z29 65)⟩,⟨Z864,(R Z4946 u90 90),Z864,Z864⟩,⟨(R Z1706 u105 105),Z5579,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2655,Z7055,Z2655,Z2655⟩⟩,⟨⟨Z294,Z4054,Z294,Z294⟩,⟨(R Z1102 u30 30),(R Z5088 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1920 u117 117),(R Z6565 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2933 57),(R Z7238 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z440,(R Z4271 u90 90),Z440,Z440⟩,⟨(R u57 Z1244 57),Z5228,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u100 Z2074 100),(R Z6804 u52 52),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3319,(R Z7446 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z692,Z4527,Z692,Z692⟩,⟨Z1553,(R (R Z5399 u90 90) u117 117),Z1553,Z1553⟩,⟨(R Z2479 u64 64),Z6902,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3524,(R Z7590 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3789,(R Z7842 u52 52),(R u1 Z45 1)⟩,⟨(R Z915 u90 90),Z4974,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u100 Z1754 100),Z5636,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2731,(R Z7105 u52 52),Z2731,Z2731⟩⟩,⟨⟨(R u71 Z319 71),Z4115,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1125,(R Z5113 u84 84),Z1125,Z1125⟩,⟨Z1951,(R Z6729 u52 52),Z1951,Z1951⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7263 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4307 u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1364 u28 28),(R Z5279 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2206,Z6835,Z2206,Z2206⟩,⟨Z3373,(R Z7484 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),(R Z4613 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1584,Z5432,Z1584,Z1584⟩,⟨(R u57 Z2509 57),Z6925,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3569,(R Z7633 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3835,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z966 u84 84),(R Z5027 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z1845 100),(R Z5739 u117 117),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u62 Z2790 62),(R Z7178 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4156 u84 84) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),(R (R Z5160 u84 84) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1981 7),Z6753,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7294,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z599,Z4379,Z599,Z599⟩,⟨Z1392,(R Z5320 u90 90),Z1392,Z1392⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z6864,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,⟨Z3441,Z7518,Z3441,Z3441⟩⟩,⟨⟨Z774,Z4687,Z774,Z774⟩,⟨Z1633,(R (R Z5477 u107 107) u117 117),Z1633,Z1633⟩,⟨Z2585,Z6975,Z2585,Z2585⟩,⟨Z3614,Z7717,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3670,(R Z7753 u28 28),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),Z4922,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1658,(R Z5538 u117 117),Z1658,Z1658⟩,⟨(R Z2635 u52 52),(R Z7025 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z267,Z3881,Z267,Z267⟩,⟨(R Z1072 u117 117),(R (R Z5069 u84 84) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u100 Z1866 100),(R Z5853 u117 117),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7213 u52 52),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z387,Z4203,Z387,Z387⟩,⟨(R u56 Z1202 56),(R Z5203 u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2024,Z6788,Z2024,Z2024⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z7420,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R Z673 u30 30),Z4443,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1490,(R Z5366 u90 90),Z1490,Z1490⟩,⟨Z2456,Z6889,Z2456,Z2456⟩,⟨Z3500,Z7563,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3759,Z7791,(R u65 Z33 65)⟩,⟨Z877,Z4953,Z877,Z877⟩,⟨(R Z1735 u36 36),Z5602,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2660,Z7078,Z2660,Z2660⟩⟩,⟨⟨Z298,Z4062,Z298,Z298⟩,⟨Z1108,(R Z5095 u84 84),Z1108,Z1108⟩,⟨Z1928,Z6685,Z1928,Z1928⟩,⟨(R u57 Z2945 57),Z7245,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4286 u90 90),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u121 Z1276 121),(R Z5238 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 Z2177 106),Z6811,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3328,(R Z7450 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z702 u110 110),(R Z4537 u117 117),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u63 Z1557 63),(R Z5406 u90 90),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2487,(R Z6907 u28 28),Z2487,Z2487⟩,⟨Z3531,(R Z7594 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3805,(R Z7848 u52 52),(R u65 Z65 65)⟩,⟨Z921,(R Z4982 u107 107),Z921,Z921⟩,⟨(R u106 Z1758 106),Z5645,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2741 u61 61),(R Z7118 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4127 u84 84) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1129,(R Z5121 u84 84),Z1129,Z1129⟩,⟨Z1957,Z6734,Z1957,Z1957⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7276 u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u12 Z548 12),Z4318,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1372,Z5292,Z1372,Z1372⟩,⟨Z2242,(R Z6839 u28 28),Z2242,Z2242⟩,⟨Z3382,(R Z7491 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z739 71),Z4650,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1600,Z5438,Z1600,Z1600⟩,⟨(R u57 Z2518 57),Z6931,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3575,(R Z7687 u52 52),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z971,Z5040,Z971,Z971⟩,⟨(R u100 Z1849 100),(R Z5796 u107 107),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u126 Z2818 126),Z7189,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4164 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),(R Z5173 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1990 7),Z6759,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3104,Z7338,Z3104,Z3104⟩⟩,⟨⟨Z626,Z4393,Z626,Z626⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5325 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u62 Z2362 62),Z6870,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3447,(R Z7522 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z787,Z4703,Z787,Z787⟩,⟨Z1639,(R Z5490 u117 117),Z1639,Z1639⟩,⟨Z2590,(R Z6980 u52 52),Z2590,Z2590⟩,⟨Z3618,(R Z7728 u52 52),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R Z7760 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),Z4931,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1668 1),(R Z5554 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2643,Z7038,Z2643,Z2643⟩⟩,⟨⟨Z271,Z3885,Z271,Z271⟩,⟨Z1077,(R (R Z5075 u84 84) u90 90),Z1077,Z1077⟩,⟨(R u100 Z1870 100),Z6029,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u56 Z2881 56),Z7220,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u1 Z404 1),Z4235,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1229 u84 84),Z5211,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u56 Z2044 56),Z6792,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7433,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z679,Z4450,Z679,Z679⟩,⟨(R Z1498 u125 125),(R Z5371 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2463,Z6893,Z2463,Z2463⟩,⟨Z3506,(R Z7578 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3775,(R Z7810 u52 52),(R u1 Z37 1)⟩,⟨Z885,Z4960,Z885,Z885⟩,⟨(R u100 Z1741 100),(R Z5618 u107 107),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2664,Z7083,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z308 7),(R Z4086 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1113,(R Z5100 u84 84),Z1113,Z1113⟩,⟨Z1936,Z6715,Z1936,Z1936⟩,⟨(R u121 Z2955 121),(R Z7252 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4291 u90 90),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R Z1282 u90 90),(R Z5243 u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R Z6816 u52 52),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122)⟩,⟨Z3339,Z7458,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z707 7),Z4548,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u63 Z1568 63),Z5418,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2499,(R Z6915 u52 52),Z2499,Z2499⟩,⟨Z3546,Z7615,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z940,Z4989,Z940,Z940⟩,⟨(R Z1787 u36 36),(R Z5720 u107 107),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z7132 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4134 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),(R (R Z5139 u84 84) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1966,Z6744,Z1966,Z1966⟩,⟨(R u57 Z3033 57),Z7286,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z555 12),Z4342,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1376,Z5298,Z1376,Z1376⟩,⟨(R u12 Z2261 12),(R Z6845 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3388,Z7497,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z746 71),(R Z4658 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1604 u127 127),Z5457,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2542 121),(R Z6944 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3593,(R Z7691 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3863,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5047 u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u100 Z1854 100),(R Z5802 u107 107),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u63 (R u56 Z2827 56) 63),Z7195,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4172 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),(R (R Z5179 u84 84) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1996 7),Z6763,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3116,Z7387,Z3116,Z3116⟩⟩,⟨⟨(R u109 Z632 109),Z4402,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1447,(R Z5333 u90 90),Z1447,Z1447⟩,⟨Z2401,Z6877,Z2401,Z2401⟩,⟨Z3454,(R Z7527 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z799,(R Z4904 u84 84),Z799,Z799⟩,⟨Z1643,Z5497,Z1643,Z1643⟩,⟨Z2605,(R Z6990 u52 52),Z2605,Z2605⟩,⟨Z3633,(R Z7737 u28 28),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38572 ok38572)
