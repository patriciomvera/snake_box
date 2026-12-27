import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s34413 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490135) (lf 7674737344151785357360) (lf 90117)) (node (lf 55528357404707) (lf 1144037459110920216) (lf 55528357404707) (lf 55528357404707)) (node (lf 125908377215173) (lf 1144016568389910586) (lf 125908377215173) (lf 125908377215173)) (node (lf 16711999717) (lf 675616912067182604) (lf 16711999717) (lf 16711999717))) (node (node (lf 614411) (lf 9060024344) (lf 614411) (lf 614411)) (node (lf 103915460059301) (lf 900814488306286632) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124504285399777292) (lf 1117009263874359380) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 2007219) (lf 6493992585651732906004) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 12483354682) (lf 14161191059) (lf 14161191059)) (node (lf 30239992635415) (lf 136350985551916) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 1103490771363348516) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114775742) (lf 7969759134248457289750) (lf 17114775742) (lf 17114775742))) (node (node (lf 18143888236565) (lf 125351439925259) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956091) (lf 12885770304) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843297) (lf 96760244731912) (lf 1843297) (lf 1843297)) (node (lf 3457321) (lf 108857959956512) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1204359) (lf 3359079) (lf 1071964475802632260) (lf 1204359)) (node (lf 56628540153895) (lf 105563585773596) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217821735768226848774) (lf 1008911876090413120) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288176133265261412394) (lf 7305649320498383061004) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 253969) (lf 123154362794008) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 15435874344) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 1144050653250650218) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 855785094202769428) (lf 8121147495) (lf 8121147495))) (node (node (lf 85771907383428) (lf 15301640203) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015642841255) (lf 8265042159511796252716) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287332377) (lf 134704671424600) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227913) (lf 7674728322658879438870) (lf 3227913) (lf 3227913))) (node (node (lf 990878240020267148) (lf 136347495235608) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 140200551866527) (lf 136353669906516) (lf 140200551866527) (lf 140200551866527)) (node (lf 123709823844560) (lf 891803990382395400) (lf 123709823844560) (lf 123709823844560)) (node (lf 3506487) (lf 891813892295540772) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483134469) (lf 3424627) (lf 8781623061066245931070) (lf 2483134469)) (node (lf 22542605918217) (lf 864776896133988380) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166948361) (lf 8265096218100487585864) (lf 48933166948361) (lf 48933166948361)) (node (lf 13503584176538449985582) (lf 909828289194442764) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1433739) (lf 1008892087766876188) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 1026930672914726952) (lf 12819226795) (lf 12819226795)) (node (lf 5839151123) (lf 16442441736) (lf 5839151123) (lf 5839151123)) (node (lf 2039929) (lf 8781623037976501747732) (lf 2039929) (lf 2039929))) (node (node (lf 819742003734659206) (lf 100064618528822) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261814) (lf 9150620983040286703660) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354476007636) (lf 101164465094664) (lf 136354476007636) (lf 136354476007636)) (node (lf 3277077) (lf 6272640667264605274138) (lf 3277077) (lf 3277077))) (node (node (lf 10671579287) (lf 16643981336) (lf 10671579287) (lf 10671579287)) (node (lf 106115691421873) (lf 139653278580836) (lf 106115691421873) (lf 106115691421873)) (node (lf 13134604253569890156580) (lf 130854232637448) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3522881) (lf 855785095410728998) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1237127) (lf 3473789) (lf 1237127) (lf 1237127)) (node (lf 837764100167843978) (lf 1008892084881113116) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 972891882211819716) (lf 1035937872572366920) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1712305) (lf 675621314274443284) (lf 1712305) (lf 1712305))) (node (node (lf 3288604689) (lf 126453166161960) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 1117015860944044072) (lf 11879702701) (lf 11879702701)) (node (lf 121510599237781) (lf 1103472078725873686) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007277) (lf 82469680578582) (lf 2007277) (lf 2007277))) (node (node (lf 10330573011789929414664) (lf 109960491778120) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 855787295844221098) (lf 105565599039546) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 761941) (lf 693636807732150280) (lf 761941) (lf 761941)) (node (lf 3522845) (lf 891806189405683744) (lf 3522845) (lf 3522845))) (node (node (lf 2885984291) (lf 1035937872303685656) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 9150539923744552026166) (lf 15235326147) (lf 15235326147)) (node (lf 13208400238163494748198) (lf 5534689831825006821388) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3342667) (lf 7305703380186586021930) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 155659) (lf 3342687) (lf 972874282844225584) (lf 155659)) (node (lf 10773348923200854310916) (lf 819740897712603164) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026930679425286276) (lf 9371954898024021098554) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2040037) (lf 7674521151578461880332) (lf 2040037) (lf 2040037))) (node (node (lf 1663115) (lf 94567328481304) (lf 1663115) (lf 1663115)) (node (lf 103915728511141) (lf 1035922479140667432) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465223) (lf 1144037459110920278) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 7674584206371291693076) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 13422878792) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578662) (lf 837764094462738476) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287348821) (lf 1103478676869480486) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195139) (lf 7969786155846221561878) (lf 3195139) (lf 3195139))) (node (node (lf 51129505521685) (lf 10469212184) (lf 51129505521685) (lf 51129505521685)) (node (lf 69823216705591) (lf 13422477384) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018337) (lf 108856349032456) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260715) (lf 6272640672762163413028) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335435) (lf 3359083) (lf 1071965575314260038) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 123155772080156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035937878814244998) (lf 1144019866924793920) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 893035) (lf 7305658327697637818380) (lf 893035) (lf 893035))) (node (node (lf 385035) (lf 136348502523928) (lf 385035) (lf 385035)) (node (lf 7449485359) (lf 837769590141796392) (lf 7449485359) (lf 7449485359)) (node (lf 6510223433) (lf 16441933832) (lf 6510223433) (lf 6510223433)) (node (lf 8523800663) (lf 972878684514615316) (lf 8523800663) (lf 8523800663))) (node (node (lf 954848892909928580) (lf 868359) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135801968320663) (lf 8412670155297269645356) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769417) (lf 1103496271203270726) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195149) (lf 7674737329858134196246) (lf 3195149) (lf 3195149))) (node (node (lf 990895282651824268) (lf 1035922479140667416) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 9371810785588751548590) (lf 15435874390) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 7181492323) (lf 891806189405683720) (lf 7181492323) (lf 7181492323)) (node (lf 3440955) (lf 101166076379172) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630814725) (lf 3408249) (lf 8781541999571487998020) (lf 4630814725)) (node (lf 1333091880732508168) (lf 9150449837458353291292) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 12101460473106039095304) (lf 9150539933640156676168) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16040911023) (lf 7305793435686459179020) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695879) (lf 1105960) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 1008922871206674472) (lf 16040583343) (lf 16040583343)) (node (lf 1728707) (lf 76973665943564) (lf 1728707) (lf 1728707)) (node (lf 206716307144792) (lf 828747003898052630) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 819742003734659206) (lf 1144014369970962486) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 32439015923739) (lf 9372062976718496792620) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832787659) (lf 81366008102920) (lf 14832787659) (lf 14832787659)) (node (lf 3293463) (lf 7453250302382673575962) (lf 3293463) (lf 3293463))) (node (node (lf 35736342749209) (lf 954863182198259736) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115624304824) (lf 16643981418) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369789605) (lf 936856480001851400) (lf 15369789605) (lf 15369789605)) (node (lf 3211591) (lf 936849888703545382) (lf 3211591) (lf 3211591)))) (node (node (node (lf 22541666230281) (lf 3383707) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941055131661) (lf 8412724189696705167388) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198019) (lf 9372062992111659581512) (lf 13893198019) (lf 13893198019)) (node (lf 974947) (lf 7305604288900155785236) (lf 974947) (lf 974947))) (node (node (lf 14026940557) (lf 11543085067) (lf 14026940557) (lf 14026940557)) (node (lf 11879686289) (lf 136347495776296) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406036) (lf 1103500666028621846) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1941693) (lf 828752501456273430) (lf 1941693) (lf 1941693))) (node (node (lf 85231410240267290920763402) (lf 1008922874092453972) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855786745484361882) (lf 123157785346106) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810645) (lf 792716001010696200) (lf 1810645) (lf 1810645)) (node (lf 3277089) (lf 107764488110112) (lf 3277089) (lf 3277089))) (node (node (lf 6644129827) (lf 1008922871206674456) (lf 6644129827) (lf 6644129827)) (node (lf 14161633475) (lf 1116992771199778870) (lf 14161633475) (lf 14161633475)) (node (lf 15504007335) (lf 6124985642184786214924) (lf 15504007335) (lf 15504007335)) (node (lf 3178833) (lf 7969849217236121141290) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548883) (lf 3490145) (lf 936853188446388286) (lf 548883)) (node (lf 125355869642914) (lf 1116978477548240924) (lf 125355869642914) (lf 125355869642914)) (node (lf 1630279) (lf 1116994970223198266) (lf 1630279) (lf 1630279)) (node (lf 136354878750920) (lf 7010456379322219577356) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 86321394720901) (lf 105562176487448) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915460010125) (lf 12214255656) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989323) (lf 1144040757645852758) (lf 6375989323) (lf 6375989323)) (node (lf 991349) (lf 7231871355800711905300) (lf 991349) (lf 991349))) (node (node (lf 46730922074131) (lf 14227767307) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015777091763) (lf 9371783753541599313964) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287348809) (lf 134701315244070) (lf 53332287348809) (lf 53332287348809)) (node (lf 3318163) (lf 891813891356016662) (lf 3318163) (lf 3318163))) (node (node (lf 10478164980977407000588) (lf 85767678558232) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140200686117051) (lf 13422641224) (lf 140200686117051) (lf 140200686117051)) (node (lf 12986944728738600517664) (lf 765702099425329160) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522861) (lf 828755800930730020) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597603) (lf 3162479) (lf 118759604600920) (lf 1597603)) (node (lf 127005875298467) (lf 136349911810076) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120453701) (lf 9150593972437638709312) (lf 44535120453701) (lf 44535120453701)) (node (lf 892973) (lf 7305676342096147333132) (lf 892973) (lf 892973))) (node (node (lf 647215) (lf 774704907143184412) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 954865381221548072) (lf 4228243495) (lf 4228243495)) (node (lf 15101206729) (lf 134701985955848) (lf 15101206729) (lf 15101206729)) (node (lf 7986667575) (lf 7674728321559367811092) (lf 7986667575) (lf 7986667575))) (node (node (lf 47830433718291) (lf 16644104312) (lf 47830433718291) (lf 47830433718291)) (node (lf 9076626847213796245654) (lf 1144008871808516140) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103971162662587912732344344) (lf 134704670687320) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3211535) (lf 972859989193064470) (lf 3211535) (lf 3211535))) (node (node (lf 4228128799) (lf 12885426200) (lf 4228128799) (lf 4228128799)) (node (lf 9371806279240076607646) (lf 125359358771296) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15369789635) (lf 972874282441244680) (lf 15369789635) (lf 15369789635)) (node (lf 3244351) (lf 7969885242734605287460) (lf 3244351) (lf 3244351)))) (node (node (node (lf 11074183301) (lf 3506553) (lf 972886377472131142) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 8265042150715703230492) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490512069) (lf 109958277021768) (lf 13490512069) (lf 13490512069)) (node (lf 1958125) (lf 8781623033578455236620) (lf 1958125) (lf 1958125))) (node (node (lf 7600842271574581133446) (lf 100059182333963) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416605737) (lf 1144030862041055272) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400632852) (lf 1103464382010146836) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16711884985) (lf 747680004065984534) (lf 16711884985) (lf 16711884985))) (node (node (lf 18143619768329) (lf 1116998269764829248) (lf 18143619768329) (lf 18143619768329)) (node (lf 11585104749883086422042) (lf 116560447045686) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14765670554) (lf 101165002031112) (lf 14765670554) (lf 14765670554)) (node (lf 3195163) (lf 101166075904032) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293661) (lf 1144016568389681176) (lf 53330676293661) (lf 53330676293661)) (node (lf 1597507) (lf 864791189785149494) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 936857579513495560) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342663) (lf 7969849215037097885734) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79790579942186610048679940) (lf 3539327) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11068532859376786292772) (lf 9371954881531346681884) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436432397) (lf 116555346788436) (lf 5436432397) (lf 5436432397)) (node (lf 1007699) (lf 101165002129428) (lf 1007699) (lf 1007699))) (node (node (lf 1543675923) (lf 94567060389932) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 105564659515436) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 134703462531104) (lf 52232775721031) (lf 52232775721031)) (node (lf 69826438225983) (lf 6494001593950499291158) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10671595675) (lf 123154631229526) (lf 10671595675) (lf 10671595675)) (node (lf 12953559213) (lf 136351925076026) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 936831191234035720) (lf 14832803997) (lf 14832803997)) (node (lf 3162407) (lf 12348801056) (lf 3162407) (lf 3162407))) (node (node (lf 15235063971) (lf 1117009263874179096) (lf 15235063971) (lf 15235063971)) (node (lf 4899512387) (lf 8486529194683838267446) (lf 4899512387) (lf 4899512387)) (node (lf 16577781959) (lf 7010429357724455305228) (lf 16577781959) (lf 16577781959)) (node (lf 3342673) (lf 891813893100847152) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138821) (lf 3424613) (lf 909834889216999492) (lf 1138821)) (node (lf 125355869642884) (lf 7822194192156302082076) (lf 125355869642884) (lf 125355869642884)) (node (lf 56630687899719) (lf 900825484362317888) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076604459) (lf 855760899175350284) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 702640716170477700) (lf 116557292929048) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8707655931444491223180) (lf 14227767336) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449862223) (lf 1117018059967381604) (lf 7449862223) (lf 7449862223)) (node (lf 2007269) (lf 828759098391920660) (lf 2007269) (lf 2007269))) (node (node (lf 83418980732527781374738436) (lf 15033491552) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015777091735) (lf 864785693569187884) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106505241) (lf 1103500667773452336) (lf 48934106505241) (lf 48934106505241)) (node (lf 3547567) (lf 1071957876451164182) (lf 3547567) (lf 3547567))) (node (node (lf 121506572230797) (lf 327704) (lf 121506572230797) (lf 121506572230797)) (node (lf 140200686117039) (lf 123159530176596) (lf 140200686117039) (lf 140200686117039)) (node (lf 123709823844560) (lf 972867685371379720) (lf 123709823844560) (lf 123709823844560)) (node (lf 3309873) (lf 7305703376888051138596) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409359877) (lf 3342703) (lf 7674737351848366751806) (lf 1409359877)) (node (lf 1035927981061849222) (lf 7379535384781250838556) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453641) (lf 9371981922920320254016) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 7305703363693911605260) (lf 1957999) (lf 1957999))) (node (node (lf 1302673) (lf 954848892238331932) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 1026926274868150312) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 108859503460360) (lf 1728595) (lf 1728595)) (node (lf 17114783975) (lf 7969885233938512265236) (lf 17114783975) (lf 17114783975))) (node (node (lf 84023517438318590189256710) (lf 17046683659) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12886417590) (lf 9371954890327439704108) (lf 12886417590) (lf 12886417590)) (node (lf 136903762026697) (lf 693631310173929480) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326223) (lf 855768595756744730) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 15033171992) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028256) (lf 139653010145376) (lf 175926223028256) (lf 175926223028256)) (node (lf 1035953273856082082) (lf 111063023042568) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408193) (lf 7969759143044550311974) (lf 3408193) (lf 3408193)))) (node (node (node (lf 73735) (lf 3375485) (lf 8781623070961850581072) (lf 73735)) (node (lf 102815948431523) (lf 8412670146501176623132) (lf 102815948431523) (lf 102815948431523)) (node (lf 119311039013061) (lf 1008916274808094792) (lf 119311039013061) (lf 119311039013061)) (node (lf 1958065) (lf 7231799298206673846292) (lf 1958065) (lf 1958065))) (node (node (lf 3288473613) (lf 9060401192) (lf 3288473613) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 136347495612456) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311307530389) (lf 1103490770289606676) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007675) (lf 882787994900365334) (lf 1007675) (lf 1007675))) (node (node (lf 48930482233365) (lf 109960491614280) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015911276715) (lf 126456051843126) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810525) (lf 936830091722391560) (lf 1810525) (lf 1810525)) (node (lf 3391773) (lf 101166210138144) (lf 3391773) (lf 3391773))) (node (node (lf 87046200935750735069642768) (lf 954873077803057176) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 97322144410151951708749891) (lf 9150485880549023481910) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 61029808136231) (lf 972891874627551240) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490121) (lf 7969885243834116915238) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1138699) (lf 102263909990407) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 1116978477548781596) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436383245) (lf 1008922871877861460) (lf 5436383245) (lf 5436383245)) (node (lf 111830139851395718072385586) (lf 936830091722489876) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812127763) (lf 1008900883859898412) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 123156845821996) (lf 12550824099) (lf 12550824099)) (node (lf 52232641470487) (lf 1103478676735262756) (lf 52232641470487) (lf 52232641470487)) (node (lf 14093884496544365527102) (lf 7674593214670058078230) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12550660251) (lf 1035951068658057312) (lf 12550660251) (lf 12550660251)) (node (lf 1564735) (lf 12885606464) (lf 1564735) (lf 1564735)) (node (lf 12913153249393488019486) (lf 765696601867108360) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3309863) (lf 891820483057057824) (lf 3309863) (lf 3309863))) (node (node (lf 12013887651) (lf 136347495612440) (lf 12013887651) (lf 12013887651)) (node (lf 6778691653) (lf 8412616119798322495546) (lf 6778691653) (lf 6778691653)) (node (lf 135805726941383) (lf 7674512144379207122956) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473749) (lf 7969849220534656024624) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 155653) (lf 3277145) (lf 7969885249331675054128) (lf 155653)) (node (lf 55528357437477) (lf 1144040757645852696) (lf 55528357437477) (lf 55528357437477)) (node (lf 125908377182341) (lf 8486511182484352008250) (lf 125908377182341) (lf 125908377182341)) (node (lf 2040039) (lf 828744804203675660) (lf 2040039) (lf 2040039))) (node (node (lf 1155211) (lf 2684551179) (lf 1155211) (lf 1155211)) (node (lf 95119232770189) (lf 94563771711528) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124504285802430476) (lf 1026943867054456918) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 2023651) (lf 828752501322055700) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 12482723851) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 139649520484396) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151174) (lf 1103496268921569316) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114710206) (lf 7231916392896497319958) (lf 17114710206) (lf 17114710206))) (node (node (lf 18143888236557) (lf 1117019160485757030) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956087) (lf 136352327729216) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690051161) (lf 12348293128) (lf 53332690051161) (lf 53332690051161)) (node (lf 3162411) (lf 972891874627551264) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335431) (lf 3408231) (lf 936857586492899398) (lf 1335431)) (node (lf 30239724199971) (lf 109961632350236) (lf 30239724199971) (lf 30239724199971)) (node (lf 98531217821735768159698950) (lf 1035933474257289280) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 109412288167125515646877738) (lf 7969732107153134878732) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 385041) (lf 125353386082328) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 868392) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 134700106678280) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 882806691967041556) (lf 8121147479) (lf 8121147479))) (node (node (lf 954848892909928580) (lf 15301959780) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 100617327796375) (lf 900814490588217388) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865737) (lf 1103500668712976446) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260681) (lf 7969876227838769135638) (lf 3260681) (lf 3260681))) (node (node (lf 990895282651873428) (lf 11543085080) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 140200551833775) (lf 139652204838996) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859683) (lf 936839987327189000) (lf 1859683) (lf 1859683)) (node (lf 3522871) (lf 909828290805055524) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630618117) (lf 3473779) (lf 7674737355146901635140) (lf 4630618117)) (node (lf 26940786663433) (lf 8265006121918684200988) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933703852041) (lf 8412670170690432434248) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503584176538181550126) (lf 936849886958714892) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695883) (lf 85769020735499) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 109958276907048) (lf 16040452267) (lf 16040452267)) (node (lf 1745107) (lf 666609718516678668) (lf 1745107) (lf 1745107)) (node (lf 1693419988264583256) (lf 693636808134836246) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 86871553228934) (lf 1008906381149601846) (lf 86871553228934) (lf 86871553228934)) (node (lf 16644571321) (lf 9371981911925203976236) (lf 16644571321) (lf 16644571321)) (node (lf 136354006204616) (lf 891789696731021320) (lf 136354006204616) (lf 136354006204616)) (node (lf 3162391) (lf 828753601236353050) (lf 3162391) (lf 3162391))) (node (node (lf 12819095707) (lf 17046683672) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389105) (lf 15435907174) (lf 106115691389105) (lf 106115691389105)) (node (lf 107598678076771388835266596) (lf 891817184522125320) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3547567) (lf 882806693175001126) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3506557) (lf 1368199) (lf 1368199)) (node (lf 837765199679471754) (lf 1026906483659030556) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1663051) (lf 9371981927318366765128) (lf 1663051) (lf 1663051)) (node (lf 130857723101360) (lf 6125012668180596998164) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 5436088337) (lf 9329000488) (lf 5436088337) (lf 5436088337)) (node (lf 12953460911) (lf 1144039658134208552) (lf 12953460911) (lf 12953460911)) (node (lf 119311307415701) (lf 134702523662358) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007261) (lf 6125057705276382412822) (lf 2007261) (lf 2007261))) (node (node (lf 10330573015638421454856) (lf 1144024265575612488) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 855787295844221082) (lf 109963645616186) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6241820701) (lf 82465519747080) (lf 6241820701) (lf 6241820701)) (node (lf 3178785) (lf 101166881308704) (lf 3178785) (lf 3178785))) (node (node (lf 2886000675) (lf 1117002666804314136) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 9371900852629469298742) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012120989734) (lf 5682263784414951669772) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3440973) (lf 7969786166841337839658) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 286731) (lf 3375457) (lf 8781623053369664536624) (lf 286731)) (node (lf 125905692565667) (lf 864776894657396764) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670170696942895236) (lf 1026922976736215098) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876169) (lf 7969669056758351577100) (lf 1876169) (lf 1876169))) (node (node (lf 1155085) (lf 1105944) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 94565113888808) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 1035953265466703958) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 7969732111551181389844) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 13422362635) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578646) (lf 8264979109117012951084) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106603593) (lf 134702523793446) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227907) (lf 792716004097916950) (lf 3227907) (lf 3227907))) (node (node (lf 51129505521677) (lf 819740897712504856) (lf 51129505521677) (lf 51129505521677)) (node (lf 96111964126363120197550110) (lf 123158724870216) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332689952801) (lf 114354578259976) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326251) (lf 828753601907441700) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597579) (lf 3391851) (lf 936859785516154954) (lf 1597579)) (node (lf 88859811120685952419553286) (lf 125354795368476) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1035941177416278150) (lf 8412724209487914467392) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315742765) (lf 7453232280287582666764) (lf 7315742765) (lf 7315742765))) (node (node (lf 385031) (lf 139647037456408) (lf 385031) (lf 385031)) (node (lf 3154468903) (lf 864791188308672552) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632502259728) (lf 134701180551176) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800631) (lf 101165002637332) (lf 8523800631) (lf 8523800631))) (node (node (lf 116558702747780) (lf 1106026) (lf 116558702747780) (lf 116558702747780)) (node (lf 7010591510958326464662) (lf 954857686116761644) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287234073) (lf 1103500669249847366) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244301) (lf 7969885235038023893014) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 1144008871808172056) (lf 1302559) (lf 1302559)) (node (lf 9371810785588751548574) (lf 868438) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6913024067) (lf 101166881308680) (lf 6913024067) (lf 6913024067)) (node (lf 3473723) (lf 1071957877390688292) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000375941) (lf 3424633) (lf 7969930296323065118788) (lf 10000375941)) (node (lf 1333091880732491784) (lf 9371810766343270563868) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 12101460473106039078920) (lf 1008916274136924232) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 17114718415) (lf 7674728317161321299980) (lf 17114718415) (lf 17114718415))) (node (node (lf 1433759) (lf 327691) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 1026937269984591912) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 891789699885613068) (lf 1728659) (lf 1728659)) (node (lf 16712130777) (lf 7674539171474529533974) (lf 16712130777) (lf 16712130777))) (node (node (lf 18143619768341) (lf 1026922978950807610) (lf 18143619768341) (lf 18143619768341)) (node (lf 11585104751532957909034) (lf 102266795671606) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14832722075) (lf 738671705165299720) (lf 14832722075) (lf 14832722075)) (node (lf 3326231) (lf 7674737332057157451802) (lf 3326231) (lf 3326231))) (node (node (lf 35736342732825) (lf 1144014369366392856) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115624304816) (lf 17046683754) (lf 106115624304816) (lf 106115624304816)) (node (lf 15906676933) (lf 972885277557686280) (lf 15906676933) (lf 15906676933)) (node (lf 3227975) (lf 972878685722574886) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40133852274697) (lf 3408255) (lf 40133852274697) (lf 40133852274697)) (node (lf 24741897609229) (lf 8486511165991677591580) (lf 24741897609229) (lf 24741897609229)) (node (lf 113263322349706) (lf 1008922871206690900) (lf 113263322349706) (lf 113263322349706)) (node (lf 974931) (lf 7969687075554907602964) (lf 974931) (lf 974931))) (node (node (lf 14027202705) (lf 11543863340) (lf 14027202705) (lf 14027202705)) (node (lf 12953460881) (lf 139646433312808) (lf 12953460881) (lf 12953460881)) (node (lf 9002984002601856041108) (lf 134701180551200) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1810621) (lf 7674584207470803320854) (lf 1810621) (lf 1810621))) (node (node (lf 10404098780955983101962) (lf 116555346771979) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953559227) (lf 125356808634426) (lf 12953559227) (lf 12953559227)) (node (lf 1810589) (lf 101165136265224) (lf 1810589) (lf 1810589)) (node (lf 3326241) (lf 108863999754272) (lf 3326241) (lf 3326241))) (node (node (lf 11208532131) (lf 1026937269984591896) (lf 11208532131) (lf 11208532131)) (node (lf 15235375299) (lf 1144014369366655030) (lf 15235375299) (lf 15235375299)) (node (lf 16577847527) (lf 6272559594774731063308) (lf 16577847527) (lf 16577847527)) (node (lf 3244369) (lf 7674737340853250474026) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548899) (lf 3514795) (lf 972881985465417790) (lf 548899)) (node (lf 1026915284114751620) (lf 1144000075715117084) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 47833655337027) (lf 1144016568390074426) (lf 47833655337027) (lf 47833655337027)) (node (lf 61030211084363) (lf 7305604284502109274124) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 95118293082253) (lf 109960223064088) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739076749) (lf 12482723880) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731147) (lf 9150621011627589025888) (lf 7449731147) (lf 7449731147)) (node (lf 958565) (lf 7305658332095684329492) (lf 958565) (lf 958565))) (node (node (lf 46731190542357) (lf 14228217940) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957927) (lf 8265006130714777223212) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769431) (lf 1103489672657010736) (lf 66526963769431) (lf 66526963769431)) (node (lf 3350935) (lf 936849887629803542) (lf 3350935) (lf 3350935))) (node (node (lf 86322065875085) (lf 1035913683047514136) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691372719) (lf 136352864600136) (lf 106115691372719) (lf 106115691372719)) (node (lf 12986944728738332016672) (lf 101166075904008) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3178801) (lf 7305676355290286866468) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7158066364012550996100) (lf 3244399) (lf 1071975470918910040) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 139648446742556) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964805) (lf 9371954901322555981888) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941733) (lf 7453250294686092181516) (lf 1941733) (lf 1941733))) (node (node (lf 81605370723245044590002182) (lf 10470088732) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 102260353220648) (lf 7449468967) (lf 7449468967)) (node (lf 14027399313) (lf 16443179016) (lf 14027399313) (lf 14027399313)) (node (lf 17114800375) (lf 7969876226739257507860) (lf 17114800375) (lf 17114800375))) (node (node (lf 30238650343447) (lf 16643981323) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 8412724198492798189612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103972048137830297584074776) (lf 1103512765085892696) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3244303) (lf 747682203089240090) (lf 3244303) (lf 3244303))) (node (node (lf 6375612447) (lf 13422362648) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 126458870415456) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 104465953177608) (lf 15369789603) (lf 15369789603)) (node (lf 3309887) (lf 7969930278730879074340) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221666949) (lf 3539321) (lf 8781623065464292442182) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 9150485866255372320796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311039013063) (lf 1117002666804428872) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040960209) (lf 675621310113693716) (lf 16040960209) (lf 16040960209))) (node (node (lf 1187857) (lf 102263909990440) (lf 1187857) (lf 1187857)) (node (lf 26941055115281) (lf 125351037157416) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762974726246480931749908) (lf 1103472078591655956) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1121531563521802424) (lf 792716001010778134) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 48930482233367) (lf 1144019867529101376) (lf 48930482233367) (lf 48930482233367)) (node (lf 105016045559979) (lf 12214517814) (lf 105016045559979) (lf 105016045559979)) (node (lf 14765605018) (lf 855765297221763080) (lf 14765605018) (lf 14765605018)) (node (lf 3244315) (lf 891802890870751264) (lf 3244315) (lf 3244315))) (node (node (lf 35736342700049) (lf 1035933474257109016) (lf 35736342700049) (lf 35736342700049)) (node (lf 4765294659) (lf 7822320307239519846454) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 972886377069330440) (lf 1892455) (lf 1892455)) (node (lf 3408201) (lf 7305793449980110340134) (lf 3408201) (lf 3408201)))) (node (node (node (lf 79791760533807327459983364) (lf 9059893259) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11068532859376786292748) (lf 1026906484061798428) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6241738821) (lf 1117009263874195540) (lf 6241738821) (lf 6241738821)) (node (lf 811091) (lf 855765297221861396) (lf 811091) (lf 811091))) (node (node (lf 1812111379) (lf 94567328825388) (lf 1812111379) (lf 1812111379)) (node (lf 12550856883) (lf 109962706092076) (lf 12550856883) (lf 12550856883)) (node (lf 52232775720983) (lf 134704670638112) (lf 52232775720983) (lf 52232775720983)) (node (lf 14093884496544902529118) (lf 828753600967917590) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 102814874558611) (lf 126452897726550) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953559197) (lf 139650460008506) (lf 12953559197) (lf 12953559197)) (node (lf 53332690001999) (lf 972859988789870600) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211559) (lf 130854232637472) (lf 3211559) (lf 3211559))) (node (node (lf 11476983971) (lf 123151745466392) (lf 11476983971) (lf 11476983971)) (node (lf 5704851525) (lf 864793388808405050) (lf 5704851525) (lf 5704851525)) (node (lf 16577781927) (lf 7231790286609372577804) (lf 16577781927) (lf 16577781927)) (node (lf 3375445) (lf 972878686393663536) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 936856486981271620) (lf 1204357)) (node (lf 1368103) (lf 9371720694350722990108) (lf 1368103) (lf 1368103)) (node (lf 56630687883331) (lf 8265042170506912530496) (lf 56630687883331) (lf 56630687883331)) (node (lf 58830516477995) (lf 891789696731185164) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 774698310208405636) (lf 116557561364504) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488486540) (lf 704552) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448523) (lf 1144039658134257764) (lf 14027448523) (lf 14027448523)) (node (lf 2007253) (lf 7231916391796985692180) (lf 2007253) (lf 2007253))) (node (node (lf 10182981044251920580612) (lf 15033171979) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135802505339063) (lf 9371810775139363586092) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426882073) (lf 134701986332720) (lf 66526426882073) (lf 66526426882073)) (node (lf 3383707) (lf 7969849206241004863510) (lf 3383707) (lf 3383707))) (node (node (lf 103914386137229) (lf 105557411561496) (lf 103914386137229) (lf 103914386137229)) (node (lf 140200686117023) (lf 125358553464916) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101296856) (lf 792724797103849480) (lf 15101296856) (lf 15101296856)) (node (lf 3359031) (lf 7969786163542802956324) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 7969885257028256448574) (lf 2483101701)) (node (lf 1035927981531652230) (lf 8412553052910864777244) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166964745) (lf 1144019866924957760) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438324327) (lf 7969786150348663422988) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433745) (lf 85767678558219) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 1116998268757737512) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 134703462531080) (lf 5839167571) (lf 5839167571)) (node (lf 17114783927) (lf 891794096388620308) (lf 17114783927) (lf 17114783927))) (node (node (lf 84023517546408279848181766) (lf 837769595577647158) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 136352328261814) (lf 1026915280154820652) (lf 136352328261814) (lf 136352328261814)) (node (lf 136904298930377) (lf 76967961526280) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178773) (lf 891797393312579610) (lf 3178773) (lf 3178773))) (node (node (lf 4228112407) (lf 15301640216) (lf 4228112407) (lf 4228112407)) (node (lf 1441187619047604256) (lf 126459138850916) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1876069) (lf 114361557975048) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 828759099599880230) (lf 3440961) (lf 3440961)))) (node (node (node (lf 188423) (lf 3391869) (lf 188423) (lf 188423)) (node (lf 6862972516324592599178) (lf 954848890023739420) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027399365) (lf 9150593976835685220424) (lf 14027399365) (lf 14027399365)) (node (lf 1941713) (lf 7305586274501646270484) (lf 1941713) (lf 1941713))) (node (node (lf 2214731785) (lf 123154362794024) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 139646433148968) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510330785989) (lf 1103500665894404116) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007725) (lf 891795194289324054) (lf 1007725) (lf 1007725))) (node (node (lf 48929945329673) (lf 1008916276754251848) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015911276699) (lf 12214681654) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321749) (lf 972858889278226440) (lf 6510321749) (lf 6510321749)) (node (lf 3440925) (lf 891803990382395424) (lf 3440925) (lf 3440925))) (node (node (lf 87046201075363972919787536) (lf 109956934729752) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13356277955) (lf 8265096208204882935862) (lf 13356277955) (lf 13356277955)) (node (lf 65427854647335) (lf 114355518177288) (lf 65427854647335) (lf 65427854647335)) (node (lf 3162443) (lf 7969930279830390702118) (lf 3162443) (lf 3162443)))) (node (node (node (lf 106507) (lf 9060401163) (lf 106507) (lf 106507)) (node (lf 103915728511147) (lf 9372062967922403770396) (lf 103915728511147) (lf 103915728511147)) (node (lf 6241787917) (lf 9150593983432754987092) (lf 6241787917) (lf 6241787917)) (node (lf 2023669) (lf 972858889278324756) (lf 2023669) (lf 2023669))) (node (node (lf 10134659219) (lf 94567328989228) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 125355869110316) (lf 12550824083) (lf 12550824083)) (node (lf 47834326425623) (lf 134702523777060) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310388927) (lf 7969741119849947774998) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12550627475) (lf 123152416636939) (lf 12550627475) (lf 12550627475)) (node (lf 35738356244535) (lf 123158187999296) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913288357932668928030) (lf 891797393312530440) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3326247) (lf 107758448312352) (lf 3326247) (lf 3326247))) (node (node (lf 15235113123) (lf 139646433148952) (lf 15235113123) (lf 15235113123)) (node (lf 117111478853827) (lf 900822187169611834) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407143297191) (lf 7969660049559096819724) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490133) (lf 7305793455477668479024) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 7969903263730184568880) (lf 286725)) (node (lf 10773096719422698307588) (lf 774704900767809564) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1026937276696404162) (lf 1008908578226700346) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1892553) (lf 7231799293808627335180) (lf 1892553) (lf 1892553))) (node (node (lf 1269899) (lf 94567060045848) (lf 1269899) (lf 1269899)) (node (lf 103915460059277) (lf 1008900880973791272) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 123152416637014) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 7231862348601457147924) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 12886007872) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 9371765739143089799212) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 1103500666968145956) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162371) (lf 7305703369191469744150) (lf 3162371) (lf 3162371))) (node (node (lf 15944730714125) (lf 1144050653854679160) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956079) (lf 139650862661696) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332690051105) (lf 104457765650440) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195179) (lf 118753564753952) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597575) (lf 3424615) (lf 972886383511928902) (lf 1597575)) (node (lf 56628540203047) (lf 116558702215196) (lf 56628540203047) (lf 56628540203047)) (node (lf 927851487757353094) (lf 105560230510656) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1941613) (lf 8781388846397831544844) (lf 1941613) (lf 1941613))) (node (node (lf 647185) (lf 126452897726488) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 16643981352) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 134700240912392) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 891813891221798932) (lf 8121147447) (lf 8121147447))) (node (node (lf 116558702747794) (lf 15436144742) (lf 116558702747794) (lf 116558702747794)) (node (lf 105015642742935) (lf 9371846803936382615596) (lf 105015642742935) (lf 105015642742935)) (node (lf 48933972287513) (lf 1103490773510832196) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293449) (lf 882787996645490710) (lf 3293449) (lf 3293449))) (node (node (lf 990895282651873420) (lf 954857684640038936) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 140200551833759) (lf 15033172054) (lf 140200551833759) (lf 140200551833759)) (node (lf 6913040483) (lf 972868784883023880) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 936849888569327652) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 7969885260326791331908) (lf 2483200005)) (node (lf 26940786647049) (lf 8486367050803601473564) (lf 26940786647049) (lf 26940786647049)) (node (lf 12101460473106039095364) (lf 8486457146985404858440) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 17114718439) (lf 7305766414088694906892) (lf 17114718439) (lf 17114718439))) (node (node (lf 1302663) (lf 1116978478555529244) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 1117002666804314152) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 1103463281961631756) (lf 14295916739) (lf 14295916739)) (node (lf 206716307161204) (lf 6125012669280108625942) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 100065692762246) (lf 100064887128118) (lf 100065692762246) (lf 100065692762246)) (node (lf 1531963) (lf 1116987273641803820) (lf 1531963) (lf 1531963)) (node (lf 136354476007624) (lf 675621309442588680) (lf 136354476007624) (lf 136354476007624)) (node (lf 3227927) (lf 6494019610548032061466) (lf 3227927) (lf 3227927))) (node (node (lf 12819095703) (lf 837769590141796376) (lf 12819095703) (lf 12819095703)) (node (lf 106115557171377) (lf 136354877866086) (lf 106115557171377) (lf 106115557171377)) (node (lf 13134604257418382180388) (lf 936853181466918920) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3457347) (lf 891813892429758502) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1630343) (lf 3539325) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 1116978477548617756) (lf 1417261) (lf 1417261)) (node (lf 58829174300739) (lf 1117002666804592712) (lf 58829174300739) (lf 58829174300739)) (node (lf 958563) (lf 828747003763834900) (lf 958563) (lf 958563))) (node (node (lf 5436219409) (lf 136348502523944) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766673) (lf 1117019159478976552) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510330671253) (lf 1103489670912180246) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007229) (lf 6272631657866327261206) (lf 2007229) (lf 2007229))) (node (node (lf 10330573015638421438472) (lf 116557292945492) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 855787295844155546) (lf 116560715481146) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 761885) (lf 738672804676943880) (lf 761885) (lf 761885)) (node (lf 3211553) (lf 891809487940616224) (lf 3211553) (lf 3211553))) (node (node (lf 3422871587) (lf 1144024264971190296) (lf 3422871587) (lf 3422871587)) (node (lf 14161600707) (lf 1008906378532274230) (lf 14161600707) (lf 14161600707)) (node (lf 16040911075) (lf 666609712812425228) (lf 16040911075) (lf 16040911075)) (node (lf 3457357) (lf 882806693443436586) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548875) (lf 3408225) (lf 882809992917844030) (lf 548875)) (node (lf 125905692565637) (lf 900805692213231644) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026937276495052932) (lf 9371972912422530613306) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16711983305) (lf 6272586616372495335436) (lf 16711983305) (lf 16711983305))) (node (node (lf 3020136461) (lf 1138712) (lf 3020136461) (lf 3020136461)) (node (lf 103915728511117) (lf 1116987273641295912) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449747535) (lf 1144039658134208598) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 6494001592850987663380) (lf 1728691) (lf 1728691))) (node (node (lf 7748434236364146507923) (lf 14227767303) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512780695877238806) (lf 8486340038001930223660) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882133) (lf 1103490771497566246) (lf 66526426882133) (lf 66526426882133)) (node (lf 3252619) (lf 855785094336987158) (lf 3252619) (lf 3252619))) (node (node (lf 10478164982626875818004) (lf 900805692213133336) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115691405495) (lf 125357748158536) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332287299617) (lf 118753161641992) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391789) (lf 7305658340891777351716) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335443) (lf 3441003) (lf 972891881070067792) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 126454307012636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035941177349128326) (lf 8486511185782886891584) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 893029) (lf 828755799320117260) (lf 893029) (lf 893029))) (node (node (lf 385055) (lf 85770966990876) (lf 385055) (lf 385055)) (node (lf 4228243499) (lf 1035927976698888232) (lf 4228243499) (lf 4228243499)) (node (lf 14027448521) (lf 134701314785288) (lf 14027448521) (lf 14027448521)) (node (lf 7986798679) (lf 7305766418486741418004) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 868363) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 1035922479141011500) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769369) (lf 134703462727750) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293453) (lf 891795195900248086) (lf 3293453) (lf 3293453))) (node (node (lf 2214846491) (lf 12214255640) (lf 2214846491) (lf 2214846491)) (node (lf 9371810785588751483038) (lf 16643981398) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7181459523) (lf 891809487940616200) (lf 7181459523) (lf 7181459523)) (node (lf 3506491) (lf 7305766427282834440228) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 972885277960503364) (lf 11074117765)) (node (lf 1400875) (lf 7822320292945868685340) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 1026930672914841672) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114718383) (lf 7674737324360576057356) (lf 17114718383) (lf 17114718383))) (node (node (lf 1695903) (lf 1138728) (lf 1695903) (lf 1695903)) (node (lf 35737416622125) (lf 1035944469373550632) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 1103490769752735756) (lf 1744981) (lf 1744981)) (node (lf 16712130745) (lf 693636812295585814) (lf 16712130745) (lf 16712130745))) (node (node (lf 13745439023113) (lf 1035930178205564986) (lf 13745439023113) (lf 13745439023113)) (node (lf 11585104751532957909018) (lf 105565330604086) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14161633435) (lf 747678904554258440) (lf 14161633435) (lf 14161633435)) (node (lf 3490073) (lf 747687700647411744) (lf 3490073) (lf 3490073))) (node (node (lf 53328528777241) (lf 864793387331960856) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115624272048) (lf 139654620758136) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906676901) (lf 107758448312328) (lf 15906676901) (lf 15906676901)) (node (lf 3260743) (lf 101166210596902) (lf 3260743) (lf 3260743)))) (node (node (node (lf 40134926016521) (lf 3441023) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941055082509) (lf 1008892085552283676) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436432453) (lf 1026937269984608340) (lf 5436432453) (lf 5436432453)) (node (lf 974899) (lf 747678904554356756) (lf 974899) (lf 974899))) (node (node (lf 114361021636748) (lf 837764098019508268) (lf 114361021636748) (lf 114361021636748)) (node (lf 864788446912544912) (lf 100067101294636) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003002017000365523092) (lf 16443179040) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134156258083004) (lf 7969732112650693017622) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 10404224882845061103626) (lf 116557561544788) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12685107373) (lf 126456320278586) (lf 12685107373) (lf 12685107373)) (node (lf 15101305045) (lf 882787994900283400) (lf 15101305045) (lf 15101305045)) (node (lf 3195173) (lf 114361557975072) (lf 3195173) (lf 3195173))) (node (node (lf 11476967587) (lf 1035944469373550616) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 8486511180285328752694) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911047) (lf 6493920523659648335884) (lf 16040911047) (lf 16040911047)) (node (lf 3260753) (lf 855785096081817648) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 104465953439806) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 94568469331996) (lf 125355399856260) (lf 125355399856260)) (node (lf 56629748359235) (lf 9372062984415078187066) (lf 56629748359235) (lf 56629748359235)) (node (lf 61030211084331) (lf 7969687071156861091852) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 95118293049477) (lf 109955994812427) (lf 95118293049477) (lf 95118293049477)) (node (lf 6936768500368374268044) (lf 12885426216) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989319) (lf 1144037459111002208) (lf 6375989319) (lf 6375989319)) (node (lf 958549) (lf 7969741118750436147220) (lf 958549) (lf 958549))) (node (node (lf 46730922074117) (lf 1106006) (lf 46730922074117) (lf 46730922074117)) (node (lf 101717107957911) (lf 8412580083304722071596) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348761) (lf 1103490772168654896) (lf 53332287348761) (lf 53332287348761)) (node (lf 3449251) (lf 972878684648833046) (lf 3449251) (lf 3449251))) (node (node (lf 103914386186389) (lf 1116978477548142616) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691372703) (lf 139651399532616) (lf 106115691372703) (lf 106115691372703)) (node (lf 12986944727638820388896) (lf 891802890870751240) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3211569) (lf 7969759141945038684196) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1089541) (lf 3285391) (lf 7305793463174249873470) (lf 1089541)) (node (lf 819750800901554310) (lf 8264961085922410414108) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 40136939708425) (lf 1026926275271098432) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941677) (lf 7969759128750899150860) (lf 1941677) (lf 1941677))) (node (node (lf 1187979) (lf 10469212171) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 105558888153128) (lf 7449600047) (lf 7449600047)) (node (lf 15101206673) (lf 134702925594632) (lf 15101206673) (lf 15101206673)) (node (lf 16712130791) (lf 882786897133862932) (lf 16712130791) (lf 16712130791))) (node (node (lf 47832447000599) (lf 16644137080) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 1008900881645305900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622493385) (lf 666609712007053320) (lf 123709622493385) (lf 123709622493385)) (node (lf 3260687) (lf 765696601867157530) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 14227767320) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 15033253984) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007363) (lf 107764488110088) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 828755801064947750) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 8781623067663315697738) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 9371846795140289593372) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027399367) (lf 1144024264971305032) (lf 14027399367) (lf 14027399367)) (node (lf 16040960177) (lf 6493929535256949604372) (lf 16040960177) (lf 16040960177))) (node (node (lf 1140957193) (lf 105562176487464) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605713) (lf 126450683002920) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726248130400518164) (lf 134702523645972) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1040507) (lf 101165136347158) (lf 1040507) (lf 1040507))) (node (node (lf 48929945346057) (lf 954873081494143048) (lf 48929945346057) (lf 48929945346057)) (node (lf 105016045559963) (lf 123157516910646) (lf 105016045559963) (lf 105016045559963)) (node (lf 120960373571738) (lf 882786895388639240) (lf 120960373571738) (lf 120960373571738)) (node (lf 3277083) (lf 972867685371379744) (lf 3277083) (lf 3277083))) (node (node (lf 53330676293657) (lf 1116998268757737496) (lf 53330676293657) (lf 53330676293657)) (node (lf 6644342851) (lf 8265042165009354391606) (lf 6644342851) (lf 6644342851)) (node (lf 61029808365607) (lf 108857959956488) (lf 61029808365607) (lf 61029808365607)) (node (lf 3424585) (lf 7969876236634862157862) (lf 3424585) (lf 3424585)))) (node (node (node (lf 79791760605864921497911300) (lf 9060024331) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068532857727317475340) (lf 9150611967044938924060) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5033730061) (lf 1144030862041071700) (lf 5033730061) (lf 5033730061)) (node (lf 811059) (lf 882786895388737556) (lf 811059) (lf 811059))) (node (node (lf 3422724115) (lf 1008900883591462956) (lf 3422724115) (lf 3422724115)) (node (lf 12282388643) (lf 116559775957036) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 1103473179177041956) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884496544902529086) (lf 7231871356900223533078) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10537361555) (lf 136348502523990) (lf 10537361555) (lf 10537361555)) (node (lf 12684992669) (lf 109964048269376) (lf 12684992669) (lf 12684992669)) (node (lf 69825498701911) (lf 82469680496648) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227943) (lf 891817184522125344) (lf 3227943) (lf 3227943))) (node (node (lf 12013854883) (lf 125351037157400) (lf 12013854883) (lf 12013854883)) (node (lf 6778593349) (lf 9371810782835944980538) (lf 6778593349) (lf 6778593349)) (node (lf 15503777959) (lf 7305577262904345001996) (lf 15503777959) (lf 15503777959)) (node (lf 3391829) (lf 1071957878195994672) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335429) (lf 3506533) (lf 972885284000301124) (lf 1335429)) (node (lf 30239724216359) (lf 100066027552796) (lf 30239724216359) (lf 30239724216359)) (node (lf 98530627489893313900199942) (lf 9150485886046581620800) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 109412288176133265261609034) (lf 972854491231813644) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 774704907479523466) (lf 9060401176) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8707709974640019669132) (lf 15033172008) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448519) (lf 1144040757645885542) (lf 14027448519) (lf 14027448519)) (node (lf 2023543) (lf 7305703368091958116372) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670547) (lf 15033524320) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107859607) (lf 7822320301741961707564) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332425) (lf 134703463465030) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178761) (lf 855766398881218582) (lf 3178761) (lf 3178761))) (node (node (lf 121506572181645) (lf 5771690008) (lf 121506572181645) (lf 121506572181645)) (node (lf 140200551866551) (lf 126458065109076) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101296848) (lf 101166210138120) (lf 15101296848) (lf 15101296848)) (node (lf 3408183) (lf 855785095276511268) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630585349) (lf 3359091) (lf 7969903271426765963326) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 7379562406379015110684) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 9372062987713613070400) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076833839) (lf 882806691430170636) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695889) (lf 85771235803164) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 954873077803057192) (lf 16040468655) (lf 16040468655)) (node (lf 5704933443) (lf 108859906113544) (lf 5704933443) (lf 5704933443)) (node (lf 16577781943) (lf 8781541973183208931348) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517546408279781031942) (lf 900819990092513334) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136352328261814) (lf 9150611975841031946284) (lf 136352328261814) (lf 136352328261814)) (node (lf 1117015867454554312) (lf 738667307118723080) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195157) (lf 972862187813208090) (lf 3195157) (lf 3195157))) (node (node (lf 6375596055) (lf 15435874328) (lf 6375596055) (lf 6375596055)) (node (lf 175926222913568) (lf 15301689444) (lf 175926222913568) (lf 175926222913568)) (node (lf 13134604257418382426180) (lf 118759604551688) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3473729) (lf 7305703377987562766374) (lf 3473729) (lf 3473729)))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (node (lf 783720904639398026) (lf 9150539909450900865052) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14564270277) (lf 1026930673317609544) (lf 14564270277) (lf 14564270277)) (node (lf 1941681) (lf 7674521155976508391444) (lf 1941681) (lf 1941681))) (node (node (lf 3288473609) (lf 123151745089547) (lf 3288473609) (lf 3288473609)) (node (lf 11215908654132681310224) (lf 1026943867054456872) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 117112149942421) (lf 972858891627593748) (lf 117112149942421) (lf 117112149942421)) (node (lf 893021) (lf 936831191234117654) (lf 893021) (lf 893021))) (node (node (lf 48930482233353) (lf 1008916277022687304) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015911211163) (lf 136351656640566) (lf 105015911211163) (lf 105015911211163)) (node (lf 794717) (lf 81370168852488) (lf 794717) (lf 794717)) (node (lf 3473693) (lf 972868784883023904) (lf 3473693) (lf 3473693))) (node (node (lf 1335331) (lf 1008916274136809496) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 8412670160794827784246) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219142) (lf 118753564753928) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3195211) (lf 8781623047872106397734) (lf 3195211) (lf 3195211)))) (node (node (node (lf 221195) (lf 123154362793995) (lf 221195) (lf 221195)) (node (lf 97318390292621) (lf 11543085096) (lf 97318390292621) (lf 97318390292621)) (node (lf 7315529741) (lf 9150611997831264501844) (lf 7315529741) (lf 7315529741)) (node (lf 2007267) (lf 81370168950804) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 12214919222) (lf 10403094675) (lf 10403094675)) (node (lf 837769598262853778) (lf 126455380754476) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 65427317907527) (lf 101166076616740) (lf 65427317907527) (lf 65427317907527)) (node (lf 17114775790) (lf 747680007824130070) (lf 17114775790) (lf 17114775790))) (node (node (lf 6862900449933387776138) (lf 123154631311456) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356244527) (lf 125357211287616) (lf 35738356244527) (lf 35738356244527)) (node (lf 105785658228184424395685918) (lf 90162369658888) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3375401) (lf 936857579513495584) (lf 3375401) (lf 3375401))) (node (node (lf 8338730055520019054755) (lf 1035951066443415576) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907571876035) (lf 102261695627322) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870067985174806694) (lf 666609716973174796) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359063) (lf 7674728336952530599984) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 7969930285327948841008) (lf 548869)) (node (lf 88255274378863047984037892) (lf 10469310492) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 954873085387358340) (lf 9150593969139103825978) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16711999689) (lf 7305586270103599759372) (lf 16711999689) (lf 16711999689))) (node (node (lf 1400971) (lf 94560952975371) (lf 1400971) (lf 1400971)) (node (lf 130303739125901) (lf 1026915279751708712) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465227) (lf 1117015860944044118) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 7305649324896429572116) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 12885426187) (lf 14161207443) (lf 14161207443)) (node (lf 11437260579116744491030) (lf 7379535393577343860780) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1777753) (lf 134701181026340) (lf 1777753) (lf 1777753)) (node (lf 3187075) (lf 7674638250666331865110) (lf 3187075) (lf 3187075))) (node (node (lf 18143888187405) (lf 85764591550488) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823350956063) (lf 116561655005256) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690018385) (lf 107756703186952) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244331) (lf 1071975465952673824) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1204363) (lf 3457383) (lf 108863999950918) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 10469687324) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486430125394151096454) (lf 1116998268757917760) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742821) (lf 828753600296828940) (lf 7315742821) (lf 7315742821))) (node (node (lf 253963) (lf 9060565016) (lf 253963) (lf 253963)) (node (lf 4228259887) (lf 17046683688) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 134700509380616) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 936849887495585812) (lf 8523800679) (lf 8523800679))) (node (node (lf 116558232961156) (lf 15435874315) (lf 116558232961156) (lf 116558232961156)) (node (lf 135802505322663) (lf 954857684774584364) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426865689) (lf 1103500669115629636) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326217) (lf 8781532967083465801750) (lf 3326217) (lf 3326217))) (node (node (lf 8117414155484147122316) (lf 94563771711512) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7084410014100092207262) (lf 15301640278) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7181475939) (lf 91265773649928) (lf 7181475939) (lf 7181475939)) (node (lf 3391803) (lf 972878685588357156) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3375481) (lf 891820484667686980) (lf 4630683653)) (node (lf 1333088032240467976) (lf 864776897476165660) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 12101460469257547055112) (lf 954873079279550536) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16040911055) (lf 7969849200743446724620) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433735) (lf 94567328481320) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 116554004594728) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 666609718919331852) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583256) (lf 6272586621870053474326) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 100066162565254) (lf 1116992772206690358) (lf 100066162565254) (lf 100066162565254)) (node (lf 34638576050203) (lf 1144008871808679980) (lf 34638576050203) (lf 34638576050203)) (node (lf 1117015867454554312) (lf 693635708220506120) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3277079) (lf 828755800259641370) (lf 3277079) (lf 3277079))) (node (node (lf 18144022470681) (lf 864791188308672536) (lf 18144022470681) (lf 18144022470681)) (node (lf 869299194305118384) (lf 139653412798566) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369789637) (lf 891820483057057800) (lf 15369789637) (lf 15369789637)) (node (lf 3162439) (lf 909828290939273254) (lf 3162439) (lf 3162439)))) (node (node (node (lf 40133852209157) (lf 3359103) (lf 40133852209157) (lf 40133852209157)) (node (lf 26941055131685) (lf 1144000075715493916) (lf 26941055131685) (lf 26941055131685)) (node (lf 12175328513094792527882) (lf 1144024264971468872) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1007735) (lf 7010456383720266088468) (lf 1007735) (lf 1007735))) (node (node (lf 11879456909) (lf 11543830572) (lf 11879456909) (lf 11879456909)) (node (lf 12953460909) (lf 1144040757645852712) (lf 12953460909) (lf 12953460909)) (node (lf 9003002018649834406084) (lf 1103490770423824406) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1941725) (lf 6493992586751244533782) (lf 1941725) (lf 1941725))) (node (node (lf 1269787) (lf 116557561380948) (lf 1269787) (lf 1269787)) (node (lf 846779546229620890) (lf 12482953274) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1843421) (lf 747680004065902600) (lf 1843421) (lf 1843421)) (node (lf 3244321) (lf 104465953177632) (lf 3244321) (lf 3244321))) (node (node (lf 6644097059) (lf 116554004594712) (lf 6644097059) (lf 6644097059)) (node (lf 15235342531) (lf 1035927976699150390) (lf 15235342531) (lf 15235342531)) (node (lf 15504007367) (lf 6051198665889813790732) (lf 15504007367) (lf 15504007367)) (node (lf 3490125) (lf 972878685991010346) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 286739) (lf 3440993) (lf 891817192172601406) (lf 286739)) (node (lf 94569074278532) (lf 1008892084880736284) (lf 94569074278532) (lf 94569074278532)) (node (lf 1026937276696404100) (lf 9150620990736868098106) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2040009) (lf 828747003226963980) (lf 2040009) (lf 2040009))) (node (node (lf 80999653353768227677749252) (lf 100064618266648) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 1144008871808172072) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 126450951569494) (lf 5302214727) (lf 5302214727)) (node (lf 1108019663920054450) (lf 828753600833699860) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1220629) (lf 14228185172) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503480342) (lf 837764095804915756) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 48934106603545) (lf 1103500667102363686) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260675) (lf 882806692101259286) (lf 3260675) (lf 3260675))) (node (node (lf 10478164982626875817996) (lf 954848888546885656) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115691405471) (lf 126457259802696) (lf 106115691405471) (lf 106115691405471)) (node (lf 12986944728738600517712) (lf 6308495368) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457325) (lf 7969741127546529169444) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597587) (lf 3457387) (lf 114361558089808) (lf 1597587)) (node (lf 127005338427555) (lf 10469851164) (lf 127005338427555) (lf 127005338427555)) (node (lf 1646665) (lf 1008911876761583680) (lf 1646665) (lf 1646665)) (node (lf 7315693613) (lf 7231889365801174908940) (lf 7315693613) (lf 7315693613))) (node (node (lf 647199) (lf 774704906874748956) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 864793387331960872) (lf 7449468971) (lf 7449468971)) (node (lf 15101206735) (lf 134701583253512) (lf 15101206735) (lf 15101206735)) (node (lf 7986798647) (lf 7305793440084505690132) (lf 7986798647) (lf 7986798647))) (node (node (lf 30238247673875) (lf 1138794) (lf 30238247673875) (lf 30238247673875)) (node (lf 9076653869361651925142) (lf 1116987273641639980) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426767385) (lf 134704133816400) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162383) (lf 7969930271034297679894) (lf 3162383) (lf 3162383))) (node (node (lf 2214846487) (lf 12482723864) (lf 2214846487) (lf 2214846487)) (node (lf 9371810785588483047582) (lf 17046683734) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15504023779) (lf 936845484885409800) (lf 15504023779) (lf 15504023779)) (node (lf 3162431) (lf 7674737337554715590692) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13221601413) (lf 3473785) (lf 7969930297422576746566) (lf 13221601413)) (node (lf 58827831877675) (lf 900805693153017884) (lf 58827831877675) (lf 58827831877675)) (node (lf 119310502125765) (lf 1035937872303800392) (lf 119310502125765) (lf 119310502125765)) (node (lf 1144045712428351662) (lf 7969885229540465754124) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1695919) (lf 100064618266664) (lf 1695919) (lf 1695919)) (node (lf 35737416622121) (lf 1117009263874179112) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974726248130400632900) (lf 891789700288266252) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905775325369) (lf 738672804677025814) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 48929945346069) (lf 105562176667712) (lf 48929945346069) (lf 48929945346069)) (node (lf 11585104751532957843482) (lf 109963377180726) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14765670602) (lf 792714901499052040) (lf 14765670602) (lf 14765670602)) (node (lf 3162395) (lf 792723697592205344) (lf 3162395) (lf 3162395))) (node (node (lf 53328528777233) (lf 1035930175722176536) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115490054320) (lf 837769592020877366) (lf 106115490054320) (lf 106115490054320)) (node (lf 15369543845) (lf 909835981346619400) (lf 15369543845) (lf 15369543845)) (node (lf 3293511) (lf 1071957877524906022) (lf 3293511) (lf 3293511)))) (node (node (node (lf 40134926082057) (lf 3506559) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068262641749675245580) (lf 9150593952646429409308) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7315529803) (lf 1035944469373567060) (lf 7315529803) (lf 7315529803)) (node (lf 1007715) (lf 792714901499150356) (lf 1007715) (lf 1007715))) (node (node (lf 1204243) (lf 954857688331354156) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 102266124582956) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834291348) (lf 108859503460384) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2089087) (lf 738672808569372694) (lf 2089087) (lf 2089087))) (node (node (lf 102815008792731) (lf 123154362794070) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107357) (lf 12483117114) (lf 12685107357) (lf 12685107357)) (node (lf 15101304989) (lf 891795194289242120) (lf 15101304989) (lf 15101304989)) (node (lf 3227941) (lf 118759604551712) (lf 3227941) (lf 3227941))) (node (node (lf 12013838499) (lf 116555346771992) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 9150593966940080570422) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 828743704692031500) (lf 16040911015) (lf 16040911015)) (node (lf 3293521) (lf 882806693846089776) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1106053) (lf 3391845) (lf 891820490707484740) (lf 1106053)) (node (lf 1026915284114751620) (lf 7379472334386467536924) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 47834058006599) (lf 7822320312737077985344) (lf 47834058006599) (lf 47834058006599)) (node (lf 59930564976683) (lf 101164465258508) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 6346382602072256233604) (lf 109960491499544) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488486564) (lf 13422362664) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449731143) (lf 9150621013826612281444) (lf 7449731143) (lf 7449731143)) (node (lf 2040053) (lf 7969759133148945661972) (lf 2040053) (lf 2040053))) (node (node (lf 10182728842672787832836) (lf 704523) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105015777091751) (lf 8486367059599694495788) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882121) (lf 1103496269726875696) (lf 66526426882121) (lf 66526426882121)) (node (lf 3514795) (lf 101165136855062) (lf 3514795) (lf 3514795))) (node (node (lf 103914386186381) (lf 1144000075715018776) (lf 103914386186381) (lf 103914386186381)) (node (lf 140200686117047) (lf 14227783764) (lf 140200686117047) (lf 140200686117047)) (node (lf 123709890961617) (lf 936838887815544840) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244337) (lf 828759099465662500) (lf 3244337) (lf 3244337)))) (node (node (node (lf 872488965) (lf 3309935) (lf 7674728344649111994430) (lf 872488965)) (node (lf 1035923583015338118) (lf 8412535038512355262492) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852103) (lf 9150620994035402981440) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676909) (lf 828759097855049740) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187975) (lf 10470121500) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 1008911876090232872) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322158224) (lf 134703328296968) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130743) (lf 7674737328758622568468) (lf 16712130743) (lf 16712130743))) (node (node (lf 84022336846697872777953286) (lf 17046757502) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136902151184567) (lf 9150593961442522431532) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904298930389) (lf 675616911396012040) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293455) (lf 101165404782618) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 704536) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 136354475212896) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007331) (lf 108863999754248) (lf 15504007331) (lf 15504007331)) (node (lf 3375425) (lf 7231889380094826070054) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1105927) (lf 3219847) (lf 972891875030270032) (lf 1105927)) (node (lf 102816082665643) (lf 8265096193911231774748) (lf 102816082665643) (lf 102816082665643)) (node (lf 14564270279) (lf 8486511190180933402696) (lf 14564270279) (lf 14564270279)) (node (lf 1958097) (lf 828744804740546580) (lf 1958097) (lf 1958097))) (node (node (lf 2214731789) (lf 109960223064104) (lf 2214731789) (lf 2214731789)) (node (lf 91880723694654925561987088) (lf 7114244136) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311307530437) (lf 1103489670777962516) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007723) (lf 855766396733489174) (lf 1007723) (lf 1007723))) (node (node (lf 18143619751945) (lf 109960223178824) (lf 18143619751945) (lf 18143619751945)) (node (lf 103916399583387) (lf 125356540198966) (lf 103916399583387) (lf 103916399583387)) (node (lf 14094516378) (lf 891794094777597960) (lf 14094516378) (lf 14094516378)) (node (lf 3293467) (lf 792724797103849504) (lf 3293467) (lf 3293467))) (node (node (lf 87045020344130017658339344) (lf 1144019866924613656) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5033746499) (lf 8412616117599299239990) (lf 5033746499) (lf 5033746499)) (node (lf 56631493189671) (lf 1071965570347876360) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457353) (lf 7674737338654227218470) (lf 3457353) (lf 3457353)))) (node (node (node (lf 79791760605869320014209030) (lf 1105931) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11068532859376786243596) (lf 9371981903129110954012) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6241738765) (lf 8486511196778003169364) (lf 6241738765) (lf 6241738765)) (node (lf 679987) (lf 891794094777696276) (lf 679987) (lf 679987))) (node (node (lf 5570207763) (lf 1008900880973791243) (lf 5570207763) (lf 5570207763)) (node (lf 12282388627) (lf 11543429164) (lf 12282388627) (lf 12282388627)) (node (lf 52232641470535) (lf 1103475378200330276) (lf 52232641470535) (lf 52232641470535)) (node (lf 14093884496544902398014) (lf 7305658333195195957270) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12550643867) (lf 139647037456470) (lf 12550643867) (lf 12550643867)) (node (lf 864795044787617948) (lf 116561118134336) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332690001951) (lf 84664543035400) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260711) (lf 972881979022753824) (lf 3260711) (lf 3260711))) (node (node (lf 15235080355) (lf 126450683002904) (lf 15235080355) (lf 15235080355)) (node (lf 55531042054213) (lf 900822185827434554) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 7453151215494289850380) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424597) (lf 7305766433879904206896) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597573) (lf 3539301) (lf 107764488323140) (lf 1597573)) (node (lf 56628003282983) (lf 102265050841116) (lf 56628003282983) (lf 56628003282983)) (node (lf 98531217785703672605851654) (lf 954868681233039424) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133265261609002) (lf 828752500785184780) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 774704907278172292) (lf 9328836632) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8707709976289488437388) (lf 15301640232) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040730831) (lf 9372063008604333998182) (lf 16040730831) (lf 16040730831)) (node (lf 8523817079) (lf 7969786154746709934100) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108525670533) (lf 15301927012) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 900814489246040108) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769429) (lf 108864000188486) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211529) (lf 7305793441184017317910) (lf 3211529) (lf 3211529))) (node (node (lf 846763051944411276) (lf 123151745089560) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 140200551866543) (lf 14227947604) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101264080) (lf 882796790993436680) (lf 15101264080) (lf 15101264080)) (node (lf 3424567) (lf 882806693040783396) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3391859) (lf 972881979425620030) (lf 1409392645)) (node (lf 26940786663461) (lf 7822284264148849655836) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120437257) (lf 954873077937373256) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503516619794991923246) (lf 891813890684928012) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302667) (lf 1008892087498440732) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 1008916274136809512) (lf 11745452199) (lf 11745452199)) (node (lf 5839151171) (lf 134704670638088) (lf 5839151171) (lf 5839151171)) (node (lf 1144050661371723958) (lf 7969930269934786052116) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 100615985488019) (lf 954863185889493046) (lf 100615985488019) (lf 100615985488019)) (node (lf 16644513974) (lf 9371972904725949218860) (lf 16644513974) (lf 16644513974)) (node (lf 123159866671304) (lf 765688905285599240) (lf 123159866671304) (lf 123159866671304)) (node (lf 3227925) (lf 828752501724708890) (lf 3227925) (lf 3227925))) (node (node (lf 6375858207) (lf 868376) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421881) (lf 136354743648356) (lf 106115691421881) (lf 106115691421881)) (node (lf 13134604257418382426148) (lf 12348801032) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3506497) (lf 7969786164642314584102) (lf 3506497) (lf 3506497)))) (node (node (node (lf 581639) (lf 3441021) (lf 581639) (lf 581639)) (node (lf 837765199746654346) (lf 9371900838335818137628) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14564335817) (lf 9150611991234194735176) (lf 14564335817) (lf 14564335817)) (node (lf 15906513073) (lf 7969669061156398088212) (lf 15906513073) (lf 15906513073))) (node (node (lf 5435957257) (lf 126452897726504) (lf 5435957257) (lf 5435957257)) (node (lf 106114751783085) (lf 1035951066443415592) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510599237829) (lf 82471224082454) (lf 121510599237829) (lf 121510599237829)) (node (lf 1711434936395595868) (lf 972859988789952534) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10330573015638421454868) (lf 1035937874518523976) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 102816351084699) (lf 139650191573046) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321693) (lf 1071938082556772360) (lf 6510321693) (lf 6510321693)) (node (lf 3490077) (lf 91265773649952) (lf 3490077) (lf 3490077))) (node (node (lf 2617548835) (lf 1026930672914726936) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 8486457137089800208438) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219110) (lf 1071975465952673800) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3260747) (lf 828759099868315690) (lf 3260747) (lf 3260747)))) (node (node (node (lf 352267) (lf 85770966892568) (lf 352267) (lf 352267)) (node (lf 130304007577771) (lf 819749693805658152) (lf 130304007577771) (lf 130304007577771)) (node (lf 12249124504285802479684) (lf 9150621005030519259220) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 2007251) (lf 6125057704176870785044) (lf 2007251) (lf 2007251))) (node (node (lf 12013707411) (lf 12214951990) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 11543593004) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 1103489671851704356) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204243271870) (lf 7305676347593705472022) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1286173) (lf 1117015861950873696) (lf 1286173) (lf 1286173)) (node (lf 35738356244511) (lf 126456722931776) (lf 35738356244511) (lf 35738356244511)) (node (lf 12913288357382309134366) (lf 91262015504392) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3408169) (lf 972886377069330464) (lf 3408169) (lf 3408169))) (node (node (lf 1351717) (lf 1117015860944044056) (lf 1351717) (lf 1351717)) (node (lf 125908377182403) (lf 1116994970223034426) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892581) (lf 8781316788803793485836) (lf 1892581) (lf 1892581)) (node (lf 3424599) (lf 7969876242132420296752) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p34413 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21c83847358586193a059c73501654686075849d01a11d0641a8740a33f099416c519d8bde08da839c4fd09ee41ca8cdc7c70e391c4602c80810e2246128ccc7510f9120fe02c883ea307018c22a9182a2ff0f5c8bf422b845602ca8cbc2ab21c946562b290728fbb215c3ee5193810e0adc068472f80b202cc39788550e3a01d40029090a3230ba406851178166445c09c518f80c60ae4068518d860643d239bc0b30e6e462e40388370c8546263908786907f090c41f5185890e01641eb9184a30f01648c2c439083d20fe41f90e48e6702cc399872100e9460e2fa842a8e731ce4059518180b2054409c517f8c32119a04cc0b9017e026283cc58b20f11c3602c870ca2ab05448aa517d8e5e02ca873c5ff042142468738228907f424416e477990ba20fc33c472d811e1cb43bc4aa987022aa28bdc3db09c6101a8bcc059048200ec038517785ce0f2a8bac7210f2d45ce0a880db04860a9487a5171876a0b7288fc58b095543d602c910f100e1de4113800f000a43d2887c0590e4a1d2488f422ba21e08aa87bc0b321ee076a8b7c26505d943ee00a80b321f61c2287ec08721f9051603081448eaf06dc03e8756a2db07b414d50e981f643a23e8c7b50fa145ae22e85428eaf0e2c0b487b3100e1d5a8b4c04d050607b410747318e6202ca83cc0b3095641e43975167a2960ef28b2d12f03ad441e0f59106a2c71b0419f515f80b203548af51618d820d0a8afc08f00e64576390872a84a30d1c12850dd80c643728adc07f04a144f6348913ca2b30b441de515787020eda3d3c85d0f4d455602c80db035e075c09b91538e8a1d9a8a8c5ff0429453e3688342884b019424e83db08491cb6403872ca29b039c14582eca22b020c073828b2229452e42587baa29326fc5cf9147822628ba8a2c2b90469450e36291418dbe212442e885a8f0320ec3c0513f80c203ec0a250dd8572437289ec69f0d89212e426884aa2771cdc059513989621682861c801102621ba3fac85d0fe91e9686187a48def1aa42ba86f6a26f070c1d8486790d2219c8655135893e0342874c061038a43a23c1c8550f0544ce0f185d904591dd64228774a263071418c8146a25f1d9c390c8450e41051e0308146a24701741219122a25b05440eb512b80b602cc88b813ca25321a43d251278106026a891c03900e11ca642b8728a1c7438c16c50738cf21b7c839883c8e371c6c37b50ef8b7e19e48778814a22b013404b478590ae1e12887d1150ee91dc602e91228e27036413682d88e231f4405987130e711c1e3b887790e0e1c4438e87cf221d1f2e39980b28e1b02cc39787330e0e1c3438e87cb221f443c03a5125908a1f2a891c1e3045144861eb84ff0845447e0388003026d447604782d70e52215c3ca511b8112126c0685119a22e02ca889d11301651d164228744a22f1d1488ac8450e65444e39a9087026d4446059873705b61e663888798a21f001c20f510d8c762bf23a1c8550e85442e02d803b01b60544884c07121c302cc870871ca20f0b14031831704691d5641a8754a20b1134204510381060262878d0f10ee144060da8136a1ff21543b8475190ae1d4287ec1ed04c51f1e42a87c6a1f7215c39850f98ec6076287bd0e10ec51dde05c82ec828303ec0a047478e8e20d43bb50f5826e01c4879c74321e3215438e473d90ae1cf2877c869107908660438218a1db1c443bc50eb90d620ae42e882aa1d30c640a050e78ef202cc388873684330b0412f42118422007410c50e583c6089a871c0b30f26438642a872ea1bf018c16290dd83d608d286dc4e3024d436634f86f520d341a436150d780ca0f6c21450d58062083a869c6a720d71bd438dc8670e36216642c86de87571a7c83543a98756032c1d450d1819a0eb23d1c6450dfd1c6638c87a283ef07d40fb868ea19f157c0e68590a19b1a8436150cb8d3e42e2864c6ad0832140a863c6b70d2e0cdc36950c583de00ca861c71b0f6d430635586f6a17f07541dc50bd8f6e1e6e434879aa17707441dc50b98daa1bda85bc1350615210642086788fef21343fb474d8d661bfa38bc7170e9942d603785191ae542ce20c806f1b6d1e7e1e186630dce1b442d047158e2a1e7c18550b18a0642be3f987fd90d21ff2175d0ab0d1d0b8e17582e301a142b632886eca15700b401785b8a1531ac428a81350a09429e1b986eca14b0b0412d50a3857e0972850c58f213f212c426880ea13b1a5428584bb099d426e00d802f080d4266029840ea12f0d8c1b3808703da0b0412e428183da0a0412d509587220d8a849c121005a0852848c77110aa1e4a847c36d06cd1ebe42a87aea11b0dc4376508b80ca1092844c7cd210f20d43a35085884e17c62f385f10d1d420e06180c90065420634985c520ff1b7c40c884d10bd07be0f781f10d1d41f603284a1084941ee34b86b30da541e642a87e8a0ef1274032844d07b6109a83ac6df076e216c42e87b88d8f1a9429686c6a0e721a442c50718586097a837c6910d8a16fc836c849102f217440b506b8d8a1bd4834c84720cf21a443350658d221a8c28d86c6a0c71a4429486c8a0c31a4435286c6a0bf1314263803298431b64178837b069508f60f982bf0479306e28884a920b5306660c85130a2e306a60ccc190a52308282ecc271862144460e46c38d221b0a82dc4190889) (ReplayFast.packedGroup 6 0x1b5c42c5245810201fc91b52438d2620f2920c84b105948fe8a086c2a47b01f403d923b83a2063a91cc84b0d8548de2d38622a26f0b041ae9136a46b01743e7912521da1f2c0058228a46702042498812a463006c107522f87b6113c845522d809e440a915c051042948a620f919b00e9422602d84ff10c2422409e5227830e023a912c2a7076a0e2a911c6990429488615383b522761ecc1c5521f8ade06a290ec03d086a107c8f0d19b00e53ffe21a843b1ffd20d604791e103b116ae1da81b122c912f60dd8303026d046e12182ab03c6016403f8039224603c438e871f0e0a43fc3c1873d232e1dc412a86af06020c0c2d5834d02361ea425e8834a437173c204840d08ba15a4274521982fa042c2a75217809e449a32ac6550dd917e60e281428bef17dc2fc868ea42b0a3437652138ae21bb2908c6bb0df90f9e1f383e50d1d43c68788228a41f1274213520d824e15c40d2520b8c961bf2904c1df22f243c411352078916204a902c061038a0342901c02d024148061e286eca3ff0bfc0a351fd888601cc8fdc7270fe212aa8fcc65d0dd947de0259126a3eb071415d83c306320e9a8f9c2bd05d947c632f86eca3df0bb48f6c0cf096d47ae00b9102a3d3012c88151e785e60d9a8f2c3750c6a0a728f1c3d3083944d60e280612269478639487648cf30f4c38443d987b219e28efc1c52215477689781d8a2bf1c8439f874522be01ca8bdc05322f5476e22a908aa3b3127484551d78b1a07628eac4512115474e2f6842ca3a3127425b51cf8cb61bb2149c19b0dd90a4614982910dd94736074819d2205472e1ed908a842f085c8e4c0310811471e40987390e3a1f4403a80070839471634b86eca38713fc09e50f9902643e28d2d1a5074d47061ed842ca37f008c10751bd8aca44ca8ddc345074d46e62e9842ca36f013488151b583de085a8d9c72100e9469616486fc85330bfc19c429585321ba414a51a1a0fe170a8c3c02d042d46062e7840aa2ff10bc25b517d838a051a8b9c0e9224d45c6025809ea2bf04642858138a2671b7c1f0c7c107710f7e1f083df0d1d44860dc8812a20301c48799100a23f1bb40268293224d447642d88110b1d424e06c804104da424a885c0fb0285436622b842aa18310bc872433382a24402195c32b0d0e0cca849c07b22391cb603d872ca1230174848422b80ba08aa38dc6d50e35421603290848e23123c388483f854a20fa383c05f0e0d41760d7910a84a301fc1284c198916447a434c2a722e12196040917e90c7017c89948618922448242fc07b22bd0eae36a83aa90bb014484948579832417242ac1af2349213603291a0908b06bc8c04843835e45ca420c489230d20ee028820e90731b5486c48378daa430203ac05900e901c602c807080e70164039407780b201da310c6d70c41188e36b86228c3f1b5c30f461d8dae18722e0c6930b81170e34985c2844f0174113425380fe094a0b5c07d02d505b603e816c883f017c20f408f80f6023a20ec05f0839108e02f84228843017c210422d80ba08b2114c05d045104f602d813c8273016c09c413b80b604ea09bc05b026d135634a84d489a71a5426944d18d2a134212ac07f04a9119e04084668d8b1a4436246f38daa1bca1a5c6d906950d4636c8350869f1b641a7434d8db20d32364c6910d91133e34a84ce8deb1b5437a46f98daa1be22e2c6930b8916f634985bc8b7f1a4c2df4835909a2102412c84d10491ffe42687fe8fab21343ea4819909a2062418c85d10851e3642e878c8eb321743ac470b908a1c2a3b7c8450edd1cfe422873e902721548be470590aa1c123edc85510611f0e42a87da8f831f0c3e047918f861e423b0c7c30ec1204640988109003204c40047fb90261fea3f3c8130fcd1f6640987d88ebf204c3af43d990760f62417c83b105d209e41d88268fcb20ec3f247d790761f5a40dc83b10351c3e434870e905321a4414482190d220823dac7b5107120263da88088fe31ed43f84807900e20da402c8351009200e41a88028ed320d43b4470990ae1c223b6c8570ed91b7e43286de90b7218c36f484390b61b7a41ec8610dbd1f1642f86de8cf3210c33c470f907a19e21ecc7c507b1005638780148e171c2c00a47098e120052382c7050029459606d805922c946c61a381b7055a0e2a8cbc05d232d440607c805b220105a60d68168a30712748c1514580c6451237bc6d50ded428e04390a2a14b021c8524281810e0a0204fc083013d08d6031823488d70224235423980c608e211bc063046d08ee031823a84c7021c131425b810e096a12ec08704b9097e043825e84c3021c13044e98d3613a2213c065084d05260308148812f020c04b409d810602720a1c0610285174634c85d089df1a6c27744eb8d3613aa273c69b09cd13b634d84ec8da71a5c369417d810a05f2214c065085110ae032842aa0fb0f8c83e423d80c608f289ac2c9226946be3b381d6a35b05740ec5165a2ca01c20a0c061028105a603e80f3030205a23c7c83b0f1d448e06e912283430dc414b419f83421bac0cf51ab854e03841da82d6a353173c204409b8106099404d442d80ca10b2872c6d10a891ece40387b28fc31ed43f0474f90aa1d3a396c2a501b24394134872ca34f01ec06c826d0082023a8d2c0f1029604da8d1c1eb058e4676031919ca0e3)) (q (ReplayFast.packedGroup 6 0x6d407c813ca653016c0de913aa64f0fac3475325855608b2990c10702910b4e02f85d9010218640f182d304521dee990877a85a70b4c991c2530f164c863da863e85a70b4c97bd2f70c7d4c7e0ea931da4a21b2298dc19502554c66347931789460fac235530d907a20bc30e530182ce0d3294dc36b253547de4dd8a2b02262e6a878c8b30226243a48fc91f0406232279fc063046e00a40684e4b9092205c2de4e2f8ca21d3270cc36b0dd925f632286b90df92576316895c92e30fdc4b6c5a70b7925a62b7859c92cf1aec1cb870092bb0fd42de494d8dd20f2a4a5c61d21d61bca49dc6e90dce069449ad1f7034523ee2d2862d0b7a11fc47cc7e7103923ce41e87e5090523be317820305a209da476c383077122de027809e90f340846e0843520510ec66ce8fc3086a3f1205fd2ff017d0876878807481871a44294855f247d02fe45b80c311da24ec98080c101060064014823511a623bc10e8221129a17fc4a582130406364c70f80d51dd2021479f80891f46253443c893b018202fc03c83031f3a0ec40da86ef0c8a4c347d548ef91da02240418019010e00a47da8e271f8e09a41358fbb1f16198410985cf1f9223362368fc281874c4c06148c18d661c0245ec56302264c2a3d1c3790d8f1ae43d140c381861b1c49a48b984da38b2446c2030b8922262b581a48187222445b80c3016a020c0158019122622c44798971117a259c4468407096e256404683f30952392a444c88911630224042856b0aa5222604480851112154a446c027003200a43068213024622344668e829113244c041802b0032021c30784071112257447c88c112d20fcc0468e2f049e25f2444c55912261b6445c88b111de1a5447d885b0ff64a4408988889173156445b89130db2020c0438e19262e22e44b6808d049e38b298bc69524f62234948524fa57616424a2c60f0a7d24fe25483f3203523ae351924e9137212436146c7927e23ac363889b0ace22dc460808d0106021c716824f12894c563fd84ce923b049c0d348ff8ac248fa44dc89b12391b1e475891311fe022404286c70ab2154a363c5810db21b1c28f93148d8f1b1c315896ca62b1a4436c9061109238644184e659ce239940c18deea627159c49f48fb8c5223ea988c0830032021c014821505394c3e29a84e6a5ff0dc4041808705ce4bfa44dc3730106021444d530d89261cda97bc807227525162ac86d90d22251435285690ace4bdc318923e919b23341018922a613169c2df48b7916e0cfa49fc089010a154a44dc56f03491b1e348889b127e25a48a086c6916f22dc1b9920c916f22dc489c089010a15a498248b7a612223645b888d0226244a984c913261222da85bc6b1216d4c2604480850aa6009c00c81210ace4c2448e530b8976143c2685309911a14840e686d11cf542be2b186b1026a143c0898505215e1342983c55d0f894836041802700320214906819ea60b130c2aa5303803200a41075301817e009c0a445e58bca1a3a97fc63505354bf6315824f06a2187c41787aaa5f320f440d85bca5e700640148214a49b493430f4f398db220c270cc62b125d384670c8e109ce71a9497c4e19a5e639cc0c28e188e2b1c544364e119c223ce297dc71906154be618586c30e331c6442952f792da147c4be5265a4ca1f1297ad27b099d399e40b88310cde16fa708ce67030e3842979c181030637c270ec1851c394bc615f81f3046d4bbe8798136a5db0ae49734abd95960fd455e50d38daa18ac31d90d2a5d707e40fd868ea5d301fc151913aa5cf07ac11b52e5a2e60dd4881470580ba077c38252e381f2445a970c0810922204a96fc0d901c234ea96ec5890b1a376a96dc15502754b660e1835d02f94b5e35386f4a5ab407421f902ca5a71294215441b81f206d402d87310f9644ac3848775083608b2433c867108d4b4683686c4a59f169c2e152cd88e24b2e2368df2a5931a44963d14120c14906920861ea3c3478420e466d9bf605546f0430f86721b4a183c3070cda0c3a962c443087e3c8a961c7b50f154b060288126a57f0aec17652bd84d2448c8aed15d011d4aee408885aa573186432052b7810e0b0406852b581e203e46f152b38c6a449a88bc05b222d46268c4915aa56309a4957c1e322b54ab602a85cf04294aae0f0826b22b54aa62da92a78d7a1a3a952c2a303c2099c12952a38382040c0a4528589424a1288cc1af223204ea950c1c306ba0b041d3529f86ba429294ec0e7224d4a6e1c682f306c14a6615d83b0a52f0de41e4529584423f02949c5a50b7d4a4625d850909a14a3e4108814a1df1694877528d902221ba945c56d0dd94a262b684e6825703f40be41258256006c09252878986139a942c3e3084d4a0e40c882ca50318cc376527f8d2e103e1ba86350dd91016202801f081d49f602a840ea4f71fec42d52798ad2130c27452778c4e491293ac7f5102e16f433984cea4e7130c276527187020d3a310c85910521882937c83d105e188a936c56b24d149ae3fa8575101a163a934c1770aa1499e84f86c2a4cb1fdc26852638d3e1b0a930c5b30b6200ca91ec55f2479497e261854ea4bb1a142a7519185c2464292dc36d0dd94966326864b24af034492ac4b50b39494e32680d0a4a3452c1dc524f8a1a48fa926c82f1079492e1bc83b8a4930b9c33152478d26) (q (ReplayFast.packedGroup 6 0x5c9f853f3818e02dc010801705da4f5c9f8c69b024d4fbe0bb82f306c54d7e35d935ea7db436c0328dd4a1b7436c21a806500c23cb49f5cf8102a2222a86dcd5d21b6222a9f3cf6d08723daa9d8c4e326e94e860128017080d436e010801721b6018479281511ef53ffe9d08ffea0a709047d24fffa762414c6ae93e7087210ec9f58ffea7cf4f9c6ee4fff886a10e4031904b1faa19849bd8ffea7830dd447a53b1a74201949d893e71ba54ec69d8842f019202dc03293e7208a10fc9e053b1a0a604cc4bf93b11ab94fae031802327864ebc46d53e7a0a604cc9f3897ea7d30c0c81c53b1a7624f9e28b896ea76310bc06480b7096e009400b840709c64ddc03280231ba63ad69e18eb51d754dde03280631fb24ddc7eb4ebb9f62110c7d74e879cee05440328d5721f6018c749842f004a005c20485cf27623a1a6aec0651aba3aea9f2d2e5239d079e0328e691cee067c0f38df4a6f7090c46d4eb58482236a6aec42f1aba10d40308e611d6a4dec387c025002e10242ff935a83cf060c43f41e583ce079438753e38bae4f8636193df8e1e211a9eec4f511394f6e6ad84371ab14f663e69125210e1f2c0048138a0a7160482953d78042005c376837302414f5611088e4a7974f2c37653d18b4e189c2df5053885e032405b9053096e4f42225c6c908964f4e3ec8850918b23140e88950a7a312a46ed53cf8cba1bb41e28342a79b008400b91cf2797048482bc3730685414e9d084a9085e414c21d80c9016e12dc82b53c98b4a16f29e3c2b123194f160308f2f02a23e0a9e1c5cf24554ebe9d78241048a3f6c3308fbea75f3e3c7d982430cc23e6a829c133275e12a4099806500c6413c7ec86570cc2414c80182b30486239403280631fb2413c3309003048603740308f2b1a56031c06286c9109e21443eb8811088a164c2c7803d02a206bc42185590abe463417f91cf22ca40ec1d983a706de22ca9e0c4b7209d335e01280170d361a642058cd69e6706bc79953bf9e1e4ef60a88f68a777408c9dcc43520354606012801723014d669ab9358a6a3066c04b534f80ca018c7e2866126a147ae2e7934e9e7702dc8f54e139c263cec0c28e1a9c27061c0c08e12a76f1d0c09b52818d324a029dac06500c23b6c0a68e76a7671a7c37953b184822202146c28d05d94ebe294851112e94eb6099853ca1970e0486553ab8192009423553a9836a4b8a9d3c0c7018a0efc1d753a586e60cf29d1c025002e172c20453a1885e04cc2a2539f85660a946e086591b554e769cc8db6a737156c2c8538980260014914536d86de4db2446c62f11194e0e1b882e7079d43ee03290fb26e710e421f8eaea1f701944a2cd5708623552467c061270504ce09993890da2233c29c890926e610e46df4133928a4e22097c133025e43ea9ccc439087e405a9cac215271b18dc3765389a7364e649c49395271a183c449538d802e008c8138241269a4e329cdd3891bb94e669c488cf00ca377421c9050a72f12ec26753958c1e235a9c9c4f51dc548761e9921ca72301940318da1271f3e341228fbca6ef01940318437088636824add37712b6142c4b753778a1214744ab502f847e09046d84943915a07447bf48cf91161824467902f002e008c10a894327124e349c78dd91b1a4ddc11f86611b614e3e12088c8a71b01847aaceed1b3205447aa53898c1e4daa4a1d02712862452813c06300c236947aecf5d1df5233e817806300c2233c8138da51df6222c7aec1511eb9409e48a888b1287145448c48cfa04e0cdc467936b0c0e250c9c4536ba6d64e344b7852b12ad4e3628a851912b54dae45088930a222272467d027066e40bc030801700464dac6b98dd9119e19846d8823f269a36629b5d027205e4e340308f2f066e005c01188cf04823ecc10a8f830c0205449b5538da04e40bc030938d0cc23c2412188c8a71b4d2c00b80230c1a085419b88cf0cc2090c1208f9a91bf106446f4943a6d614544a189790442236a9b5c88126d6223a9c5c06500c237746ba84f51ba9409e6df902f00c2019481890271e2e10ec27a860f12ad4e264b98941044223629c3cdbd02a635aa9c1d381270635440309385829635aa9c1c0611b064e069c0815102ae395a9c0ce71029a3b5209ec22d0e8e04f29bfcd71029635629bac021002e049a817c6d126ea032405b84b7205d4df60a88f70a6f705340a88e7ca6f301846ba8d8f029635729bbc8db03aa2352755cdbf1e2e053475553758da2117c817537380ca409a9b8c3b726df1f04438536d8ad605dc0d14e5d82a2055c72e536b844222929b4c571080d4d9e1bc874ca6cb09e41765363872243c61b583ca923f43c444548e7923e239a9b0c56b0dd94d7e0318061073a0bcc19a535d80ca01847888db702a23daa9adc8a51126106444e48cf9102236409a88cea6b3018c6ce8fbb048a3e2a9abc24304823e5a9aac24311014d4e0328db704823e829a8c0651b6e3fc61218ff0a69f005c0118214a69b182410a534b819202dc25b53498e461f3421c841d000e01ca912c1b124494d1e15290908e0f1c1c11450bda17a0ee29a2c6890d1a07f29a1c26304ba0bcc9a0c36d06c54cfe0e08142a67b0f4c219841ca677077c99cc2b304514cde2b884e6a66b420c2135333894a109a998c5f525cd4cbe35d86fea65b0aa406c87caa657) (ReplayFast.packedGroup 6 0x4be27f89148093031402b802107a623c41ba836d1cb605f46a58d351a8e077c024807b083604bc97149439a7a0dbc72d8d4b04da34d243dc4e103ce23546ae806500c601840108017195a36846ce8d671a9a367c27f84311b46165c43d86e9281e335c090935127e60dbc4788d3d1b3521ee0318cad239d138646a842f00ca018c030887b128610fc4b28fc51d263bdc7eb8d0d0da213847ad8151239e1b44270806300ca3434374940f19ae4d449f988851f1a38a41368fbc92cb250c01e887b11aa357403289651cae3a1c2c085971d2206cc66c8ea51a3a1bb46e68e5b8042005c0904dcd80c2019478880db002e008c0bf83751cb2083c9a94cd981b6165c2c0806500c23a6c66c8e5b0dda3abc73a86611d3a090c72c817f1b9939d666c9201077e3a7473a8eac9b9b019405b8017012e37d40308e5b02a2373406d866106ee3a741218e59231a060c75683551cd13abe03280611cb605446e68cd901b6031c062908d06da198474e82431086463417f83a71d593a6e3688021002e4fc49e54e91818e019402b8021002e008c73b8f6b19e21b4466b86ed1ea6503c120812126a24fcc0bf836f274a386c7b2825b05fe1cb47b04e878192395c05b917e9caf25944a1843f10f6079c46a806520463adc7ff8cd71f5e090472b4e758606210a72cc15123ba01c2270c021002e1384091856f0a8d395e03080651e5222040a88f7c99af1b4401080170046049c1a1883b09c242324b2c965128610fc0f380650cb64eea4b2c8d5085e1b4432d86e70b3a15124a1c87b03ce23542178065202e250c8608065202e1b44757854309c216724a1c1e710f601940308f1f11aa3de40a884a7202e141c22286d10fae22a442786c890f710e421a81e711aa3574217806112ca4fc443d86d10a8613844a1889d09fe4f347904943885e357446a81e7086a10e44b2887b0da2150c27093f1092a018c030806f00d6250c7908ef50cae4fb49f28f271db2381415985d903660cf403d82ff0455250e03789431ab921ee21a81e700c23c3c9de887a92cb018472c84ff12c921ee21c843503ce3574032806300c24eec7878fc310f625ce3308fee92cb1254031806100ae335c7588e591d224d2c0de85970cc24f9473a8e9b1be6054403d93ae83cf10bc01280170812079c4b288df885e17fc9ad806f11be23624b2c8d512ca1b442178545002e009420384e309be079c6ae80611a8a13fc4b9859c9bb701840d981bd1ac532de06380b72402485417641e780ca079c65b8eb700ca355c0308e871cb5373603180651d260a941598e9d0cb23af265bd3b111a930861278c2083cf259446a842f1abe4ec42cb806527f24e8c37680c5016e01840128021002e355c72d8e7702a24b942038df50a6e079c82b887f02fa02341b6888492cb10bc0128017080e23546ae806500c2138c7528e5709fe39c40308e571aa2054444e495b804a005c26f840691ab235421780250042005c4ad856f0ada101c65b812912c9355635186c2996f008400b812900ca32dc6ab84411d5d32de21d84331aa9256e6af895a92cb01946ad8eb9086a3aca4adc8d51aba01940118cb71d76376c6e6937712b6413c7bf843f0b163ad4822495b885e0194030895b0882110c8218f2909ca13cc4b24ddb9d7610bc6ed895b087610dc278843312ca13946e44ddb80c601840118ddb086a10e48258fdb1e5e4f0c27f8fb30482236275dc021002e15bc2b6812291ab357446a92dd196e3aec80190070b32376a803c42f0b324daa801c06500c237446e98d6f0b0e13cc2cc896e9d770194030900726ee3aec2218f29200213cc8264ebb80ca4ddc0308023209e400c795843f0916090c152904527863aec2cc8f7f0b1621f482e500780c6018421d84391fb63cbc80393c510f7125402b81bd09fe21ec9d7c0dd04860a9440991170e3a000c038504d848623626afc42f269525ce0318d4d00ca355c01280170cae10246af85ff12e5235646a8661196f019465b904d1d72110c75b504d887610e475f4cb780ca4f6c6ab48d59aba008c65b92dd209a1664a0588d51b9a376c278843712de16246c548d580c6018446a843b08723cbc9d7894389fe236246ac3c5018e02dc03293771d76090417688d911aa236c1ba851112854b7621780c9016e166c25b49738bb225ca826c065280a413421d90db887240b2826d025208f110c8114cb7885e01948fc93f9196e19847ff8439086a10ec8254fff9a5210fc6924ddb80c236346ec8d730b1613fc4b74dcd80ca01846c48dd325ba35bc279896e9abb10bc6ae8ddb1b9a411c21a843b1ffe436c8264fff9ffe376c2cd541183c64242a07c021002e0dd4090540d85561dc2a05c2891075411e7ff8d5d1bb6411c6e65409848248229fbc2cb04864e42823c42f00ca414422093f7208d37366ed8fff1b9a3572a03c867227950160328db71b7a10dc6dd54039af650061b6817ca7ff1db43ca53e5816e005c9f25351816e005c9a853fd8eea08a265bc065197e32ec2198cb6a7f708fc9a34d3d818e008c132825b27f634f41338d3ea7f709a41368d90a7f3009400b869b0d32102a6e6c42f00ca37746ea84331b9a4fde2cd90db804a005c27284069bb73ffc6ae90db1bb6165c6df8cc1229e4fb632d93d69bb7436c6ae93ed1bb610c49d88dcca7eb10bc9d053f18042)))) (q (q (ReplayFast.packedGroup 6 0xc0c3b38241206a1cfc7d68119099a46021ecc30502360a340f3816900920194031806120463f5c79480f107b20ecc1e193e922a90f6606380b705da18d40328d2926c10c1608d81690092055c43f4301835e03c40ab80db0072015c38e871f0e461d0c409873d0ed2211408c81d9099a16042b993ac8237079c0b4804902ae036c06280b700ca018c0308021002e05fc0c3818102363f5c7948e4d1e9606bc04b817d04ca0d14180911504fa3ebc7f5917903be0aac8c44301804203140be834500c2019479480631fae400445791230486463438e90390f064b649578fea823701240c3817f00ca02dc03080170236440c703411b82fe01240c38065016e018c00b811b220638a208dc1af009203c40bf802102d210fc45684430302061c146815701b600e4032842f00ae3cec6678ccb1c923334727895b23f238e445791230486210c8c6871d0e3e0c141808e450e864b644228e3100fe046c4bf8813097e11942d683d8915f019401082a505620aac7fb92d91fc122b60bf8065016e005c456428d83ce1bac2ce828c915b440c709428d83ce05a402481570072043c45088af051a022c0c388f5033e350c254806300ca3f5c4568cb90486335c1449000851b079c45088af0092043c032828d033e384c7268899895222fa146c8af0dd61b9437481690092226465c84a911b623c4900828c9973055c06d8039018e0314032806300c23f5c7948f4b1f5e06bc0c0824122ca22b488083b306de0bfc18183a7207122be0b4806500c634f44578e4d1c5212a465c937b1c7132e603180651c521bac37286e9018e02dc90088db05da09041448e209143079c0b4804902ae019481184a9114122be02481871a7a23d4374816902ae00e406280650042350c2548d4702fa0db41ab88af19723faa6a3c06300ca3f5c06380b700460dbc1ba837304b63fac6a382ed2001351e0c3815701b600e495e4d43835e036c06380b7106a22fc72c826506e60bb466b88f091eb012403280611e223ca470384a911e934f606280b70042005c0cb9401012d23d637480c700ca01840118187117e0dbc1ba825b11ea3bfc65cc26904d632e20f3c06500c2079c0d781b31e59079e21780c9016e079c25b4cb98dd61b940328cd7197a3e62146c0c7016e0a32478d3f700ca4e4446ac2411f31079e0b4804911e21d9c46a81e70e42055c06d803900ca018c0308cb91dee3434078915f1a7a3f6265cc1e702ae036c8bc8cb910fe15bc9f24d3d8b2e4f9265cc065002e008c9118d0091ab05a40248157021e32e490f88d510fd32e60b4804902ae036c01c87670e4201c43b2872900ca1ba437286eb1972489c132934f197a335c9fb939122f23e6266bc017237d32f606380b724020bb265cc06500c638a489186611c7123c62c081690092055c06d80c7018a02dc032802103b2076c0bf81870766079c709817d11aa0db41aa8e45076a0bb471c48d58092079c2b381871a7a019466686ec83cf05fc79d416980ca01240308cbb1ade03c40b488f11ba636240a581af02721d143b381e711aa37442cb8cbd01ae32e265ec5970b0201940308d6f035e052c65d81d9030e32e69f28d4291ab160403280611ade06bc078814b02721d143b380b7002e038c46a497f80fe078c38449438dde0eba478c06500c235bc0a7889c8bab49e420344f9804a005c2b6840682d3019402480611ade05a40a58d8882d3079c2ea856d009201946db81e70b02362427c8dd101c605a465d842f0dda4e8c9d58dc708da373a0b4c06500c235bc0d780f100c6368406380c500ae23c40ec87670eca1d143a88855097a0bfc6e183bf074e0d141aa81691af523c603281871a86031405b80650042005c0bf81812806025a44cc01700460a4410745d5913210bc0328025002e101c1f98dc689f3012403280611ade079c6c484a70b02018c6d08cbd197236dc65d86610cae36b46eb88f105fe0c0418183051b86250c28385970da211246ea91cf0fa61f5c27c93a70ef2213c4be85d50d86260a4a1c06500c235bc6ea84f31ba523c603280611ade02dc02b8017029606bc07088550e8a1d9c46ac1d902fe061c8818d4290f71a2427641e780ca079c6db472d8d864f4c22344e189e6144428b813312fd079e032842f26d643946e94049885e032405b8049096e13840f380650e5a36dc6da84311b751cb646a90c1009313840f388d51aba019443d872d11e236246c38d57009219846c0404980c2358c27f8d491bb612546cd8d47054a34f43768cd71cae250c96f80489aaf10c46c54d4180f60a9406c873891e31cb42708d828e5b21ec27081e711aa357403281b30e5a32cc6db8db5092a10c41e98dbb0b2e23c46ab93e51a81355e02b807b01ae4e7c39c48f180ca36dc0308d6b09fe12543e884230bb2195c6e0472d90f613840f388d5018e019402b80231a8e366c4788dc71aae1b4473a8d4300863a1c374940f19ae396c9f98d9502fe0dbc9d28dad04b60bfc11f872d1b513a1e8e7859c9ceb4f942ce4e57a81e4d42478c8d503ce13846cd8d3d11e1366e01080170b2e15b42b781231b3537360308d6d086235c2478c4e111aa351c6ae88f10dd9366e87d8d589a8f008400b869b024e328a69ec6e70cb6167266cc061194a35b42188d7112cb165c8e748f180c204bc6a28e5b0da2415a20dd08d0685) (ReplayFast.packedGroup 6 0x76441a876704ca1c840388cbd19ae03dc12182451dc503de21a842f00c21c3c781408f808a01840978097194a03dc232838b07b234dc030812f008a025c6ba8ddb092a358c024803f01ae061c03080631ace015c3308d69054a1cc439480f5011e35941328cd681ef10bc37493a319b1011609784bf00c2025c20d804523d63592022c061025e12fc6b8842f02d2025c20d93f909f21b4402493cf1ad2039424480631ace141c02b804503be08fc44088e510ea2364152841908261a8c9a382290d861dcc42388510e121ff438b80f702c606cc28244bf885e025c097841b09f201840b48049021e10e43688edd1cba04bc04b8061087210bc20d93f902d212fc9e78f06897f04bc03080970872018c9aa8ef8883701846e6843508723c82097c41b025e01240b4810f21821b442178543089715b4939441b825e141c0b4804907de12fc368857d029622a4225812f02d21b4421785450afa012409781690da2052c4548507012e227428086c31092205c440842f09f21b449fc83ef11be228c44693a3083622122bec12f0092025c0b484bf0afa10bc387457d885e4fe4078810f019202dc0a68d8b2746079c3308d3b1b024b7c25b80631afe0a9403d80570b0211949bc81bd092a13fc6a0912b10120bfc181857d1b0a1bbc9d3472ba0d21bca2eac1df27f516b6203840909be172c37644bf885e16b40128017097e10222d6c12f27ea137c253859c89c34aec2ca44bf812e12a44b784190bfe25e2232c5970dd90a061a9828087e3083c2e843d980fa01ec03f80c7018a0084011838b1a7234fc1ab825b06ea05f21c5c0b7002e4b92182c2ff25410c0632183c31285079e9fc81e6851b01ec0408e2a825f0124097814d1115088e0c381811c2904be024812f012e053c9ee412f812e04bc6ee41698092043c467806102d235ac04b889d09fe36fa0f3d3a3019202dc00b84b725ca13e4376416982d2036c06e8f630cc205a406d806527cd05a604b843900ca018c0b481e727763f248bc91eb1f49079e0248169012e10d403181e71f86448c4b941e7809200e40b480710cc247ac9ac416983ce0124087842f04460a340b4422380920184439871d0e861c7c04b84390072018c02b8f6d1e263f2442a81af01e204e4209841704461c22146c42f27f2032405b93a3096e1c8c3b4804900c216042cb86ed051a3b5478b81b303b2061c0c08e031a7a3b22146c04910e61c743a1809701e20a347b88299837a13fc09c428d809203c438e87430e3e00e404b806300ae211442a81af082613fc20b87091f9a088e111881283cf025c21a80631f8610e480d87250f321c7487f80c700ca008c32b866110f23fbc2ec82a904860b643b8826504ba3f920b4c025002e175208cc1df054a424c07a83b30e561dd411382ff067903d6136808e812f05a4024806500c603d47b58f5b012e3d9408c811b051e0a2c7a98241016e005c881806519e210bc0648cb70ade12dc46d84a91ef9046e05b8017224d046603280611db603c40318f5b021e4ed401c842f00ae009400b8e1b00f6035408d81e70e56023c1328cd71ea645e40ef871f0e121cf41f881191ef2133420341e78236019470d80d500c23b6c07880631eb6043c9da8039085e1c8439f917902323d4c26691810cc23de421f8f7c8237019470d80d500c23b6c07880631eb6043c9da8039018e031405b802102fe384c0be834503ce3dd40dd82b1060612f48c6874904821ecc7a9838b07660bb4132827902363d820f3c021018a05f41a280c7016e01941e192d91ec245bc08dc06300ca3d6c0f182ab01aa01ec2178057004a005c8ad87870e421c2c8bc8f5307e246a47bc40978092019403080f51db603c40318f5b021e05a49da80c50042448c152871d0f061d0c25e8f75023605fc04b8e1b1c264b640be8f61068a4ac204bc04902d203d4032811b02fe043c9da80631eb6448c3928799054a090c06e80b7002e467c04b411b80ca018476d80f1021e4ed40318f5b22461c7c39e8039085e046426693a107e63de207ac04902d200e4217806500c601840ab81e702360a3414c80ad035e06c47888ef71e523c1421f84432246090c78f8f2b0e3a1c7c36890ff0e7a4e842668119001e03d41138e7311510a660b4804902ae036c01c842f00ca018c03082991fae3ca480080f12246090c152871d1cb21d0c2c0884509c2413c43a8300853305a4024815701b600e4217806500c6018421f84a903b21d9c390873f00e223c418291231dee0a647e9430580ca01847fd8f050533460407884cd02310a3608d828d02d2036c024803900ca043c05b806300c20c141ec84a9053234747e28f11114206bc72c856f243e447c9a9429987b212a40b4843f060a046c146804902ae036c21780570b5a06bc23283c303b21d9c3a2829910a91196146830502d20f6421f84bf009210bc2d680f10236055c06d8039021e031c0328465076621f42668571023206a439d8741229a1d0c39184bd22f23eb243ec42f009205a408d83d9087e079c1468305097e16b40788465076606bc0ab80db00ca031c05b8057004a005c17686350cb2101c7ff903520921bb41588303091a15bc88984a910f912fe032842f00c6009400b8d0d097e3f4a2d6c06500c2009400b8ce71e3e12fe9b491f888cb055c06d803900ca06bc8aa81d722ca)) (q (ReplayFast.packedGroup 6 0x482793c6910d262efa792c04512c53c861c18e5a9e3f1a444984d718d4635c278ec1c307593c2e017801f024d3c1e8b386c29e0b189c91b46ab8d560e0c37a4f038ff6207277fc7010d762d6a72cce5910d9393636a8e4c9df30e349a14ef58a1a2eaa777c69f11aa20b2775c8490d913b8e3fd84d29db31b446c14ed7826a42d2767c5a91c91140e26785030862163a766c50b17493b2e359920a9d933a749054ec3a4ea212275ec7010d0e4d0275dc3a11d593ad696a8dbc9d5f007c10a4ead8e023a7633d86ec9d37128c33142e585ca0a7a749d09f0b29219e43386c29d2310642ee4e878d8639d63518bae98f3154433f925a983f31e452d8c1f190231c485d86a30a2648e43dd4e7383a2147c72dd25120c13966425913c9caf1a4434a8ba09c9b20c4424913c9c97016c88c4e498dae49ba722c84924c538e602289089c631a7c8374e2b8aea2eaa714cb9b173e38763498dda831b07440c64e1b8a3a14245c44e1583aa2622704c1f3057e098a703c0fd0251381633182c30bfe193a604c51313cd300e601863b1811376e36b86270b4e49ba6ebc6d51b9f1a7c91f4dcda2821b226e1c69f0d4a2d7a6d4cbbf0c4e2f226cdc1d111e1361e36c86d716dd188636b86209b0b0cec6904d7b8a3a147c5c94d758daa1b5c5e54d718a2648fa6afc51f0a4227026aec1d109c10b4e15182d29aaf14b498f4d4780aa486a41ac0d71069350e06f93489a8301ec99648fb87ea23ea69fc0db235934f60de90888e23037c388483f81ba20fa387c6270e1d34ee0dc816c92e3189c4b84d3981d24aca69bc4bb215d00fe01f922684a30ab41284c1981c63062434c0e110d12196247886490c70abc431486180be218242fc03710bd0eae34883aa9a3b15b4987496f8ad625ba45fc569117d21ce0fa8872897f015425f4cf18c4e4b3a673c103267d20de1c1883699cb156c9484cd981d24b92667c36b212903d62f480f485030b041404ccd8096473248dd103009e246a65ec8f5193e449a65cc46b098632de1ee84ec994b11ac01883e924d2098264fc01d003e25fe12e80cf08d525e637386fd0e061a141ae855092e71764383496f82ee154a4b2c6e90dce256e0bb89438aa21a341b3491b809649ca485c6e711b123d605d80bd04ba00c423548f18dbe1d840c748df8daa20f246dc68706c1236629a859891ab212c36248bf82ee104a457c1eb046922b6179832c914714dc36948a1903216fa44cc625125a18cc4909245105a20642d3809707de0fd41fc890b122222642ae891b110b14d444248998c662484312892d248a20a4923488589864a22440c397265d21fe101862f252521f615c823a848f080c317824725261dfe40b877e90f300b400d821490e70c4c11c485583d608e23c3c677099d1e0e06e87068ee31a34198476da1e601ca2d5c157007216aa3a0c0e901391cf613391aa8e0f4e24383473b83c64c92395c05102511c3e1fc92ce8447088c70e8f3c8e134e046de47058ada13a22d6c6ad0d461aa464f457da70235ac9c081531b0513e61b38279212d079e01b81e6897f09e420dc5cf03da084a20ac5670827130c2a8440f8b6e00ca1ecc69f0e550e2e2f6933286ab07cc85141e781aa45740384169a71e090c46a412f875a48441d34119940e28541018a2a81ef15bc20740f58d0619f434481f701930ae411b40a18eda1dca04dc50f0a2a146c63d40978c5a16f2047c6a10b4a392c36240498bb24ce2022c0c9016e01842178097025e0114024843b08723cbc25b8045025e025c2178061009210ec21a8f2309f2166a024c06100c635cc6b38437086635c46b686611ad235d427891eb1aca08fc46c404580c204bc04b8045014201246b1842f019202dc0128017086a03dc25b85ad083501260508045025e025c02480f5085e10d407b815701b610e401c8061019202dc0318025002e12dc20d8ef9080e102426f85bb0b9e47e47758f070482077c8bc871f0e521db404782070136382207ac12f00c232940508045012e10bc6af841b1ae2256c25491f91ad201840318d67085e009400b84090b9e359411f88da814301140978097085e032405b80a107de10d425b8dcc814305a40228061025e025c024842f019202dc0508d631ada03d425b8d7081eb04bc0308169009212a48f58d6501ea35a408c8d371a7a046c6b08375030222fa08cc4a90092061c13693c1113103d637586e50dd2018465b8cbd1a6e0dd40c388be81431bac37286e900c2043c03180390872357c20d8ef923d63bac1208edd1cba036c8bc871d0e3e1ca40508f07196e32f47048265244d028687f806100c63be40ef82a5045210540478e091a7a3b2c03e80f30e09023e0c380f4808b04bc0b48097009210bc022808f086a046437480a08233259407bc06127f23392050c435007210bc06380c500c6018407b80ad014204640ab81ad036206cc7928ecd1e3a3bf433091eb06aa0efc1d38f0b1dde0bfc12192088233028403080c500c6008476c8ed11dc2079c368866123d606e40df8e011da63b3c7618ed704860d540be817f023103de21a803900c210bc031805701ee3b647688ee103ce198424a8e011da601ec06a8243054a1cc43b691eb1d9e077c136820481ef10d4217815701ee02dc030801725ca1c3c70240f782ae036c37280390b2e16040308063030e) (q (ReplayFast.packedGroup 6 0x159451f43bb8aca296a12bc5590aca297c2ae869f14ae455434c8a590b4e3c14416884b10321b0c4ae850722722932061c36d011221c412b80c3238a152c1b2836705f20bcc1dd88ed1d9611ac012801f23224d3414b48ed9df23b3c1d743bb81720334235801f22064d3414e40c381860db443882571df20eec46d911f06f20e843c38c1f17421a4436b8b77144a2e64314847d83a244ca1ddc0c3173e21c40618a2510e2030c1b682571d9e118c36b8b771cae2e8c31486df107a206c1dd8b9922aa1a645cd85a71f7a257431d8b870c0a2e721ddc7c103a20eec17988ed16a1030e1b6887104ae3be423e88db215e447c1bc83a10f0e030c7398bc881870db412b88711df211f446d83a10f0e030c88f90af12fa02244a1869924b60cec2a583670d0e482c235802507ba182c8c880d1053603a4514893f1445250e3148a311456446451647878112159c764846b004a495a061c47d04ae0db488f90af12fa21c477c80c30f0e1a6492d823b0a960d9c343920b08d60f74305833b16fe2d3454a8b7504420fcc7e147878c522e0c5bd8b7d16fe147c1fc8ec32199030e1b688db06f242bc4be84630f0e182c36b869501862edc5c981d11af618a484a40c38dae1a540618bb317161a843148523247d030e36b81d10a3e396c5ac8b4f0c521a84061478786da1b5c34a8e050f0e18a428f81d11062396c42490cd16b111f623e8943176a455434c8695177a2f245e58ef52091250e1b682571d7a159c8aa89430d3205e436b869508c6381479086291b9e141c28685230b3212c45c44f218dae1a540448463126e2f041fc8f530b3a126c8c84ebd88fa1b5c34a8bb717721a7c314923f0d5714345d2447d86da21c412b8ecf0b0211f43558a2f10e20db47678b811792074428f836d0d322f2c790925b16b6152c8f346ab86da095c4388ecf0b021aac75e8a209df302ec06782e108d60a6c00f91029d9f0b9c74d8297053611ac0268031220602ec074924922a2193a75eca310a3e28cc34f86c3108e419c7678a1d07063af2767c36d05e60d841bc8ebd8dee289a355c25708fa1aac5c18b850c521a7c28f86d70d2a48fa749c63b16fd1aae34a8e930dae2f3431486df10b20eec83382f30bfe2d745e2863b0d553a4e28f81d10dae1a5431486df1062138442484a920c20eec179860b169d0eee3b087c103a20db4847836102ce0de491d83bb01160b2c14d447d84ae118c23e8bb506da1e1e36b86951762189c3c3447d88fa2f2428f8695209911f612b846308fa0db4702c6d70d2a2efc6d4878790b620f41fc87e7103612047028cf088fb095c438851f08fa28ac3c38a3288fb147c23e8b8516fa1e1e2d383f91c8911f60e8851f0d2a0db4231878702ce152c92d868106c20de4749869f0dae11f2749c6d70d2a2f0431483f90dbe3d4c3e082cb07751e1e1b2836706f20bcc72d87871fc22d5a722c09720da498a702c1ff01160a723c3c6d716be18a49634549a4ea391223fc63b1f79095e126887106da118c23f869922aa095c4be8549223e496c2a58ebd06f238143c38c1e9c0b38145e48e051d7a0de48578e73976a28bc5c08e7316b5381612684631ec5095e23f860904ae2e7c2ff8609049a118c3c3ce571d9e2e7212bc47f22461a648aa825904ae21c41b68bc9176a28bc5e5851f0d3e496c2ff854b178638145c082e71df22d6c305926315462e441e58849108e08841f983790fea1e6c3c383089c0b2f2c34f851f03a2453474d8e05094e3a4c931447d83a248fc361884910a21d64408923b08fa16528adce9b08d54536165914ca2ab159c92d514d8a3e0744783512388fe1a64126846324b6159c7b14e9b89363a6a7b1c6290d2a3b3c2ff8bc51766147c7b15069899605ec2a8447f86da41a488f847e91f712a447d511f87223ab4380854b199f1a1c667447fa0d209341b684631aea11fa87dc49b08d511fe1738e290d2a11fc1fc8f538c5a216c3f3848101160a7c0ff908088ff1a545de90970c5240d442d86390fce4924253860508fe0fcc7a95069849a0db423190690a9243ea88cc3f9011d43ee4be8e291ff6439634a90971c3a2f0c860c3f9216b18b404745498d2e1acc46091c50dfa0d642a49318a15f0e74851c6bb0e01425e5de8bbb1d9f18a47674c858a0e321428685230ace16642588c50a12749ec26a5069849a21c41b684631c52424c8e2856720d1425625484e0a0d31a546ba9069176a2ef45178b8117962eac0e885090aea18b492750698d2a376c5be8bb1174e1424834509388c609347148ffb0d2a35d48448bbd17563bd425d83f90c5a4bd2844c6950c52376c7ff8831174e19a4424850d0d8541a63148ddb14562ec45d38bc103a2415e2ba924ea09b2ef45e590498c5a375a81ac6290c41401e1f4846aa0070f8c250846a9fff18a47244c858a3e14346428ddb19053fee5df8e1d179131e65508aa7154618ec96b48718ad605dc63c43e187c221c246dc8db0e013fde31388309fdf18e47de4feb8dae169c3138fe5a0fe16fa7f0c6271bad3ef636b85a70c4e4c327d6c6570df93e3670e89209eeb022482f84e709d20f7408e80329ecb1a6c92d4f638d221b5c72487c50cd248e265bc0890066048465b4f61a4ce164279dc01f07ba3cea7a9cb911c3a2e327a5c37123893cf6416881912d93cee2768f2981fa) (ReplayFast.packedGroup 6 0xfe493a4965840641ba4a1c3f91df21fe426747e38c562c520fdc1131385030e06186250dc21b9c31a863303f61f8c85783e912ca2e7c512897d0dae2e6c5ce8b5117421594764491d9bea23c627f8dfc8fc7030c31a891d03f618cc31284631aea2e7c5128ba3173615943f18ba10c662e6c3498b9f08c6396a3f1c5a70d2615943608cbd0f8a206470241fb818618cc31a846311e225f44b281fb0fc628ba0fdc0c311e2250c0fd49658dce259465284a312f107ee37386e107d225f431986350c4a118c0fd86d71d5a41245df4ead8dae412451589650ac2093487241fb83f62c026edd3ab0c6a1ba4044870311b6128c32688f501a10fa635988c11d961bf4235931707d215441ad868e9287030c47884630ac61b5c4be86330c4a250c6ed85630d2a3ab475e49438ac625f434a86330c6a18944a18b010d661bf431c8fee928718d4319897d0c4a07ea478c0c30c6a118c48e8943145e18cc31a85631aea23c2844c2f325360e3435b833706aa0cb24a1d08912861b5c0618635123a118c8249096a21b158436b8ddaa12f18cc515808d0c6615843128463212e1f9424083f30c0a2e32844d0891287250c06150958aea1bca48ec6e7123a2592844c6d7018618cc231909508c6030c84486d70c4a16a430e882f212f1a542b0883ca11318cc36b90890c7642568248bbaa1131b5c5e090498ac2376a4a1c6330c6a118c57d8b030b4e0fe44a183f90c0618145808af30a4639124a1c6350c662bec2d38625034e18744a1882ca06b05e41d085510d0a1c027ffc22115453fee2d286a120dd3fbe7de8ebc9ec7147c5d94e918b5218ec7484f5383aa1382281c81110021fec35484bb0aea140a790c7c122b13b8e286852318953aee34a92f49d271a5c70c4a759d262e124adc1d1039626e20d3d10d1605030e06181a71dc6256c64b8a751d762892782c6b30df93aee06181a71dc6325c53a90af12fa118c57a8b9f17362e745a8862b0aca1b5c3498ec91d762e82764c6af0d26450a64bc3eb192d29d606181a714ea1a544ad8a2f1456158449e495b8ad60dbc4ad8ec9194929d60d380c314e93be640d896c94eb25f42318a750fc53b8e1b5911e8fc7158c57f8357177a2f0c1fc808d0b4a12044a187e29d9f4e5c5d54a7592fa118c75686290ac61a544be8a751d7b1b5c5dd8bbf0b5220f4359882f0dfa18e430e4ebb8d663fbc37e4ead8c521b5c2b186951062212453a8bbb1c931a8436241fb95f6446457e41a7834e256c72481fb0ac22892724c56503f707ec5cf81fb08c639242ff8609174632f636b8629173a395c65e4e4983f63922739c6390cc539262318e4917462e6c5d086931cb73ef431d86031739392634886290dae2e8c5cd85a71f7a1f1431d8819173a38164ae8605170d07ee0d3895b018607ec34a84631aea28cc50a8a2f0c5238142ff8cbd145938165178d7508c628ac6edc3f90c521a5442d87c51bb61f9c40c848104d61c3a4adc56b06de256a0fdc0c303f63812714c3e9264d381634a84631aea2bfc318808d11e2216c3f3848107e6182c5c84dcf8c5632f641e882f193d325e52b846a927b189c64b41fb8d2a069c061893d07d611ac0fd8dcf0dd6152c1b286090bfe0de45808bcd21a62f120fdc6290dae1a5423181fb10b620f43f3882f0bfe182c65e8c9f1bae148c5c74dcf8d32386452b43eb8062007c1f54a57819e02f452b4cbd88c6023424083f30c162e520fdcb030c5207ea64fc5a90c7618720fdc69503f62bda64bc3f914f3169c36b92f8927b24f40618a78990b02342404a798c521b5c53c85a70c521b5c34a87c510322cee1fc809694f31a542318bbf15f6023442d87e709020fcc3078b8c927b18a449e8a7587f2169c36b869525f1250e40c8096927b1a545e08ba703f714346eb41a7834e250c2b281fa923b24f464f8cbd123925fe1b781770aa219fc37649438ac2069a0fdc0c3127a327c65e8a250ad624720d3c4630186093449e81fb1c52030c49e81fb06aa09348018463034e25fc4a18dcf145d250e2b581771c3219fc2a8462186d60bcc1c6836286af18b43188b3a834f030c49e81fb197a0d54126900308c60d5c4bf89430d2a188453c8b45194232642b5836f02ee069c31886d507f21544087885b09723b8a310c6291bb639243108a750b4616a431c856b02ee321464b491d86de05dc48e4dcf8d2a40d47ff8ddb0c72168c51590970ad605dc642c5fd183f1a142a8497f8186250c49e81fb049a118c4bf435791ea307c235803107d2097415b82c30cc6183c25b8567238a0d5c2a84c1f819e295e1768e9a947f126c2ce497f8d2a35d47fd88f11bb6180c84b4943818624f40fd824d128523c634a88f0928735d434a846321122bfc5e58c85127f18c46eb493d805a00bc4bf48f195fe2ef431883f9011a23b642d87e7090107ee64f81fb00620fae1f583dd07e107ee235908303f607b43c3487195fe18c404688f08f0f1744305840684af011449e40c3818615641b6887104ae3ab475d839f0f0e0eee2b085650aba295a12bc87106da030c2ac91c508c6095c7678561077624fc47686dd06da159452f855d14ae4554340869906c229641bc85a7227a2124429882b0f8218741db86390596198c14b829b096a46da12bc8710186118c126836d0ab247142b083bb04ae24fe2b28a5c91db))))) (q (q (q (ReplayFast.packedGroup 6 0x30fc28a89d89d9b3b34625850f13b949be06684b6a4d70b0c3815269820e0512933c63926cd495e0a58590a4931a446eb4f2183aa3c8436f524783aa493a922c5110a56279a91cc51d24d6427291bc01d005a049a70ec1770ad60dbc70e522786f2230248dc4a91235435602a90d5080d387634684cb2352007470e4ca18daa1b5c650521b87e6427200ac75500294856318862916554826314863115fd47e600e8031080d47ae3358ebaa39b1a642d792a6a35715746204b358c5218c459a5181919e224a70ec1271c39459e16883b6a11312ec75d4893808a224a771c2f906c135ee7718d7b02e627c404d8c729dc7459c7719088a2cf31ac63d85171881422662d850b190d41a60a1832a87e300c400f85b107e141363598d9a9f7b128c7824f658d4a1a8c5a94f538a8a139a79dcf3b136614545c44f3b8a5614444db4ec99d9226e428d8ba49d9314b428989b69c3b0dbc0d14dcf8d223732240c36306ca021c17c41738a5a144c29489da82df0dbc240817302dd0bee17d851b0a5e312a17dc9dd0a2e27ca0b7c36f0902373c0b7814285f30be417d8032999f333c6cd4e01856e09726e7c2f3073a1aec8d583349b370e443804ca587ba11aa5a3c6290c622d1a51fc5130a52315248dc52b1ea5242e3148631168921c69b886f490b707bc107448185e60e741b143e985e60e741b041a78aea433a0bcc6a1196d030e061856902f2130c83488bf147d05e60618569098615440b388bf034e1a6c0bc83e911f612041b591c50c6626fc5178bb522aa2ef46ba81cd10b51206061869b0ad205e447d84c307d215440b388bf034e12045c08a2f176a45545de8d7503a2216e349887082f3030c2b484c30aa205e40b388bf034e1a6c231885b1c32189431a86331b3628bc8aa8aff1e4e35d470e485b818615a4261855102ce22fc0d38bc9170228bc5da91551d922ef4316885b12fa2f0c724808f10920fbc3ac84ed021e063242dcbbd0c5a1a446ba885b209a1d7c2839167031923ee31a925a890318cc8c0418d8abe063223fc62f011d069e0618481034e15b429b8599093611ac26183dd2511069e24080c30d3615a41f480c30ad222fc24084c30aa23cec34d846b23d6180c31280c3098615a42a88481117e3cec23586090c1e02f434d91eb0c6a246c23181a72112130c2b4855102f241a40a188bf239a45546e7890b08fe28b447d8a2288ff11fc57e8b59175226f404681cd026a3802485cb8b1766242c5d2447f8d2611fa0d3c0c3090215a445f84c30aa23cec235860f0d3647ac31a860902ce1b5c2319155239a373c34986df1f7a32943b08a75034e18ec7b28a2ca3d7386492d8a56a39b2f045d88bbb239a2e9a8f3c3830ded47362ba90488b6f1af42db868ea37f039c33151ad8d221b5c3149142a3570d541b051a986ce0d8c160825ca12f15b42ce4fe18952163a722c6a10d46324265bc691247d120636b80c30d36118c2618569117e15440b38cb71c32189431a863309023c9c5188b010aca3872485c6a90b4e18ec64f8419105a20942ee44818186130c2b4855102f232dc34d8e191b3618cc45f86911c8a12045158a33212e242c5148fe10a26289a84bca2b0d2246ac8c44481996e391406184c30ad215440bc869b1c32366c31986350c4a059c36b8463090246a48d680c30d3615a470c86350c66118c36b84c30aa2059c3128e450902169c84b890b15f21a7c8df84e707de43928dfc50724c6268c57b8851039a15d44088590a12f462484b8af2a35b118c06186d7098615a42a881670d3638643128e450d2238728d5c5071fc146a631a8b030d223fac1018aa689031a448d484808fcb41b43614481907a1b7c3f287610901391606184c30ad215440bc869b1c32366c31988bf22a245542d3890b2312141c2b28a231c8a28ca8c4c5690986139c93c83dd1ddf014c2044ddb9dde327a485c4b11215366e1c88dda996f030c2b48d9b196d460692d8c978c66325a7b2c08d24753b263198c970c6646026cdc633192e18cc7b24cb7818622fc8c484c30ad241a42a88cb70dae3c9c6d48b0114622e0c0b38a3f0aca2edc0468d9a996f32dc06184c30ad241a445f8a3f22a91f8e31387e29c3b216c046875f0fce120265bc0c3117e18a465b8a2b018622fc2318e1d145a1a4436b87c51032169c302895d1445387636b869110b220a464f8ec9146642bc50e4cb7a312030c45f84c30ad2154483483450c521a440b386d708c628fc3e2885b109620643af87e7235a32dc91d818d2352043c7de8e1d09d213b465c82af0a0e0fbc24290cd1bae33c432192c3255532de8d58af0947f28fc2358031004a007c65b51ad95f246ae0468481890206441f7810f09d946a60468afaa31318d48c0c0c30ad23d928bfc5650aba29ba8bcc0e10ba929a62ae8a68a2cf043c93c4a438aba1594521515f8aca283a534c56514d145762ae856514e145562ae8565145145462b28a2aa29b15a4261913380aa014427643eb8c660faa891c2d120e9447e34b82f30d6e1a3a88cc635249142868509262a1d70bcc1b450e58c4e4b444b650978a0e39161fa8e44a093327c8758b149fdf18bc4184ef987ee25c475ed31510393ab63168e5b87f23aea702c51d07ee133a6e7cbb917822f1c47d8b94997b20643dd4ca58dae2be46e78bb2962b18ec35386f292f3) (ReplayFast.packedGroup 6 0xa7a6edcdc51ae6055c76f4dc5829605346c64c79867e4e0a617c6570b41308e1738bff852e0f2c59ac2c104c51e965988b0084a7186412946f386e64a02048c0910bf30dcc9cf4291866217e419640918f4a02442b886f30c661a6459a84ed05221a242e84b3583364d3a148c04d0d321e940488571052245cc2ce4b178ae23d4a3d2c699012218cc3d292129567130c7a947a5812215c4379819b0a8a13ba048c0910c661a641b7934f1af6024470e80930c661a641b7934f0f4a12dc24d896e8f4b02443798e1d0c661a643d285d10b6216cc04a808306862acc0ce925a956746049ac80328f4b02443798e1d0c661a641b7934f0bfe14f43d283431b7a3dbc75a8ea902ae26ca3d2c28b0506064c3d2908f0d920bcc19d88551b7a3ad47f98fcb04862b123d2c84720ce0a2c141836f0326423c1b282f306f20cec42a8c790eaf36f47f982431f950246048856f0a86166a2d5c2ad0b550fc6162823682f315d45bc40919af60fc49d186f30bfe05e404845ab868e1d5a169c2c90c9d05e6026820f03d645a42b5817f22e6449c05e80e7168630e423584270a7a4d442a9819305a629d40bc904120163f747c38ec11bbe090c2d542d39ffa05e4559904082f31bc424c8f771ff240ec7f48fd105a640f2048c6f30bfe4e8c1f886330d3217442d98b170d1215ac841935b0aa20244231846b02e2033c17683ad02f214f43d28c230aea2cd46178c311bb630b23d2c343248905e60bc816714ea300c59887a515492c5e3448b1708d6126c29e9350962f15ac58b855497ef4bec5bd4ab38a7a3ff41c08bff227a0eac42983810f822c2c94e857517ee37142ba915915652c2e5858575161140fe9bd8ba3172a0fcc5a04613a27a214c3e0884720ce0eac3098aff2073459c63c503789fe4ea2804c38107714006580916715490fc69d186f30c660fc27fecf85207e0ed48044dc58b163ff41da90371b8a10d481c4ffd9b5e3ff421a9000a6d7404c81886f120654d6626590838ad64d6c2a8846b02ea420a9abcf8720160ed41d5535197462ee49a88b94a5f715d45cb935117114a769bb83aaa1671a7c97d9262986f2b142548ae08de717fc3794c078d7a2ad43474bff980e15d45ff4aaf807201ca48dc55d12351e965b8838122ce1e941a74aab96f62dd45bc8c1b16fd2aa65578aa915550bee61b8d9326ae3e2a0b9c17305f52d26261935a968f0cc45a2c1070d1d2d0e05d80b907592d065d18bb9172a2ebc2ad909c966f30e43314b3196e2093c5e446f3809e4e8c94e86f2964b2c945478b43135642cc5984b17832e1bb255ac2f51569252e03180c726b11bce9d1846f0c664dac331446f809e45ca0bcc17908de1bcc6018b450c762d02379cb17163111be36a83d9168a2d043798b37121616a4353846f129505e65888b3916922d0c5a386d90aba05e29b5d3a3009e449c61cc0bb017a193a61bd39126d52ad617b803285a706cc1694ab395b22acc9a98ab4955f0e0c1c48aae981f011446b46f9858e08da379c6f30df21a9c6078381186d309602e93ae88df21bc40890670aba163c254846f18921a5442c4bf597ea30e461e4c239846309461386291bb54ec62b893ad86ea4a029d3c1d5274b15742548594a7470dd49cfc6330d324d8261dcfcb1f4e09046de4a7594ea39645c14bf5987a2fd46198c3b0d221b642ae8629247d300e89e83d9280e21441c08811180615749cf858ea74312dc3314a7594ea2e02601cc0318094e7e36a869f280e0e0465b84a90c522fea9c8c245047e36729c7c1710aa14e262b8905f00660474274537b8ff621445dc906317294dde1c08b68a6e31a341964bcf87020e0c5e75245a0263fcc1da8f6e93a30dec4e84e1b9c3649129b5cfbb26ae36aa9b4c2fd07bd4d9e029812681ff03fc080868ea6b715ac2a7535189524d4261cc6a11871324e570822119254d6603080c5075a0caa9aac4cb0aa141a61a1906899231a846484e458d8a44f4722535387020eaa47fc6910a1a23fa9a8c3f30a3a412a9a7c56f0dd9396672c93b2a693024c14d4ef5802e0094032840d08c127be77a89eea68f4d249a385250a1e314a9a6cb91164f145c5d549e7972a145c5d749a78a4614bc4f349a5934a143429389a6934b2c9c28d89a493df31c428d89eea697142c29289b6a69331cc4f8851918914d1e4f1850b13f14d0e2b79138a67f169c4ae533982ee1552996c56f0b354c9e2d3861ca64b04d478a531f80de366298cc4af0b414ac635490c30de509de9588276a62b0fd4446439f873e193437f530f8ade496437e530d8b52187a6b8c6911ae11d5e07987568b6b0b8c1e7440f8b6a103a10bc055042d430e86185048ed71fc43b552dd8c4e080c96e49658b4e189c4b248678d3e219a984c1d5260b04d476a52f58c4a3862972c62725b94b8e3c687b8a5bf18bc3138b449e7b3cf4959506da0da1b22595c62f0c4e2caa96ec6c320db41b498452d587ea023a2bcc0b3100a15e2968c6511e094b3e4468aa2a1130fe42849088a58f030c4b752c38fb2207295ec819101d4aee0a68f0887c30f8437b4b178c762c5a959c5a70c3d387670e926ca5631e4440f4e1d89863872957c2210bbd4aae2b881772609492e92588c086af18a41ab52a787ce10b27f5c6931fd54a4636b869520fe1c3a93dc1a3034a012c0935245a48a)) (q (ReplayFast.packedGroup 6 0x214442987590f4e1fd440887c1122a494c1bc837b120249b445981d10abe1654937816724764a349d5854ea51b15a4487928788f24e5a937c6870d0a15443758362a4a742ec936856b120215441789300a17742ec4594f1780ca018478684ff201d258e48c85751229229e35d8963122922462ae8830898303c42608504911f0c1c44786c100c2224419e88a59e2e4df46df4891a4a6031418386c100c60084433837920d1223e92983071122219c1c1888f0d7a229c4525253922a494c35d8936a4a72464183888b0d8248fe19e8ef69dfb0dbc1b14ef780c2241498488fc914f0f6431d88a6913b227448c4da7849e188a44ec5130a5a2272183c91512323bdc6d3923f0a261a74361884f108e209c3cd8efd24a61aec47e86b9124a1a7418683070cea0de438186390bbd3bf634e86b9124a1aec47e84ff1dfa144c36188470f36213c413926f06f20e44480830985e20c22937c7030c72178a77bcda70d7623f448a806500c60184929926f1dee04d4445526f923248fc6d392530d7623f448a85130d3a1b0c423879b24de19dc27d830ca4df245434e923f1232144c6d386bb11fa1b0c42387fd2152222a929c6bb11fa1ae4796c9251dfb08844644da7923224540328061126e15d46d38f2d27d637526d3c919122a24dc2ba923f0a26494c48c8915126e15d403180611dfa369c44581511ebd494e92989250d7a23f43608867067e4912929c5d907b1491603083031e2d48fe48c8931122a04cc35989638aea24da455c8ab0aea22724abc9570aea258a91cc571214d26164c2857512e925064a08575129148c63d3834a9ec3156c28f8f60a443018c030868b0d060cc290fcd9d0bb236da90dc45d09d94856178837b061147ce313881710564a4c8f7d18103fe093414b487b90f6174237cc5fb0df13b060a58ec0a3c3189c99351ab8ad64ce28c0c627256525b6313896c807f035c01f41758ad605d2559c6d5156544762b49286a227016c88950d583624882869c05b27b13b060d78ec0a10710fc01e80729a8705446a18439210e2114008800323c13fbe3498feea0b3163c94690b8a0ab1a548494e678d26399a81fc5670b3940f6029909b024540e635986fd05922302805c5350b35401620c9024a003158490d4ffd80a6101a7fcd2510d893f8e32592529fbf19343814f9587360e640684f7783a2157c2c842df853e0a7416f826285cb024c1724f53810a020c0d24f1d8c7640ca74dc55b2471394681884ff2049391e1c0871a9c770e045b14e3582ae052c6b449598a3614bc4ac471f8ea21c7a711c373243d27161c089c4992315848d54c058aba35c25a4c571250102469d18090968706a40d280fd258128fe2d98b428b5b16b4648493f85d22cda47fc29d053e0b8413147b78aea44722fcc24f04e102462fc80910a0e4cb2309c5270a4626ca2fcc0910bf22f3451f8bb88bf338742fc87b702e602462ff809088f74e046c193851aa1024634c86330c262c9447f8bcd1606388c2fc86990c66184c59288ff179a325c49f856b01222d241f7847a97fb01bc2234b49898615540ca84ec91ff17e464b8b490c2617e43198699164a23fc5808e5717062dc41c08ba1178a2f242b090d2927f1a64319934f0c2523fe30985f90d3e1b0c42987c1108e419c34886d50d3218cc59292091bae301447f8bfd127d23fe57a88ff15ed2c961b7934e88f71b2442787d710921a441ff8429164a18c45e38b9516e61b64418847b175d2c961a18b249c47395c5b986d90c6237342b08ba288f7416c20c847b068638fa609ca9907e62a5a602c56116c924fe49f856116ed300e2b08af497ef15745dc4ab38db21b5c609461397ee184c2b58ab297ef184c5fb8b4897fb0e0481c4bf78bf218cc52bca5719491ede5c18bb716e20e0480087b720ce1bdc5d64b418de23e721b3c085010e0d9a485c38122cd184e5a086131942242c5fb935b09722e8475d83f317252fde2b0855d18f52d0e3198f52968317e464b4b0b9fd2198a45ccfdf11723e42558c0891eed1e1e3c38fe31c7609ac7cd4aab8c66198a3c3c78704ce09b471a47879c4609a47ca4613a07e2ff42fc8e1d0bfe1e1c2b580910c662aac60185530a7a184c31c883907022c2c5a08ab105a238ec23b9004956315845584b418d22375c5a092148c27300c348866326ae2d0c3788c051c8e184c23b8e4c955717e42ff8e510c72195c1ec853d17ee1b2442787d707de2aaa728cbfd0ad6154c3c386330cc617e470e8e5116872d0c8f68f1c9ca314f41a1936a980b4154378903c97fb1e1c5fdc6331d3645a25fac0b501820bb25a0d26310a21a7c36a8691247e18ac6028bfb0a062ff23c3c7870bf238747f491690bfe3fe47fe82cb01221b2442488530fea1f041db8bf50a7a4d441f78b4097eb300c378853d1ca24164238905482eb05d49aa4a75856e097a3c3c5f91fd215ac8b485530bf23fa48b48e1d201617fc7fc8bf521063ff43bb817514ea14f49ad868909921e1c86a8bf68f0f18cc3c3801d019241a28b4c3eb08d53fa60678fe8a1070cec29e936aa08302e4937503b85a2092a3bbc0cb0eed402e5a192be9ffb03ac8f74ff9987247ca7f4c0bd05d93f760f682609fa302ec06793a09f0f00b49184f7787ba00ca7a9c01d00621e1a6edcddb1cf6356c0a88e5e9d8303c409c4eb585ce) (q (ReplayFast.packedGroup 6 0x3b8e36b86290aca20c23f2c7e512d912061b6848104b23b8a240c03302f6120293ac29d24db039c88152538abe20c2145c699051549161fc896ca47f0fe45d04d5f8d2e1a6c6af8b969a2f037c06e8d16a2eb45d416e4d5f9abe2e9290aca9d1762080c57c428b851608428f7c69b1731475e0bb8620a337466c20951c98b4a4be28e1c0df210546ce34b8bac94f3189c53c4ff98d4a3fe263bcc770a5a27b24fac52713e90d461278350a2ef1abc957516381260a7a87bc69b06ea484a861c20327a142ee1d28142968f0cb419881c5168e050a7d7d2751135365e6cb843b1f5d42e600e91c8a163012c019811d013d15261f985610c5a1522184c221061135be02c805b00be35ba830c1b5035a358a102c0dd0546078401d8267048a0b5c9ff8204a0271b9c37481a4a01700c40148023003a0dbc7714f858d3615a43764f818d52430c85c48c78ae2231a7bdc69f21c925c64b885230fc93de602984e69ebf4e5c25d90b09c1f0e24178834a830b3d7c0c28e0e9ebf061c7074f5b8d0a4dc24b9c49712e53cde16182629e631abc11092149cef12742154e6d9f2a1c02735c6950ac620c2731ce631be939a66fd8e6b030639ea731ce77030639a270bce63030639b2707ce170302383a0c2c1851e6d3cb61018bbe9e3f2d5c1018aec92c318644b04e35807638d278bc03b00e53c469c3815d02a23c52783cf0702ba05447844f079e2235a2088cf0702ba0442788c1531b613c1e6cc81531ac903e607c81389def03fc0904ee186e6069276dd2eb04b53b562b68d549cfb15b42cd4e61a5d6429272ac2a721ed38d612280708aab46242aa4e0d889a10926e6c3d7091e107a6c7c03700e5355629b859a994b126c6524cdf82fa2c5600d8b14869b0bc41a64307860e38d46a74a89811a2a22619c07f00fa383258ac02f081129c6018802f26d128d6535899303aa29124c2c0e323ad260e51a8a0f044229aa4bbc1f3057e08d24bac7d30476041c065814892c71ad44abc23b0196051a4a9c4a107c610b24a8c00d002642424a7c94f1866275c0e68a4a929f253c53881cb1401253e0ea81d1132d252607a92ed0ba1068631a81a0928f159c2a84937858e08ea492c56d201524662b1811309a924063448550918f417c27348c5872a0f32459c6910aca3932454c5a7103620bc8f785be913b0dc48bb488f8d2215946e648778c6a38623c1c2a50f051cce02c87328fa707dc11c4707810e020c14a88c68cf317d48e04593807203cc0c080db02d61c7c039458990e610b49538031063e08e22b9c4952679104e24783d708390f5607981ad02d50df62c481b31a7d0c2e0de91c2860f055c0a88e5483d315a420941338fea1f4a00ac015122904c61cb833e822b15ac8e2411182a23bb202bcfcb0606404a00ac01502620bfc48c806300c238e44458515026a3bec78a833f0c0e3cb200ac1310d620bfc44e83071232031c06280570a0e0df409985770e020de4445813510ee38e44a08539121e1a542ad84bb0ae60e9c480830b0db20bc43ce87790f4e1fd46729397022a044c08883d5069a0d2c0b581e9002915ce18389191b36241477b936d0b2642ea1bec88b02621ac444e8307026a0df44989065108e1e6c185c7011b360de448082f1061513f61bc870086ff037403a437d85fe48fc48c4131913a04c44b388fc82632274098888b06fe246418385150ae60114032806300c223f4482935f03aa240436c8679111e337c76a8edb1ac6164c27e84f707720ef41bc837d0486037446083350e0e24c417793e2911f075433c88770ae615dc022806500ae008400b84ff1b124d740a685931cee0ee41de812709c60df412180dd1ef21f2c01e91b28cf3019403180611da213fc7ad45938f76212c83286d112610dfe48c851511fa259c48281d500ca018476f84ff1efd04c6445891900c21454098938b111e3cc2098c133113a150448c851502663c7c032806300c2015c498887711fa3554351896726be211c4288853120a240440887c103aa22cc36c8f0707723b842c98d8f1ebe3e0427182a701ba0dfc27d813109123dec39881e5007a19e244ec307123201940318061113a141c46289151aaa211c83389370aea1bdc1ec83790c7222a447e83350d1617f44928b15125522a648c889d118a245449b85071aaa211c83388a9118a0bfc8b148a980c615d445486f69283008400b8539024d231648a8919126224dc2ba8132916701849bc88b31cfa054473048b3829a055c77047158d521c5437b489d913a24da455c17706c71a341b148a9a48a3f3244ec91912c604cc48a938b1262144c0308f311116223e0a88f84860f2464183888f02661acc45585151229223e183889d060e223c4ba48a7a6de4022447c9190a2a22a2367c68524d90c1e183888f0d9e04cc4538919115207541a18f708d9f0c1c44788a71232031c06288b312ea1acc35b83af128225dc1c1804512ae1b3c36690128d9f1acc48c8021002e14e43678127119e22aa459c8b3111e24644c286bb060e1ae44c186850676251c48c80c7018a0194031806112923c447e283031e2e0e9c93688c51ed52526031806109fe4f5477948b3860e223c45386b7123215d4359894900c222ac0ea81351daa1b3c76f48a79232254409986b312a615d44a7488f860e241444789190d0a229c47e90611092) (ReplayFast.packedGroup 6 0x3482e80db03564dbc038800925dd4dbe20a8059001a06ac06d905d220244246f182b5038637c286ccdfb09e637f2006c00d1a6a4dbc6f080cb082a37fc6f790d9063a22ba9b7cd35001a16260a88de4827719846f6400d819634d400692e70476379c9bd8de11bde0c5c09d400d9a6a01640d585d30bde17d46ff8df5092e00346f081c5038237c46f18dfd1bca0ad4378807d01b61cda006c5ef1bfe17d46fa84971a6a16240068dfc8b13032c11a81eb1bce37bc2c486030675162669a8def048a37b41e1813b8b123792006cdf509fe37fc2e981ab05fe04ec3a587d10842108c036800d0022444c15a82af26de37c29f3c0cb23394f9669a81ab03d6379c01d90d927ca37c40e281c31bca378495a8dfd01b613cc03890f302714f966f281f31bd634d40f590d91bce00ec06d80710e4a1e6439ec73d277943666f382452779105620a88339bf605746f244159bca032c0a88de11bde10549e28de8882b03349f281511bc237bc36893e71bea036c0d58059038a37c415a81c11bc601f43e5912521b21054217845d1066107a20ac545082a150a9f3c457245e422c2a2854307ca15b427650d98ba6176486c8df4a7cb12646fe53c5863a4f129f1c497091a124c6fa8df91bee4f76229907c884313fc210505d85fe25dc6f582af00fe032c11a81eb1bce08ec69a905d092e17d46fa45899a6a036c6f881ab019601642c482ff115e25dc11d8de71bd617d42f782451bea37fc6f68497270a1c8478b843921a719846fc45899a6a036c6f880cd198a48746f382451bda37bc32c8dff21a637d42fa8588a1a706ac15a849711e2434c725807f001a37ac21185d325e1487669a80db019607ac99892e71bea174c2f78dff092e48749568df2a7b70ccc6f153d992ee01fc6f553d585fe08d29e9c8f11bc14f3e2f78031156e24729c0c2af1bfe0a8c6f685ef27014dbe9b78deaa79b0a9c15a8ded1bfe03ac24f918ea79725dc6f55355a6aa37929e2c235005a05129e1c2b925da08ec9bd8de6a7830a949dec6591bd94ba62e982bf1bd60ae46f682c71bfe016c15092e9100e4eee32193b58de237f209ec009001604f2995c22d0e8e4caa540c29504ce091454053b3876a204c3b1913b0f660bfc18e9225236237841a28de302a2444c89680ef270d4ebe0d781b1275737841928df0a7530a8c13382d8968b04145a2538181d637e49d48d3501d637e46f293811bd202ec9d78df5275608da9d7cde51a6a03ac6fc80d311e2350a9d5c031017a10b29d4c48709124e866fb89531be94e0603f82ab04824e0482e539f82a24a929c8c4ff254941e62459078a71f11546fc538b868a4e1e0bf817ca70b01fc15687caa70312249bec487091a37d46fb8dff0bda254a9bdc2411bde0c746f4537980c6331471a80711bce00d40f5803d00660f7c6f9537783764dc66f7831d1bc14dae32c8dfe9bb306f40dc8dd91bc115de2bb84aaa54b05246f049c7892a37f2419c3d31be51f6e06f80748f6b03942554795887234d22a5c2c3094611ac018854b04c623ec12e478ba09637a40f580e50fb61fa44199125100e125c02f8439095615dc2e992f125ce37ac16292e91be206ec6f082390c830c746f745778872125c42084210c8215dc6fe43878c320a8c03f92a504ce1e2c3c287b50f2a1cc44e3838705b54c8e1579322875b0adc176827901864dac6f48de70d121a1480380cd094612846ff8df50bfa37f490585d9075a37c43788ae7048234d29b7c97726db0c5c6f7536ba5e2180c1a18deea6d301fca0852a185fe46a66f5918da542378a852c2431a69412e69a85d581ca0acc1218281887225ca0eec2a500ba42442ea90e303ba078c6f382651bd60a0494f90a506b246a2729c1bf1bf90876000800b043923b66f0866d23191906003800d05520394244805f0e721fc43da84ab11da18fc32085d30bb237a47298dfc9ccb4bc46f54e5381ca0aa43788df1058a34d49738733048a379a476c55d07ae0f4c6618cc70c5223b26ecd2a31bc517ae0d581468bcb17ac2f241a988a20e2a049c375012606a24ebd20b01a127464e88dcb0872412a4e8c431086a37620c2c1851cc9272e4cd89d113ad266e4cd89ca82b705540ad815d1ca544b606d912ca6bf268c50a811315e94d762b5938ea6b311e49abc46d1bed1be625286f90bf600c421653558912163421b84aaa6731a5c173834326714bee03f92faa6734ce49a8c6e3267b19842ce5339941e348434b869b0a814ae624c881290c70bfc43151fd82a233b26c2c6971b0947be28386e30b32283a6afc0df23f9283e6af86970d36283c28485131741283e34b8a0f23dd2ade252842c941f14345db4a0ba5e24bb414e49c7855e4ae24e2d11721a6267e008841c933727144e341fb83f628ca4c3c987133607540e68a0a93372adc0e58a0e930f267c4cd81d1130d3006084817c97d730045f5837b18514c9e09a8b4ea61315745c54e69803a00c420544d1897614342684223844639a28f2c083010e4792980c5350e094bee156911288fb157c23e52bf9ece054478652b3829a3a82708c3831c210d9e17983669cc7021c04282f3211d384e7098e629abb157c6ae52af87121c6a0c1c18303b10d96043808506da0d928ccc861233234ea953c8e30e0e093c46942fd806200bc17e529d8c6a4712946c5710de5)))) (q (q (ReplayFast.packedGroup 6 0x1ce48488755224a1f842eb85db1a7605ac2098467069213dc30b91948b5f12140818de3015216ba320c1b91bf917de2bd84931bd6121405e81b71be202ac6f481031bc602a4013849d226a37d46ff85af9bfa17640dc93688af7037c6fc93db1a69124e0db8df1092637bc18c85ea8927040c6f1807d015212140558de900ba02cc3aa80ef005a37f43858d3a836f040c6f18105036e1d541bc80ef005a37f469d83470925073e6fe8495156e37d20dbc02f020a041c0e781031bc606dc03e80a9015637a402e8251016637f4662848b092a37d42fb938f266509460108027001a034c06f80d1093e37e20e7c1031bc606dc1bc810501de0084013802d001a37fc12880d301be03446fc849d093637d46fe8df70de2073c3ef8865092719046f541cf9bfa02943aa880502d615ec0e78de484a337fc12881031bc601f405481b7015637a402e8255227643b401784930bb237d44a98429266237dc22892cb1bf1124e1bc80ab1bd20414081802d001a19046f591ff0e75095624b84932741094600682510d7a051a128c5d31bfe040c6f181b706f202ac6f48107020a02a400d802d198a1a3c2d786411bd60da40f183470ea6094412a82650c3237dc3c493690426379c1018dfd0dfe1bc46064789805e1214235475381de1e243aa816c8c83098c9a0825c81571904055470b868a098a27cc00d028d02ae0168234815302a4150802d046a02a40558dff056a4872055c0a9054200b48ce40a985420084013802d001a37a415282ab1bda37ac054919104b902a66f482ab1bd60a840168263056637fc2518df7094a37d41eb8dfd00420aac6f582a51bda0ac46f880ab015203bc017801b004e0d1417c835d06a6378c69d875309f2379c0ef870b007634d29e0c1bf0bd60c646f8457980b20194283848b01be003466287cb0e42420c9ac866d01120f8c250842d0af2051c2f3801b0996301a2bcc0590b0e037c006857909e64ef60a18de0a6f700c44a9842926f637da9bec1b320f14dee22892cca66311548ec532b856613fc2ec932aa573123424b84931bf237d46fb8089109945960a881af01de000c95a938722c939960dd872100b6037c9c28deb0e3a002440982b11bd217bc97840118376016c06f81510e96475438e87210f8e1d0c09b8009002247346ff86f91bea122442093850ba639928eac0df198a420c6f983df00e610bc21c8df50bea10a23a5c1bb00b6037c0008007000600ec09b8de70e961d1497687d10ba621046fa85fb1bfe473624682b50f9543ce7298df090c700340a1437f84860dfa3b6c3d3092e10cc2e9841f0fa21c9c219803d1bca1c3606d84bd82ba01ca157c2af084306cc6f242af8872037c24b805f055e01fc05988130e72421c38e87d1097a10842ec8de925da21f46f382ff007601d49e18de109fe267c185442180fe0abc24b84bd00be037c89d90ed0e721f4421c800d0e1a10846f093c31bd2218c0a344bd80be037c39c87d1087200342e9870d084237840a1814705ee041c9bd91cd10f2379a129c2af04a510969788de8882b01fc13390e2801b34d400684251bf24ae46fa80cd088610fc9e28dfa8273420c6f9400d884a37e400692b926f9003669a8de5084a37e406f800d1bd204e403e80010012378c0e081c31bc237c40a8876d097906ae39387f1183104e60068de9082a37fc9e084151bfe10946fc80df027200346f481ab0e5e090c9de4415884a37e406f92b91bea00346f4805d0356033420a82b30f961c848418df310670f6c8ea4225a6d637b206fc0df1a6904e669a85d3257237d42128df9019a04e44198427250a0f6c10fd2cd1bed04e60068de90562089410f8df1279e43cc09c48338ba64ae46fa80cd27d220cc8e08df2906720cc2128df9001a37a402e81ab007a420c998871d04421d0c409807d0012378c09b81c11bc14fa695c84571be94ae62128df9001a37a402e81ab257237840e281c11be2378c6fe8de5056201f40718d35087241e29f2c43123c54ae647884251bf2379424480e31a8634d2434c495257237d2212cd35001a37a402e81ab10d237c40e281c3279e37946f08de3256a37f406d807d27ca4fa46fa92b90cc210946f68df3054a090c01e9108a57312642488dff257237da9f4c8691be2070c6f1807d1bfa07146f093cf001a37a40d5849509fe309409d53e5885e116c22a8df31bea00f43b6829890d321a409d52b987c60e2a434d3e51bc2379406d81c11bc601f46fe800d1bd2090c0068de9056201740d5865710d237fc95c8792a7cb4f9420a93e78cae37fa9f2c00d1bd24f94121813aa7cb00346f481ab278e4f6e06e813aa1e743cc03b53cf838a37940a88de0a78b48bc6f95331906600346f4805d0356442403e8de30382070c998536fa5d6098a998c8ed1be14b6e2298e76a0bb037469a473d81ba38d209cc1c5038637949ed8de0801b003406593c51bdd00360068de10e7a37fc09c905d1bc948769b68df0a1b317d411b41398e7a37fc6f0800d0356032c69a84151bca036c09c8dfb21b24b6c843872300ee01c421d803b1bea4cc46f3473da7ce379469a8de102a204e49f28dfa827334d400680db02a248746ff93e703d607cc6f38deb007601c438e87250e861e6409c873d1be104e60d581c3279e4ad409c521d9a6a05449f1936f007648746f3536f82a2) (ReplayFast.packedGroup 6 0x37f2086c0491bfe01746f081b500fa02946fa805b01521214251849f0e7237dc6fe8df90fa20432085c0491bfe01746f081b500fa02946fa805b015237b482e82dd0e721f4408584a3093e37dc6fe8df9021b0f5c27f87950839042e0528df500ba378400680491bfe37b40858dfd09fe009c01080d120ba06d4054807d00b60b7439c880918721bbc2bf410ba0ba01246ff80691bd201746f080a51bea0b246f88303138e05b2024c0691bd201746f081b5014a37d405485d9092e01240858ded20ba043469a830304ba37c2085c049014a37d40348de900ba378415b82bb1bd637c40f18303265637f2024c0a51bea01a46f485d900ba37840778021004e0034085804901a6037c82e80c901a237e46f68303093637c46f78dfd1bee0f0c8dd9198809302946fa849700d237a42ec805d1bc206d403e805b015244ec39c90ed0fa2043409c8ded214a012469a8013000a108c09a9108827301746f080691bd204346f783031be202946fa8497036a02a403e805b2276201c08585d9001a0c02086c0a5027237d2085c0a51bea125c0348de90bb201740b38de1036a01f402d80a901de330c66382ff05ee043425c80c922761ce4889912b045643b43e88501214a08b400981df03ca107c3be806f049503260528df500ba37840778021004e003406980df01a237e424d8dfd1a7a37da034c02d021601a482e80c91bd901a608582dd005a01a40b642dd814a271c6fa410b805a042c1628255a6da08d2085c57b1be217bc08580a51bea37fc09cc497027105b60528df5027301746f0807d036a03bc05488f12255042e0528df51bfe125c02e8de1036a01f402d80a901de0bfc0818ded20ba25dc3988deb0ea20d1c0b64107893a37e2052c05d1bc20d2402e8de1014a09546f48def060637c469a8139020e174c17f805b015200bc00d8021004e0034662825d05ba37b442683c31bf20ebc1d380df0dde1ae417c85e70bda1a3c6ff810b1bc601f439b42dd8152417409c81070ba634d412193691bd601746f080a5060637c417f81dd05ba01f41d9918c85bb41740ee82dd00164ff43cb425d85760b046f68deb20ba090c9b442558bea041a09cc107027237e424685ed1bfd04e6017848523b504266f892b71bd5041e017842d00ba378405480ef005e1214250849d1bfa37dc6fc81bd0102037c083911704aa10a2083c49d1bf2037c02e8de100b612146fe81bd015212846fb808110261c74052802f026a13cc2148dfb089e37cc8418d34814b02946fe805d1bc212140de849d1bf2037c07780a9094237dc04091130157162469a40a5805e422c02e825d210e1c8c69a80a51bd202ac6f684551bf2042482e90830cf237ca055c02d001a02ac15c8106814b34d412e90870e461d24876842f01520da409c8ded014a02aa09cc05d08ae1154228866d027237e21a9c35300e90da6121837f06a70014113425d80ba378412e8349837a37f212ec05d1bc203bc09b82559a6a042622b866c815701746f0805b015200bc08482b905760adc6f48df11bd606ec03f80ab0f96037c8ed8df8839f1d1c39d410980ba378405480ef005e0084013800d198a03440698d351bca05440d781372226421c03e80010e46378c0398109021610bc8424107a57237fc2fd823682070ae401693d481571dd48dc873a80d30bfc11c405d815601746ff82c71bd201a41618deb057a37b4852919705fe13e2034c0ab00ba37fc0818de3059237c41618deb068e073c07783490ee501760e780ab0206378c03e8107020a02a4662825d1bda0ae41a9806900ba17c46fa405d9bd2017424b873101be434a034c3530ee602ac12e8ded057237a402e81031bc60aec6f882b71bd60d1c0f1810506d2073c03e80a904aa1cc42098df50bb2012469a8069139d104e05580cf005e10b21a9c1031bc602ac12e8ded057637c415b8deb068e073c07783498ea205b212ec25d1bd237bc18e84f884bb4294017825d091a125c6fc93311be9097682e8d35039e040c6f1807d015202ac067802f001a09746fa85d923fe08aa12ec42d2116174c217872e839f040c0dcc6411bc506de6fb85d312a502ae0e780270042003420980d101a606dc6f880ab1bd201740818de300fa02a4077802f005a37f40dc846b1bee124497080b322761e4c3aa90ed1a760d141318deb232e0bfc1d383b305c60b746f641cf8826040c6f1807d020e0414054802f198a073c6fa908508a2115422b8df31bf234d46fd8de5035a15e46fe41cf804e0084006841301a2034c0db8df1015637a402e81031bc601f405480ef039e37fc85284971bda37940d68def016647d43aa834502d9073e01384130042003406881b71be2041c0828cc50bca073c6f5864f020a041c2f2802f005a1bec347826304ba16e41a982e90c6a172414f41cf805e040c08281070826009c010800d01a233140558de90bca073c06981b71be201746f1807d015203bc6fe81b901661ce43aa88050fc20d242358df6869306e46618cc707ae34ec233816b0692186c30b856505a61bbc839857e882706dc6f880ab1bd2040c08280bd0af6124c20990a51bda37bc8fa83c3211e0bb2209c103020e104c6fa84a10aad104e2fb8df9015637a42bd84931bd6078c242805d0206378c03e80a901de330c66385af1bfe128c6fe8df703721e541eb80b30f96)) (q (ReplayFast.packedGroup 6 0x4f040de8de081df186403f92f680bb34d40778def0482379c09d8df901be37b4008806500b200348c9805d097e128425283c31be637f46fb8dff1bca37c421f8081056606c483c40ef827637e406f8ded00220194083800d1bde03d48c980ef090a12842528de71bfa37dc6ff81df01024cec15990ed04a6424207acdef027637e406f8ded002201940838d3500b200346f5807f055650343ba90ed043e03d40688485227637f4129d3c12652378207acdeb0112238407a8df6843f37ac03f80df1a6a016415e82bb1bfe37c487991cc81eb17b46ff861911c503be09d8df91bda0044032800d232612fc250821e802319840088df51a6a00346fc80f51bee03bc6f58087231e37a432c8dff259a0acc14084bf0482379a077cdf5020e34d46fc80f51bee46143e790ed04a603bc6f482ab0e760a7438882ff0bd63782077cdf5020e34d46fc80f51bee46143e487dd0022003407788651bfd094e07a8df71bea34d46fc8439002200341298de905723cfc077918f0c0a25846ff4253820e34d48c287c90f0a078c15587110cb237fc8798253057645ba157c30325490a762448d3501be01646f783c31be243cc18193850eea1cea07ac011001a02248c78de91bf237d469a86591bfe0acc14082411bce03d41738cd705c503d669a86591bfe37e415982810482379c17c805d856e4d92008cdf5020e34d466283450dce1bac00883530cb219846ff8df906fe37a407a8a0b053a17cc30285ff082637dc6fe82af1bd60eb402e868e882734d406f9185224a1fac2368df3080a137c9aa8dfa86ff34d415982810482379c13c82f8850334d406f828086a70b9c008429d92ee437414e434782da3792008c1070cb237fc69a86611bf210e406f8fe9090a0164009800d06a637a41a38de71bde0f0c6f28df1002206c44bb939f1bd63c5c390938486a734d421c8485056637bc1e18de51be237f460c86f123161fba1a3d0e725d90d166fa8cc5068e3fa432e8344868f197469a8cc50cb219846ff8df90dda09ec17cc2f91bd50d169008dee863f10e43ed4107820e434a185d39f1bc9041e32c8dff020e37a42ec8df50ba60c2c9428df708da435c6f9430b88aa11446f985d312a64d646fc430188a237cc22b8dfb1a6a10842bc4107a1a6174c9788deb001a19646ff82b91e7e041c6fa8d3505f30abc6fe41078572092c08341f783ee08da16ed37127210ab600f846a84bb37d46f482a500be037c2428013001a412c6ff84a31bee37f404083d70f2a108489d88130f9643b438e9125083a4e4417f83531a6909566fe805f01be12140f581f31bce37ac15184151bb209460de81bf2755092e9bd90d883cb037c16282bf058e37c46f58dff037601fc8e640199bde07946f682b9055a01fc0e793af01b60bfc006831d002237846fc80191c964bec95a8085109a247200cc0eb0572003424292b9231e00646ff41e5855a093403f81cf275e036c17f8059001a0b2c0f282451bde379c18e93b303d63784125825504a201ca12ac48500c6004c01a803d1be62ac433c8df7091e37d2125c3b50e3a092c3d783452449094621788691bf9092e009800d0e3a1c8c3d78769236244b49c38de283cb073c9d782ff1bda4174009800d26da37c41da824b03ca37bc18e831f062637849bc916525dd092e6f88deb010a378c875834711a507960e793af05fe4174009834505e648943d887b30e42443c9bc83291bc1073e0a89370835321f46f280eb1bf205b66f7801185fe0c7418b831f062637840088df0827b090c152905d00260034390877500ee0da433682ff029104e66f081bb11d9040e24b8dfb0552417421d81031bd601fc0868de9214a25ca086cdfb0876441c42a8df1063a378433684f503762712081c2a920ba040c97890a51bd1040e21d8973084903be16385ef1e7d03261ed81a88153004c43140a585720952034c1b325c100660098029003200ac0448df7091e37d42f68455266901761898dee802702946fa89c71bfa00b40348de902060b149ea80691bd2040c162805d1bc206f40528df509fe004c6f180a901de0324895807f1bd6042e1ae8e08819300b4064410380d237a40168df10206042c82e8ded0572032606485d3046d042e6f880a51bea03bc02e8de102060c2c3a280691bd206f427f805b015244ac9c28deb057e042a081c0691bd2040c6f6905d05fe01746f081bd005a08e4974823480d301746f08069060605b46f8406980d237b40528df5021a37fc2ec813900ba37840de84ff015203bc064813d225505b60348ded014a37d40868dff0bb204e400682ff1bde0f0c1d78f05068104e60528df500ba378407782b7057637ac6f88303039e0c2a086c0691bda0af4085810d1bc9042e0098de3005a01fc0858dea821b01a46f682bd04a201746f081bd014a37d427f80a901de445c0a88d3480d301a469a40498bb242940244069a0ba01746f081bd014a37d427f80131bc602a40168243009217646ff806900fe37ac161810b82f6098a034c05d1bc202a40de80a51bea13fc0778589222d012691a89510845004e0528df500ba378402d80a900fa06d40348de9009237b4085905d0ba637f427f84950e721f442118013214a4242024c0491bfe01746f0807d014a37d40548021004e003415e8251021a03440758d351bca37e40a88489206e) (q (ReplayFast.packedGroup 6 0x2a46f08df11a6a09140328de906062342032d3d9009337c40248de900ca01f46f180811bee01fc6f58cc525e237bc2f486bd06261534347406585fe02a46f081bb0022034c69a805910261f2c3b1874500ca02ae0548de1037600440698d3500b2004c0068df901d637946f68333076a43546f1938b2259019600884a701da0d1c69a404985fe02a46f08df10376004406980bd1a6a016402493c72812090c6f38ded01d637e4007c00910261f2c889871d0eea000c007908300e608b46f984390ba601768e08df4801300440758df9015237840698d3500fe00246f58137097e421c6f987232105012605480ab1bc10066221815d00ed004603a80651bf2037c0248df5002200646f482a51a6a090c82e805d1be600f421f8733043a02040db405d81be01246fa8011003237a41528d350486417402c83db00ba1f2c0408df7015e174c10e80f5885e41f2057c0491bea02046fb84a1238101760248df5015e422c05780df009237d469a8011003237a4121905d094237dc04084290ba601740ee8df0815f34d400880191bd2090c0328df90e4202bc6f980491bea10bc227813c815f00f421f87da80cb195c05780491bea040c07a8df71bfe01246fa849d001a019408390f3256e37ac30c80191bd2037c00882a51a6a090c3bd940c820f03d46fb8081009237d424e80df00ca004400c8de9054a34d4121905d001a041c9b4805d0211041e0248df5015e040e2e98e7680bb037c00880191bd20a9469a824320ba004c006805d045502be02480ae81eb0124077cdf508aa41f206fcdfd002200646f482a520ba34d412180a901be04e46f880491bea0194006848b093212446fc8dff1bee0b2488d40df809237d4032800d27c637fc6fe848b092237e46fb84532236192494240c18bda4b4a024c04900eb004c006814306923782024c013001a050c03a8df927ce004400c8de91bc20a9482e849711e2012203ac411002200646f482a51a6a090c82e800d0baa097421c84891bfe01d46f58087058603440308de1069221d402c88130f961ccc8e3871d0eea001403b8135044d01d600c8de91a6a004412185d51bfe104412e80751be20b2406083491bc2481404281b8818300646f481e300fe122469a843900220a94121905d00b2004c00688130f96471c38e877500ee089c09a93bc80eb00646f481e300fe122469a8011054a090c82e80590026003472987cb0eea089c02ec30327790066008905d1a6a017415082c7057e0b146ff8deb1be200646fc848d01be37d421c80751bce1e2c06085d32775030669a801120ba017415082c71bfe0afc6f580191bf2037c6fa843900ea379c16580c1091a01fc6f7810d0da22aac30840df818200646fc805d019e19e42fa8df3250a4d5a060c05d058e37fc00880191bf20afc6f5807f058a37c415080c120ba34d421780751bce040c06f813b1be9037e217848d20ba34d406f85d310aa03d40f580631a6a004c01a803d006637cc1fe821481bf037c07741038022017415082bf1bd600646fc807f027637d4083810282770c046fe41039be634d40088def20ba01741638dff057e37ac21780751bce00646fc848d00b20f4c0818855063a37840f2912511e21072081cd3500b2004c00685d31082050c89281e51bc1006602e82bf1bd60b1c6ff801120ba34d400c842f00ea379c6f7845508be116c6fa8dfb1be61db408140af88aa37d203ac03b048a01d439287992751006600c91831be9006600c80af194a37da057c05d057e37ac1638dff0032125c1628df10022417469a8059015e0e1c6f341079a6a09146f380af83d64ab200ccd351be610d4057805d057e37ac00882cb003221545408de6803334d402e82bf1bd60b146f880191bc903d69bb8732815f01741638dff092e0afc6f5807f058a37c4150801120ba34d42e9822f01ea37dc6528df3007a0f4c21a80af245103d66ff8deb00fe0b2c69a861907ae02bc56184351be64ab46f3829504ce2a2a057c5d3092e417469a8059002600341228de7255a37cc21a841f224a050c3e581bb1bc10176031800d00ba37e488d8df701ea02bc6fa40f580ba37e4031800d093a034401585f508aa483a057cdfd00ba37e40088013001a195c6ff80af05520f5c247808120ba34d402c8013001a1f2c89280f510c20b7421140f58552417469a805924661c74009800d0ba64b9c6f38e351bca073c9cf40af84a206f4952405d802234d40578df5091201742e985ef1bfe0aa406f80ef048a379c6f7878b220e190c9da8df081df417469a831f006a001c01e803b108237cc6f387cf0b9e07ac3cc919f0425037e2448d350872417438e87270f8e1fc42bb405d815e37d40088d35001a4b9c6f38245046e095479f40119bda004409d8df900ba37a415c80af8bea092a02ec13b1bf237b40088065001a03d402e848d090e37fc6fb82bd0112034202ecded26d637b4083805d1bd60aac09d8df901be34d402c80af00fe1f2c3ba873b05fe03d40088065002600340778df70112034415d82af1be103be6f6810700ba37ac155813b1bf2037c69a805901de02be07a805d1bd6078c6f78ded00220194083800d015e43cc15d83c301a2196417680891bfe09946fb8619264503d602e8deb055634d46f7813b1bf2037c6f68011020e016424284a1094a37f46fb8dff01de) (ReplayFast.packedGroup 6 0xfd4373897d178616944ae881d0fb20f4c2cc84a71756145c82d43d38c662ef41d68b9112fa2f0c2d2895d1036213c28390cc875b0f4c1d643fd9e0616f21d6cbcb0c1e2f241fe881b109e498c28383ac87fb18145e1860b177a16941d6853516762e7a1e9c60f17920eb45d586a30a6a2e7c283897d1786182c5de85a50d86212440b8b3a875b12c42b38598870f21fc551437f97961a7c59386c286d318d41b6832f06a72e7c1a4c69b25150cbe5e5926310921fd42b0832f1d9d0d1e0e59065229640221a2c06f15450cbe1f983f9065e2e42199c32d17550cbe3058bbc865b0c145e4851b137d0c769048cb6862716942ee43058c1e2e44182830b8c122ef2182cbab0c062f0c20c85a507ea257440e87d9154626fc181c51917f90c06291854885f304d4701407580ea413a176c4c3229a46d216ed2bf1b650b1e7b98f1902a23702161c6270c5e2c6215fc6bb065a42ec19842bd8d261a5462142b78a8212c42a142b38c62494a157c2af0a2e269a157c2af0a36149c61f42af93b214344ed42ab9c363b3462089e90a3231aa14ec4e321310a0617e83e684ef088409a830c84bb014c271909b024d09561978331058a07da129cf591de605446ce42518b4a2cea125c69524c908d6352822f8d22450a116c6d905e21de2115c3812492498c43388530b0a1f0480442298c764c32113c509002108961c086f6843f0b8c003421d8422085431a916c83eb15747f041f3835e07620f2c1570b25078e0458269117107761f3908a839f2e340ddc3f9170d06e655e81b907e62b020dcc3f9157906de13682691f1106c65168b9d022626f20d4d1a50e0105b6220837d225e1c320afc1a50096068a09ec7c50cde16f209dc73505a60d82007c371001d04e61f38428826f253c7b7410d979e2f42085c51f196d0426084810b1b0209047ab410b848a08fc6bf41099e9e35f41218f4c820f18d449d410384ee16fa077c66f20dd03b60e591bc81bf1b240af871710a102ae017801f0241026e04d80ab0a4e14b463540b19ec631da057c6e9078d02ae04d8c870136148463940a7814e27fc4f8850913f102a62be8708814f029c35589e8814f147c60440a58d0a1a34197409386e60f2203ac9d1087e374a033c6b719ce0cba032c4c30d3e49e4276850707de1f9202ec38905e204d428d90b28093093c70740358a1a004200cc54509d1004e893819e802312ec1fc8561099d003e31a8f84801b0dbc34d921280171a2c341832c8013266c4e5838307122732003c3730795001607192068007001417f80071bd202a46f080030022002486e8de727024f2a004c00300120042002c00300220014004cded01da0aa49f34005800e37a400180a91bc200440058df1000a37ac9c08de703d60292002c00b1be2001c6f480050152378469a8de502a20044069801303e600246f19101006a00ec6f38279041d002e00880eb1bf2001c6f480050152378469a8de502a2000c05880ad01a60ad43a58dff00e21c7473293b680134b6494f856b0125001e0038002800b000c0028de9000f0a941598224800b379400180b1002202d469a800d000a37c415393cd1bda37e40b6805c800b000c05880068007000c002801101da00246fb89c701dd00262488dfc800b000c4e38df5002202f405d800d01d64ae46fc8dff090e37dc1f191d28007002c0028de90006001e9b680a91bc2004406980bb1a6a08ec86f8de7048a37b407585f51bf237946fa93d31a85000e0548de11a6a162403a800b000a37a400380a91bc200440698d3500b24424001803b2226379c17f8102800f01fc03e8deb0216378a002c0a91bc234d42c480070022034c0048ded001e0ecc8ba80070022034c69a807100ea0004002400f800e002c0548de1001e0d24002c0091bda001c0548de10022034c05e8d3500b2204c3e59109184a1c743ba800500ee08a421784190ba610ac6fa400f8152378400880d31a6a01fc03e80a71bd6378c18290f48013001c00580a91bc200440698d351bca06bc87a8def05fe0f0c004807f00fa46a2004c0a91bc200446f281af01d637e406980bd1a6a016440991090e3a00f403b8019001e37ca003c00b0152378400880d3017a34d402c8243048237b46f38def01d60f0c6fc8de502a206bc00488130f961c748929083009237cc00380032226088442088331be900260548de11bca06bc69a815100fe01f495080088093004406980bd1a6a420c0398df30886003e21c8dfb245e37d2005c0a91bc2004406980bd1a6a01646f881bb001637b40758df91bca05440248de9060650240078de68093002c6f680491be2017669a90dd1bce00ec00881a9015237846f2815101d637e40dd80d300b245144bb81f51bd617cc9c2872123a9002e0248d350016091412180df1bce07ac6f4400b8022034c69a8059015237846f881bb00161f2c3ba874510261d8c38e8049017a01946f980af1bd20c0c9e3822b06d202ac2e98067063e0172057c0491a6a02bc01d8de7020707ac00880bb046902be02480a91bc237c40dd8d3500b20044069800b00260034185910880cb34d401e80ae801701246f880a91bc2004405d807f0002002c6f580651bce07b406f80af0e3a43fc08188af1bd1040e181822681bf004405d8d35048608d46f440af8022034c69a8013001a0c2c03840658092)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15f22bdc6350af5178e2b4925e8bb701ec61945d581d248b22dcc635184516de34a88ea8b5f15bc92c42df86e20b7a2d6c6271285165631692908b270e64935458f8ae23dd22c4d3f127ad16160a78dc48afb1a7c2d6457b86e23ad22bcc2af268d15de3138f3c8a930bd42db444d889a47420c1c0512189035e06b818287cf04840928053223903e60da80f8865300bc0a2832306520f9a296c04f07ba10221e0c3c10dd9148634287708a0b06fc378873680eb01d44e8843b086e10cc6e4407580ea1414220843d1ba1141682184431b8d01d603a90448a074e7481145018ada14dc2cc44f98d061a2c09c44c1823e0474207442d858a08ea1fec5a50a1a0ff2199c3db220904562ae83f90a3e3eba006c305179200345da8bab0a2604545e5857509810456216830517922eac0068bb50a260ccc08a8b8109f22dbc98e811517020de41bd8efe89f300345da811517020c145e483331756144c35186c310a220442ca88490fea1d6485780c316b625bc7fc8a2f06f21c04342926f0a9e059c2b4923b250e2e7a260c30517920ccc0068bb5022a2e04931886710a20e044088b6f27363ddc0618b9f255628ba10ec21d053d0cce08a8b81001a0ccc5da44b99d861b22246d2c318350e1e2ba9058866707544df432d8c6a43da185c37b083d0c2635884190b4a08842f040df826a037a116c6af061104560068bb5022a2ef43058b91095208b45e58115177a18245e4800d176a182c5c88529085a38ac850422d822a2ef42ff8bc3045a18244408bc916b62a8c35086c5108e1e6c381837907220c245b7422d822a2ef43058115177a17fc5e18bab0d5a0cb431c8b91083208b45e490cd109e209c2f189671ffe2d6a116c30b022b0ccc349842d001a2ed408a8bc9175608b45e58575091a2bfc3178dd6845b04545e4897d1786433442488170b4a259c5ad8bab0d461a4c116838715fd08b625c889d045a0e445b74115975600345da8115145e26fc0e6860317861304349842d209a35d45e585750c1e493c8678b910c5e203c57f87ff09724322260c6031786361c216860f07a62e4225cc4bb09710e5e2ba92ae822b10b40068bb506e60e5c5d5832d0aea2f2c4be89670ad62f0c5ad92810d5e2ef408a863515fe38746c384c125a22f2208ac5a50d261abc2b581151f0a25fc5e48b9f1b0e2dbc25d82f127be43321cbc397175513de3228880891b123425fc37911390e5e0bf83b3001a2ed419684bf06f20e5c5e4848d0722361c27b8625241243dc08b8b9e89ef00345da842d1ae113063178cb6891b219c5e5439786e60e5c31a8114890f04d42434397801a0cb470e8b6f097e0de42168bb5072e2f2c24686f6872f12fc1cb8b5b05e226fc25f839716b60de40068bb5216e1e743d08817100242a433984bb173e4a343078bbd12ba2e4225fc373001a2ed444e83c91c3a2dbc260833716b626fc09a84be89830cb444e8e1d1b0e10b45e486a3063912fe24388c1179512e60078b9e894318d4173821d1d690ff61fe939689270884124411789761a8c28f855b0d863d84424884710a21fd43fe881109a24e5c28284c10b1e011c0d7814b022e038c39f91ae891b2bfc5e58d7510d621b47f7884b177a498c3048bc8890f0e24178871488af156c281442d801a15745da442590fe32f48ac442183aa14849cd441f85e242da20ac53709d1104e990814109d10eb60e59008868f15844bc43458d223932197c5a522ed074e34c938c8393146c992400d801a03b62b3859a801b00344be8bc3075a2e4428389bf01da2e7c29b8bab179210641979065109e1f5c0e48aa3068601bc6db8449250a11b46dc41c981da2e7c29b8bc9137e00345d5897d17860eb45c884190d46141c1a2872c81db26fc283800d12fa2f0c1d68b9107e62eac80084190ff21f5c5fe8aa2801b26fc6ba83ad172203b42098347173e0034517856503a607245e441d39aea03b42098347173e00341d681d317210d1e5e583ad1722149420a8bc90a920d1c0488bbc882b0eb45c885250ac20fcc34a8d7501da104c34b8b25145e044c84992090ace23ea209c0c3075a2e4431286e70c6618d45de83f524be2e7c2b0852520aa38748a3437f8ace1bb21b4c6d1270503b65b780ed17020dfc1b444118c6a42321bfc32f179215642b08d55173d0da60768b81065e2f246ba83ad172207263048603177a0f4c5e140ed979635d41c081c917860da45e4837f01da28ba1e9c6930b4a18b483f895c81db18245de86930c5a03b21bfcbc306d22f242b78bc31aea18241d68b91177a1a4c2d2862d12ba206c41e8561173e497c29b918886d32f2c1d68b910d8214bc93183471092024440b8bbd06a716944ae41d38a5e0d1a0e4c5d3075a07243018bc883932f2c1c08b91125224b434f852f10ce20e4361849910a61f0498e915703a6072415492f6868f28bc5e5869f1aea159418e8bcb065e2e041b48b6f145e2eac1a389be865f0eb45c8841106a615b45cf8523065d0d4e1a983ad26990d4e1a98a2f08222f2c6ba837f0d22498c42583d286a710445e5859b0a0e0d4a208c567125624bc2ce84af096a3e5432b870287a715943e292090c5a423434c8bbc86a71bbc1bf86c1075a2e441b98091177a15241a9437f875a2e443198635177a2bfc1fa83d306fe212440b92ce87a70eb45c88633177a) (ReplayFast.packedGroup 6 0x132e0ff8fea84970af41258521171a132c3ef873b0b321fbe49e8c508b3318b42cc44cb8d66482c34b870112fa19ac0e1817d09960baa335c947200e154a290c521170d166628484bb024e396a290c2bd049614842b58b8d1716156c93f81270c0618b42cc87c510321fdc113887f03724f222ccc62d0ab6049c8448b1e8a4300542b586b326261c0498781c326ba25a42a984c921f5092e5b182bd0496310c31685210cd61d243f7801512aa159c4be89670b3231145e984b5095e16941788f951cda1c0c342867b188e18e43298947211a059c97e8b1c8cd714843168805106514863168c490cd61d2479c884910c235ec29048618ace25f462290cd0a0e166a335cc49182e18b4623866b106732443f7cc411892049c6b88c3e8cd725543f7897d0ffe03dc6228bd3163a0bc41bd8e49049e20ca2dbc2bd1af615842db866b18a6319425d85ac909b1d048df809c908718c46024833a4622122335c62d0cd5201600a83730ad64c4c4b487ef0dda197c25a84af1f2a2532113cc57044e313a125cb8d0c5a15844be824a9003497437e47ff802a1aec38083a5261d1fbe00a93130cfe19ec9ae930e8b6f317c62e85610c5216da3efc5630ab629423e7d2190aa51cee1fc8a7918b116662a185988cd7049c3e28cb7103219a459d45b7824e16da063c56107f2031c334866b1d7a025a39bc3471135128629384a08a43049c3e2884b219a1482388c2631e6e0b0437f45b78b6e31321b0c36127a1162643f820305a20d861b0881e8a9725f4308452192fa3112250c3471dd50ff61b883ce84972e4c5c38b8f039e2e341fe8b88841f027c45b804b09d905561b788ab2355053e62483f918bd049e36b800c824713fc5c4401196763c0c008411b8e761cda06fcd9b0cf61a141c8870306d6236c66785670a96153a05bcb450285018e28d80de808b12ec1254015802a2322012d0251f961764819402386e60f3a00ac0151c71008611f8cac802f360c6df858b1b75005600a8045096200841b882e70c6a0d2400b81550b12018c4b4891e802f01143058371016e005c2b79103094100863058127096215b42b7811b002e0094206802304260084091891f11ce3a1474484790005018e031814f041e353411f8d4e841f09041228e8c824f049c290801700420484011820f008a182c32e88e7124a247c66992011d05148600b8021024e0484011820f0962182c473814f0f9e247a093c045016e008400b8925024e449c7114155808a0dc400b802324464e520a7c0631cfe352c1218e8080c303dc8934045808a453c03041118ad249ca030c11100c1045695d8e9e80c30184290814f1b3204543f78db0829f053c29082430fde05520a7c061204e1f7a088c0231c72005c10a87ff0089018671c87df008a0184011811110021c440a741118fde1f7c290806300c20424783815d02a6044411f8d66900348ac3ffc60d06851fbe00a8e390cc2182c4928ef482ab1f7c29080630fde05547cd82411f7d1fbe03180611dce1f961208ef08fbf224c30787de8fc30dbc9f7441d891210723efc3430089148629087df11c9053e030815b1ac6053c6a447df8c1e303a290d161008904560318245047e3692063c62d0229011644580610042005c02284cd024e11ea022c90f008a38e44828061018e14840e489148a430184788806300c223f448a832b20ca0de492840c78a6a0052022c0451261015e02b8f14818b138c9b3404580c6018406285212442447c4a5907b0fc2224c02280c71211095e3ef8fa0818f031403080630a42488488f894b20f6250446740c5920a031c062860f0fca0ebc12b86030fde0e0c79247ef808a018c4af929511ad095e30782568d6b1ad436947e5802a183c449907b0a6e4dd446747e18a7600523efc5d91f551f6e25d93e08f9f15b446c47c98ada16623d9c6291b9d1ec61228da486bf1a3c1af8eda8f5f4bc445647a1a2fa23022e0c5a50b8113be2b884ee8f2b158c08984d08bd34a0c8f043618f2217a2133c2671c3d029e1b683608137026c053478b8d1e1e2626584c90065170640d87d7104e170422382410bc1013602682148f0b15748af47838daa1b6460a471f87aa1c7c03841b58f0606b40da8ed08f073ccc762477da0c235dc0d78d608ef74acc6d94779894611aa3bac07d22410d6e0e1835b18011dce21c87828ee30dac1b0476d8186178a3a9caa70e97080c58147498aca15845264747975e14345d140718072036c0ab80708e7f01fc15187ca8e7705cc62d851513c5040e31782d10406040a39bc17313f2314c2958c86888b4b7c59e862b193104ce285909d0266111239ac375146107760ee85fc8e5f1a4c53c470987021c22396c24303711c460ad81590e17054c6a247098772452c89e41fb83f62e8a358c02f003e04a20efc1e103be3ee233ec9c11462044c5d0467983a24022336d06725ad1926345825485d73004175817c8c833d1479a8f411d8e210c6bc461b8dd61ba448085d08c2f263451e81d514a117ee98b854e8bf3059c2a845f78d0e1a04346936e81af06b406b43478c5a0d1a22bc50b08ad07960d681e482db00f40b645f38ab638122f8c6a9212917ae35b89628bd318ac2fc42e586e60b9220ac56d082913e633e84f88bcf12249f245e581aa363a0d0c2e7034115ce278857287ab06041ea457d8d82)) (q (ReplayFast.packedGroup 6 0x2aa45584ab59b0a03da558cb7d27a22aae54a820315e12aa63528aa916fa18d41ba86c310921fd41a48b79006a2dda554cb7d0d4a1b5c31389a7045d296e127863b2301250e7718a2a8027051c951913f0172004a0e4c1c9227e250a4adc95b14b5131e3159252867b1b0419e84c713612a8e4dd830b16d52a2e70e89ec950318c45874a79944e28844c4830b143d29b621483e509cd031e28f80c681df199c077435b8d0e0d6a080c4dd020129ae36b924c80cf0cdc033413d8d2604f2449c0592211042e2ad810a8b730dc42dc40ef8db603ba0f1c2cb03c500160d980048b5b020c44945958ac216b2240c5610b290d961b28480834744fc0d14a5f934630844d74a5b9c2a28a252cc5e308d60334528c12b03d10d6e346835b128d24be066892e949b1a3c1ef84dd1ff9292e2b28a46947b15945254a379566373a4edc56513b528be1c48b66942f14d499644c78a6a131c0e44a0d8aca298a496c0b912591c162b08b9c898f051489f84c70e09282e8be83c893fb15942b08a5a93ef1a943508bf093eb030c2a949ed801a2de45b38af718422d4a4f5c56113d5273e35089ce93d7159452c49e98c7600324f1cbed0a3e2f7a4f0c55d0ac22e624efc55d0ac22f6a1e3c33f078d1f8e2b2856114bd141624c850485870b0c3f18c348b8719cc2e149db8aba29b24ecc5610aca28924ebc565146d27464dd851b174d273e35186a517cd252e17385988bf7159c2fd487592960a5a169c87505a517ee34185fa939b18c43148b2286b70d6c38049cb95522a9a4e3c69f0de905c60b881a8938b19c426749bf8ace153a4d3c55d16f5267636c86d7161d17ee34485fb0df9266e35186a1175125fe55b86fc85734bc415c49798d462e5a326c6310c522c621d1c3a30c9a4cba4b9c56f214d0406080936692c31a0c34586890d32095407d8143019607144b04963817648b215cc23705720a5a111cce7044525862d9823700151aae28f86aa92bf18a40064955946a072c0e889fc92a307449d2494d8aba1594535494ba36e0a6a4a1cdbd1d52055c7b74941a15603fa49ec6bb074a1c02476c8ed13ea31b2293c52718de146c4f645278a4e14344fb493b87f6219249ac62d1121084e018801f042524c697892e7052d1e7e36c879e814b02940fb492d86e615ac0b8892c925f044466f81e8925b24d4770492b8d36130c3474929895a12cc068491f8a2e14bc4ce491d8ae21a2426084e8922b3c4c0a88dba921f03442b39254809b0a5c026829a92133de4274490586ae20c247ec8fd136a146c5cb48fd8a1a149c4db41178aea045a476c51b0a1a27aa234c54f12d211a487d48eb873a1f82473c6d520d522a636a86d719351e7e36b8c0a844703ec111471581f60cc2328c39501a1185e430868e8aab159451e454b8aca285a049c3730ade008c04993832532070c4b48ee102be45ca280c62711510d3612681a0860b073c5ca4227871244a411342eb826a1c52113c34d02ce07a20e7c22712ce152c113904d039e152c11386b3060a2a5c05f920b11ce0b8c261850104221a6c17586030fa60bea175c6b311ce15a4261869b0c061b441758554877f1a6c2b6853720f6185c1df8c2f0e99185e83d91c5239e19443cf8e2e8a03073c0078226860b073c1968e1d039e1a6c2a586b3065a084426188e7028e2bcc1768617152e080c5a7830516c62e2428089b28c2f073c34d854b0d660cb426182ed04222bcc473814717f22b045eb89df18ba31344638501826a093c77242eda5d60982113c501215e152c35981cf0d3614042b488fb05da3b5445f9035028e2e345798b750c5e1a4c19c8617024e2afc1138a0c919f1a4c97c461784063d4430b81d1119d14062a588eb0a022e3430188ed16e923c63178f2091db2d8c54b89b311da2bcc0ea820305a210941b08c6091db2c8462b858918b114060e785010a9523ae0e7854b065a2e3476a8a2316ea2e2c34981270c5a089a473c8c1038607a2280cf050cae1402472c69b2471238e316862918b92386127918091b715147b748d986f2355a46bc815105246023efc7df09d123462af8d70919f27746258bd503964c12464c5650aba2942463c2031719206640c88c708e211b471e48c7a03211e472048199c8640ac23a901a8f170fbc27745b7972626cc28d8b8886f70dec0ea90bd083d092e836800c83474a8c0d141dd8d121a340ee41cf839e092c1c888c10496073c1c886c70c2116661c88006857b1a8c1174227a44e11f20e7cb870b3216dc5c68c91057a049c31687c510321fdc0e78603044d073e0e793c8802b00543c54789802a1e220c1c0150305130600a84c0881f0054207421f802a087a457c015223522b600a89d68903005424048ab802a301a44dc01524c1224e00a90b0911700544634875802a3e52434c0151fc5219e00a8ab090cb00549c44863802a4c3a430c015156916d600a85b48b1f00542c74833802a46422d7c0150b5d0b8e00a82e281a300540684033802a00ca3efc01520bd16de2db85998fbe092c2cc8b8d0c5a0fe485785210ac61acc093830f0a0e41523efc24b0b321f7c51147ef904645da3efc6970e7703dc70e4599971a25f42cc89e3218227822cccb8d1726149c5c786a10e6d148608989b2877b072c1de424b970e092c2ac8b8d057a1fbc15e8b8d049615642b385990e75) (q (ReplayFast.packedGroup 6 0xc1c7378d81029a3b4a0a5c14b1ad90c7e01d831e961318b45844b0f8d461a846454b0d8cd22af22efc5a50bbd278e35086a513c52afe31686de93ab2afc4ea81d514dd2c263188b3e94931a4c8e449d593aa2afc52449ff8ac23ab24cac9ff13292c1e0a280a8925f24bc65c48b191621e242a843898d0a1a0c1f6410d821a2faa044c01f0062022400a410d821a0e245e78bf295832cac5604affa4ea0a5a561c3f507e631f2560c63116512afe0e681cb186127fe4ff81d113a92af63498fe493a725544e94ab78c6617423bdc77b1e192ad62e786109563138c81e4aa39eaa09047ae49938442264a545d3731d6210d475b4945928a3562205c02f081529e679792c51ae529862b88404948b4cc42fe4a198c6616cc2e849f98aca3fba4d0ca1914891c6638c8d9c823727e408d491f923e26824fcc17313f1297e6d084331b3d291681290db1b791c667e284391f91107e3618719083d1ec63d8902f1b32090c7cd47b19f7e1ec47c74a439b323ecc21c8fb0822b290c121811494873a540a68efa94833e8421c8fa4947b28f46d184371b4128f621d84431fad269e4d38da4947736947ec84391fb5269e7ea84351fb117a62f493d083b7036c0ed49a19342146456c45038a06269c9dc8dba93f328ec295851113f128ee4ff8519190d286650c8dbb086e36da50cc43b208d28269698f0493db20843f9466b8ace19aa4efc4310e5d26a64fc8c87039a29924d3d399086236d24c8c695107a206c1fb85bd0ce63aea099c3f30265256676c8d8c913f0fcc20c8132912f256444f8517112d2636201811f0221155651e85550aca29047488a4491b7159450c47cf8aca28ea251c93d0d76159c85786fd0f9e128c235866b02fb00bc0be487b98da158c531440fa552103c45547a38d3e2eba3cac529274a427c831478da2d219ac9ad868502e104f636288491096205c09e42358db208d2355c50d0e6d17e63158dce8bef16a431d91768a2718d498844c7a05a19847f944938aba08ba224d1e51066458c06844478dd61ba443d418d8bf206321dec55d14c10d6e3558b970a262e621a0c9e1045d0cf635c830b86b61a3a13bc5650469058e36b84c682c31b5c3488ff680c7003403181611359018e03181610a362d4a0b0c16111fa018a0b0c16102c6018c2838277080244720b0c16300c626ec352816082c7018c29786c10b6e24940b142779366072628b89b68313264428b898c82c73b2403141618a0e43941f7911c80c7003403189ad02c2018c0b1818903921b2442987c115da0b441de8a1c83931b2442486911dc628220c4c16300c618a40c48e1d169a1b2442787d710921e345488aed16960b4412782730bfe182c5a98b59169e1064037844708f211220c4c6c91092205c5488f1f27a22d5a0b1c06302c61b2442486911dc628720b1c62900c6058c3ca93b113be2ada0b1c063065a2d5c3648849068e2d420b0cb4d00c709dc03186a50d86212434885f70392058446d86a50d8621240b1884f0f021a447718a1514460b4403784930bfe28b20b1c7a70dae29f43d18a070c5639ac3b68a9882c3072454a8af116ea18ac4d8806f14421a9436188510e2e1b5c5bc813502c2058c0c48dce83930c2c35286c310921b041a08691067a072446dcee31311072635286c310921a4477186c10a860724513433d8c661a6435286c3108e1e6c42486910ada496c521430b8d820d04185895b11b50c2e36083410d8215145bc81c9136109de031833d0d3218cc59287950c1617fc35286c3108e1e6c42788270f0221243d38277134e0c2c1688c2114be2d8c5b6806f09250c2e4f689a9161a0c2c59649ed8b52088479885e1160e106458449a7867a018c34c8633164a1e542ff82770d4a1b0c42487a70f4729f46108a9284ef1a9436188470f3621243d38a9513622d844f68b7f05e209da3cac69901ed0cf635286c310921e9c031833d1c3a1e5452f8e1d0d4a1b0c42487a70d82182c4f685450f45250e43e823b126e3f423cac6d70c52269c6e745f78c16018a19ec063275a156436b862925910ba61108b7e821718d405d82e90bee0a5a031c6a50d221b0c42480631286018c19e86a50d86211c3cd8ba7258e2a8a031c33d0216018c31386d713b2373a031c6a50d86212440b896d07de4f4431386d70d361e542b68a7911f6046454580631553266410189a280c7072c0314a8b95ee4b7454d4a798d4a1b0c42488470f361a44521cee314f11e5635286c310a61f04360834112b6360c3ca89b7137223444c4479592b6018c5138a9b048a0ef2031c063021e0442085c33d0d4a1b0c423879b10921e9c3ca8a8b02162aa470e8a4295531b0c42786c106ea18d455a82b701ee4ce4739850082171a9436188491516189c36b86c10a821e8c4dc810b13692a2e1a38b968f471b041a081c88f2b1a943618849067a211c3cd87a70f2a1e8c70e8a8b1487297c1858aef25ba2a4a3d1c3750c6a0d223cac33d0d4a1b0c424881727a2214c3e088470f361e9c1968e1d1516485452f830b03aa2bbc8ac8a92867b2df435286c310922aa45bc87f5067a28844d8879516ed0cf635286c31092205c558869b148615b447d86a50d862de4423879b109e209c19e8b75152a26c45b0830900ba107c5bf87a31709290e5548a430c4e2ade36b8dce95531a943618849102e) (ReplayFast.packedGroup 6 0x3f9c10380a1232d0abe13181e10d7605cc1578b4902ea244c4c6889b0c3624ac1ff8860855f009c0b98e1d0d8235ec4f092091b0e373a0f0c1e102e5009e30582af04c624f435d8173004e225c431402782e60abc13186c100161b2442487a707461a643198b250ade4eb449e83430ffe00a40138bf5046e0afc83482fb05de0de446992a706950eee9898862855f16640b9c2af0d82182c0b985450757130c2b49279008224240bd812086931064727417384c6128c0b942098096265a0b9c1730c16279c305817312be06241a24173855e182c00586c102e608241a483ef0b250d262be86c310a220441dd915d109e1f5c8d68c9d18ce306c64a420982e60abc30586330016098c36083ab077a08241a443bd92be0fbc559857d0d86213c3eb888f14aa1f3c50943ab8eda0aba104c343041105ce0b9857d0d86213c413860b12be0d1453b89db129a159474883bc82e70abc0b9800b0c161a642b688fb12be0d142be86c3109e209c2b2857d078a00345138a2d0c763a441d5838114710f162aa8a4682e7098c005857d0d86213c41382af0c161b042238913098e05cc1e285938a8a44721e2c6c310921e9c201889b0b2615a4480817b02ce0f1454041738d061a64360856d1202339c0b94593a2aa0d12263c2af0c6617440058a570bc505ee0bd81e8888f15f432683450aaa292a0b9c34302e50eee6448c2918aa254453343558d760db41ce87af07d10c76348831d10921b0c33391ea863b1fd44e242af84c60abc18e84a307750c764af812706a90abe157857d13b20c721e2c38124e220e430a800c863b257c18e43c1824a1b5c8a48cdc86ab266c117431d9aea32da16dc0cf21a109860b48b5b1b2905ce34486488017182c00540418bc649e488e83dd14b1002e0058173001601042838e7c80831b042bc800b84c6002c16d80408017002c0f0c6c10121002e2ff804105ce010413182db008218cc130869905be07842ac83c1001507869048a36801701041318261063a0d5416586c10016151486b81e086ab18cc1e28f84863b0104330903e83c340946de81e10872131a16fc36b1f09098602082e70082098413182db05be15f455983bb0639002e1e486e90ba2252400542df8d820104330859285b7196444042618082098c94d8e0123f22862020c5ff008107765d58110813b1af41aa825f20e20bb406781dc808301049468263013a259c35f863706e20a7c2dc801d1432440c2ea8b3684132adc4b0844683c3273453b409d80822fec2f140418082098c360896701210106131809d008103661c68b34813b1afc5de404184c6278c31986c105be098c2a383b3147e098404e80410746220445b8741013e08dc00f87b1071601d454b409d87660274020c1250b761e1c9af80031d163a5c74f804103c20a8c06c82db0f2e1dbc10446bf871a227216fc94b0c660b7c13185d10b66278c35f837117fd1afe16f82630ba216cc4f182610b621a2425185670256027435f42df85be252e1b98b9e85bf18cc8fc8263149e0dc414b894b05bd293e45b903d23f2098c35f826113c70dac4a5c38d07951afe1d986c10a861e1c9af8e9f1ab63a2c1028e96831315940c4852f0a36293a2c9c5430b3d0d062ae834484c7164c13186bf06822d241b7837510872d2c5768b5516a61b6442142638d7e018c3608a3f13c60b9c0d0826310990d0635f834106ea2d244a5806306822ef651f85b892971afc1a08063129616621a0c6bf00c64a342c986bf1c3a1a94904834086a31a94362822f10921e9c2ae8af906a22da21a0cd8706811666360884c8b271afc5cf837300c5098e2c9859904c5278e2ff86bf00c60dcc5cf89e12412003436b89e2973f18cc34c934e8d7f2e7c35f82af8c160aba5cfc6bf13b200343148bb48d7f182c35f800f00c51afe35f8bbd241217fc5cf86a122aa1f4a5dac6910d922ed44244bbd8d221afc90486c9109245545dac12710611f4e093822e8d7f182c2b680630d7e1f261b881d28d7f1afc2b6933c8d7f17fc35f856d0d820cfc9408a19088e2adc11c917109f21f4a35fc6bf0f912d9e7d38dbd048a3fca3e4c7c9194a178a35fc3ff116e018c360833f0c661a645b384290d7e1f4e17d8bbc8d7f1f4c5da86be977b2a5c53e8aa1140e2a6c04684191c7d2ed611d893707321c0a5d5c0ab14b12e7e5c78529176529de09388c91b9d1e560e88794938b271441849d78aca32124cbcaff23d202ec13142df85be258e4b18262909b182c048409d813a30e442647cf94ce265c53b841917f9089e89e88470d3e1b541138357045d089e3e789eb044e275a5c8c69f0daa08bc543c62d150d2a063148a80834f14540d34a878c622a1a5c0c65d0f0d1c1e04187b10f0e1c1a5b7c7410b412d9e34485d109ae45aa546ca11011a2a3232ac6550e052d6e0b48da1047e36b2138c27125c6459a46bc8d727a10d461788350968b21f400344498c6a11223cec8310f3a3cc24f1cdcf13c608ba19ec4c30bf60cf259fc20315792cf6502855f15091fbe2d391f30fdd2cbe8be889c965b0e641cd892922312cae0468b2e9653169c6d3412b8a9e11ac066812b0aa12b0e6398c7f08323122497c92f137d053e561814e96471a4c8d0461b8dd2186c2e8808511352c8672e937e963f1b6436b8c10963b41c410c86fe9633151c6bd8dda860f)))) (q (q (ReplayFast.packedGroup 6 0x34745114117806a002c1cd862d068a28cc5c2813d07de0fd418281170cce1b142b484c30222212468e810f0eb206345dc4397872a00346c38397078a0f242519154879318b43978dcf07de0f1e283911c878b18b44ec872f045e0fe44bc4397801a18b41cb839b078a15945198bab00c90c2e34d84c30bf60c2a1e2c6d9068a045a1cdc62d13b20d14291813c872f287c4598b72872b00d4031413d8d2204f4334866725f10e1e36c8abc86ab15842b2898e86a316dc28b852f136d0d062b28a2c863b158446d42fd8ad622c20bec24302f90b96042890e85c71aa41cb42b5856a1412032c56900c908d6071937c840f0ecc4aa417d89121dca0bac6a9070d031e0be90fa817f10d46934035806a259c0058035018e1b0405f863505ce4bfc172820707360e6443488ad165a1ae430840bf806a05d40638e1d017e192c1b986c1125a0b8a0bac0350016031c0ba856b1c3a08d2171c2e3067e0f3a11ac23502ce361c006835706a2210a11acc1f0df905d601a8805018f00d44b38175006a259c01a800b063a0bf4063915506aa2a1c54982351521031e1ab800d0dae031c54e8a0711a22a6a063c3910d82003436389cf0682259457c80c715e90bf61aa82fd006a2a4c1e286c707290f1654886a506f22a6c4cc851b083d0e5618e8355006a2a842d28a910d4a0bf45498a7d00162a1c3818395001a18e4361824f24810d567b2831d06aa00321cac00b0d8223f4492861086ab1a44362896510923b8c50a42fd8d820bf401a431d806a002c18e835509ee29a41ab8b0f0fa50d56005831d006a0d540058a6915f62d5c5b5863104690d561c88a690d8e0d5c4fb87d286831a6c1c8836b0ad23e1432a833f015d0c7601a8967006a25f4360800b006a0bf40a5800b0d8200d417e8b6b16ae0bc40068bbb0b5227dc3cf8b9b174e1a4428687da85fb0dac1c88967067e0f22113c5070f15077e65f8d19048a34120a5c56d098624945d5892e80bb44dc809403580ba00d40058bc10296077c5dc80c7065a2e8a0efc14b001600d436083710c6a0b9c0ef9383113a0cfc1c983950892184432384af0cc5052e02e8a330aca002c5e0862d1aea045e73a822e82130fe425c4023867e008a02ec03500ba44f44248817109e0dc431a82e7001a25b400785010c76098c302933f248a2e1a02ec03500ba003c00583b31736089c0bf81091762045c5d34109844e44f442487f500162e6c2b08a9f05ce077c44e9383080a2e343098319062e26ec1f9806f0212052c26a422780162e6c2b0913d10921fd48fb84d1174d0176005805d1762257c1a0405d806a002c5ab82270d3615b443b8b6b137601745d342278016257c22341758d8231e201ac00b02ea089c5848aa70e9600d45dc855d055f03bc586822e806b089c0ba803513860abc40d884f05fa24945ca42fd8a5e3a1a157caa70e9609de9e8800c806b2a9c5d18b0307f2223440e87fb006a2eba113c22702ea0abc13b862f227a212436a869105de0bf213bc175044e44f44248817063a249413b8a96863b0abc177d13d1092205c861800c855f44f442586d50d2218b4157930715f10abe89e8849102e0abc50b8af304ef4cfc006422782ea002c1e2822704ed098e1fc8b9c844f44f442488170c5e080c1aa887f0daa3fbc302870482eb002c0ba8bc0843f1d0484b4175844e002c1318afb05de131c3188493124615c434d913d10921e9c26191d7125a2dac2348373043e16d4006817506f20c44127840f069e059c0af426380162bec131831d06ae0f1c50b849386822ec21e3c00b227a213c413869f17762e340068e91174d0c7600582ef95f61a7c36a863122a208ba131c00b098d089e113800b0d22098c543831c84c7002c1138263078e2c0c6e182ee878f002c11382630d3e0bbc005822704c618b434f86d509262be2131cbc10d3e1b54131863109262ec2131cb330aba0d5c1a24227844e002c1e38aa70d820cfc2aa8262878f2a9c13bd13d1092205c13b8a99248a003213bcacb0ac22e42113c3c7044e1b042cc833f04ee008c15cc65d11c909de3a5856d00162c2413b86150a6a2dbc15c8e1e8c2b370c4f386c30c2a212213bc0ef04ed185640b9315060909de50d827716091666113800b17810f1e113800b17820f1c291c3f917450f1e0058b0917821d2c2e2881b109e370c3624355902e148c2e2422786aa1b042cc83c70d3e002c17782268b73364c21a8fa0844f15b434d8226878f1b041e38599867e155601188e50cbe25a21e3c00b15f60abe31682ae86ab002c89e8849102e1a7c1aa83c7098e18b4101888d20de19d41fc8373227a211c3cd86c116a20cfc4da83c906f242dc5cb4523a62a06ea263c631088f0d142b08b9a878f2bec1e2c62d077b300c1a2435586aa2bec31689d906890d5689e88490daa0d544ec8fee86ab27ac1a5c63106890c7655386d5227a212417ec89115390bbe4b2800c857f14a40fa42b9811a28ca131ca87227a212436a826314fa27e450342af868a159450a4227844e4bd4131d1510689081e1b983c683c31dac60c41df896225a20b9c46b05fa38a2050c37326c100ee48984c31155009e2b0852307e60c72005c5ff0c16098c0f0802702e6002c36082af065a35ec1968a3f06ea099431986bb05fe16ec15c8547068636f461d83551f4e3f2c01d871103be) (ReplayFast.packedGroup 6 0x48bc7e140eb807e3f2421f8d9c81d31c6401fc03f01c3195c7e7403f9f9a3d640d980e91c4e367424c80eb1f7603847e5803f1f8601646a0872108be02e43b58773876241f43b7c4751f8d1dae6ce8f590e5317942fec25302ae17f2070c03f1f8603ac7dd82a91b3a01640748e27006e01ec7ac80d308821c3438e8fcd093206cc409403f81d63eec1548d9d00b203a4713803700f63d640698e0d1f8a125c01f8fcb08761c3438e8759102500fe7068fc5092e03ac7dd82a91b3a01640748e2700f63d6406984590ed61cc4394803f01c117f68858e8e807f01542e784090426099401f8e8f09c617f2070c07b1b3a016440987930e621ca401b8fbb05f63e2c07088928ed73d643acc1ad035e3d0c6738ef28e973d646ce825302ae0504747411d823a274a11ac2a3046909c61c082708e83036c87c471b939a4502290ca230a422e1a2fec5cf080905a60b487b08beb0bfc09a86d10b42152489f8dd31efe055c75c45a1885e435c2148e77005e051453c45498da23caa26ec50f0a1226e226cc01d2405131e26384d91b1610dc6c644d9887210ec7c144c79efa36242218f7e898328f451d448f954a3cb4580448984b23872207c8a704490fb60ff803487770bcc0534367873a1bfa1a8c69317190c865218d97088610dc6ca42d78a324c7a125c629193d08ce362913d0d42318a113ce3b16e9081e06d80768353017c040848f0f950386070826d234e072c16b413d95562df208eca35040e0734616410b8d6606a4460402b8e2a1af4015406580aa013c47f402b865a16ec1ab802b021616ec00686d7023a157490a84c300ca4d741dd8752823b04f41138dce821716ec1ab802b0d82181408583ef0b8a206c42783510d91042e2778507049500ae015819503d100ae01584dd0d361b042dd810b0686047c27183ef0ae218148e7840907b62684471813d0b424c22085c11d0d361222015c7150b761b04015810b006a08c61968210821715c427384c5023e1a6c1a1850504623d4c432402b8e2a00ac302810a805700ac38d410b823e16ec26c869b0e2a131c36087410686152410a811d06ce141c2b884c10066103c8e78233017602e40858357064217d4097906886430fb428184630d922124415800d16c62ca45794233823e1c5426386c10b7613643a08343023a1a6c207854909820d9c2838571239e17f4190823321b21b1c2818ab311c61b246e78849102e4c240068a9701ee16649e845fd8d3615c43608343239e047c2fe9003162e03dc89388188e83047c01a92f3042211a410a84c1223208c452244c78d821d021b3c367098d1d0626c869b0e82181458b4741a69e194c4b4471b89b215c47a9811f0d3613044554489806a4bcc244425f9c3a097a38ac02300c51c2e2cc8a968ce338747ee45f182ee4d84340908e8ab714242ba855b097617c4958886b10de1fd44089257261517862d285e08b0b09e410841a9838a06a214cc7430f8e13fc24a899f053105a633881690b0a08fc5ad84f51acd16166ca84f51ac905a60b4824504864e4a0adcddb02b61c2c2c281591ac51c2e0ad870b1a911c462878515159119c633884f51dce1f946b4427185a209c235fce2921f51ab64c9898a8817006c20546a5817602e41d388c08d0702ec8f6467580ea1b3409c4673886e36ba338cb5b1f3119b621689370e9919a673c8d8b029a3b72333c9e5140610644fd465f8156048443087148cab4b4c37e45b98b723e7a282c6850a0913a690d84e88c9b3f1424a8fcc8c9710640468e4e86932b145728ad9151a247c1a446499cee10ac9698b0a8c3712a444f46178c6e4bc411b8949017621d22d9c6370b66082c2e845b78d761a642e385b68c2b1adc45146138b5229aa2fdc4c30d36453442d45bd96fa07544dd45b78806135c1ff86168b6b1a4c49a45a38daa1b64588459984062bca2aacebb0ce6233a249c5750d524a5c38d42f78d1a0bd417b890909d2124c09040a58d6e1a5c052832a8a5f1b5482b45239516251228bc9f118f6073452e41ed816e42ac0a1406785e60e34033862081b30a6c14f81ed01b1143637483ce86270fdc18945058d121a345a3448d87ea12341a945018976142c77c44ed8daa1eda189c4190d5a4e5c3fc882706261bf225cc4b90b79135628e86a7083215d47af44b98ce212e440e44d389523a6a268c69321dd0c4e31c8312898f0bcc20744b98ff617ca251c24d0aed124e49d888a891311a40c140bf817e34aa234c0311d5d008e360844705ce008c19e44478b76107e1088034879318bc59f43c5943e158c5b2439ba52619b440a4277902e09da1cac4ed00a20d068c38120867b0cf42b2862d022e07fc157433d868228cc50e86a50c5a0e5408b81ff01de0cf41cbd155045d0cf634d811703fe3fec19e8a2c872b28943558a268683045c0ff862d227a212440b85c507ea0fbc3778e670736288c4429154822f045c00591510016045c1ca895f068a2e9c351822f0db22f048578b6a8413082447f430b87f2134a131c6270019063604688ee822f06341ca811704c6455435d830a84c7045c3168395072e0e7400686d7045e1b1c4cd418d93b20e5c1ca8117073a18b409e800d0dae08bc35086c704c5045e1ca839705e6045c4ec85650c5a28cc8aa913d0986212440b818d011e16f41a085a30d7a24aa0c6c3ef07ea)) (q (ReplayFast.packedGroup 6 0x11c47e3405f9eb2012e6ce804b093600dc747800501b6017c391876900ee05fc0c38e27055a440a03bc49b000a01dc22f84b680ef02242c081e080bf036c01b8e8f00720224038807307620f742a68d470275012e01b8e8f1e8603cc0c081ad00961d943a8816a8097367406d80371d1e3d0c0d681810936022400281d90b0212dc21781e4807f11c4203804f1c4d00de01f80371f86012c0c98fc88097017c7e2849d0192422c02f8fc5006e012c01f807707ca4a2435840c9896201da030c03d0e19017e002803f23d2389c0258fcb006e3f0c21980891b3a179438e87c7020d00de01b8fc500963f2c6ce843b0096017c7e48d9d007e175471380371f8a014c7e580890bca1c74391874310060184266812901f603f47798f4309ea03e2030c04b1f9601dc2c08089035614c202fc0371f8a017c064804b1f9610dc029803f00ee16040448d9d00c2389c2f2840d0e46200c2e78117035614ca064c03f0d61017e2668fc51b3a012c7e5843700c208d471340379b3a00dc7068fc8806f0184713803700963f2c03b8581011203246af404b80be012c06a917b1f8503560308e2701aa1dba06bc6611f75035602f804b20f90186002803f23d1017e025803f00be2ac47e1405f80ee3d647e681b31b3a036c326804b1f8a017c2c08089086a00f4039871d0e461c8414c87691de6076c07d913f0286477c44a893d1f821f2c1c289e4809701dc01f8535024900fe6858077007e389c002804b00c100fe03b896901ae3d0c0ca8f591b3a00fc7e180770ade03a47e584e308b20352074c17f011238347e2843b0bca1c8c3b4837d1f99035e7ac8d9d007e3f0c02980770b02022406b87670e421794217896904ba3f2c21d8fc520ee17fc19940d5a5021012021cfcf05523eea01fc03f01aa367201fc077007e3bcc021817f0b02022423c8fc91eb206bc41a866101d23eea01fc16d1f9601dc0bf858101123f346ce8f59036607643b38721007e17920b6c17f1eb236740b68fcc83c31d640ec419b896241f2083c5731f9901de0fc817f00ee07842178089020e389c3308d9d1f7603a442f410783f2041c03b413b8cc20bea083c04b1a723334685829280ef3f3409d80771de603ec12993671f8501de0838fcb09e6066c7e44001983206cc07180890fd61fb400087210ed2179403b8f1703b6389c1678f8b222a3eea129c1071f963f247e68f591b3a05b40bf81928337161c04489f2820f3f2408381f88327001423c91e91c4d041e1298fc30276001423c8e270336064c0ce81070a81094e22e81e083f304ec0924107820e47120f0c1e102760aac7e541e1827614fa056c6110cc202b209dc08902763f240f08fcb04a6096c4ee813b1f9207840fc8fca84b7110c6ce425383c244740f08fcb02763f2404484511f8a3d642c681ab13e508d60d580890bca1c8c40181f90a61081e24585871abd07e62c38fcc83c304ec7e484e31f86001423c8e2723d23d640bf81931e8636740d680e30112470c391876903b2162c7e6413b8bc6001424d84b70276117c7e5413b82760f1a0d5c4f11f9904ee22d8005089a3f142718fcb09ca014c0448d0b20821a0c4578fcd1f8e13c48e78cd91c4e367421d919b0bc902260448f5881d738347e240e984ca09a41368fb50ce23e2a069c0fb018903262458fcc811302246ce40b588da3f22044c1571d1e094c04485fd016a07a409240b5838a03ec0a28f5b26b902266738252807f03ec0628fc3085e1dca002c0b5017200143438f590112389c6ce80c902fe00fc0ab874b1d1e012c32f403f8112389c6ce80e71f763f347ac803f1f9203a40758fb501a60a0c17d81ab040d03ae02c807f0469034e0448e271b3a01640738fbb1f9a3d640d9803f1f92162c24580050d161a1c34680d30176342c0fc825b06be0d647a18fc100fa0ed472a408981123f32064cf591f9a06cc01f8fc90b16001406980b9019207641298105028503267e6803f1f9203a40f040ad8b9e0bea002c005007e3f247e6858b1eb100167e680051c4e02266ce8f5901d200fc7e480b918321fac3908728800b02b47e28fcd000a3f1c01f8fc91f9a11b47e18fc701023d640738fbb00be00fc7e480e9011208d47da4089809e039c01f8fc901120324141841a8193367417d831f1f15022639387f10111001601f8fc9091603a4069800509550226074803f1f92122c06984aa800b3d646ce805f007e3f2424580e901a61fac3f49125000a039c7dd8d9d007e3f2405e8d0b054e0aa41518fc11f9e3ed423588f5262e00c41e88089050a3cdc42086fb0ba604ea056c0eb01923f1c1f180ad1c4e039c25e40ad9f9a03ac0568d9c897b1dac7dd40ad815a03a40698f59097a3a3c0ab818723ba17923b5c2a90ef23f3a25ec03f1f92122c07480d323f603a405c84bd0bc9032601f8fc901923eec07384711c4d12f6885825281930aa47e7803f1f92032446640eb807e3f247e6848b01d6389c0738fbb0ed6367402c8f59007e3f2424580e901a61fa4002c0010eea12f4129400180b21fac3f48721000a0004039476b81d200fc3da8fc881d703ac7ac44bd99ce3d0a075c07b007e3f247e680eb000a01646ce40eb81d200fc7e480d3017a1c7423c8fc3245e3f2c6ce8037097903a601f8fc9017a10bc0748fcb087a10dc7e191cb1f8903a607480bd01d6) (q (ReplayFast.packedGroup 6 0x2cc030811707f20cb44da41af93821a8400685a70c4e1c548378e4903fe212441581af1386220431c861f049a4a6c4d788e10342268a0d7c9c11c922124415800d0b4e189c350906f03fe01dc31d834d0c3d01de4d189c10d3e18bc36a913d045e01dc42489bd13f215844c4802b136901de4e0913d10921a7c4d1862f0daa08bc23f83ef138216d42b092d5137226d444289b280e301c40eb89ba80e326ec316807103b207fc071837100ee26d430789b307ea4a741df857b0ab2180c4dc808b137a12a424188f906a501de3598077035e18144de41d983b2076a0f2c8e10019076e4dd862d13660fd42e28815104201c44cc8967135a076c0f0c6031379076e18489b680ef1acc26681af00ee26f20ecc071135e1b644cc89bb0c5a259c30389ad137a0bc435782212526134440a879b10420c342f084fb136d01c64dd862d138200d40ff800d0b4e01c483741d783ae1aec6cd41d7935a008c4e0899903ae0fd430789b283af0e443a686390c5a075c32289bc83af0cbc94793c8835f169431683710ac20fe459d8815103620840d789af07221bfc31c81d7135a0cbc4cc41d787d2074e251800c835f1b6492141ada2fa0f2a063c4af096219ac06381c31182150c07640c7818e48620d2c1a90c12182c07681a50a8506a60d481ab8c1221320d4c6330d320dfc1b993a3164a159c81f9313095e1ffc3c641a5a07e1db42f18ca503b9066e9b183910cb21c0a0c9c3150289061e8a981f282db003431d8bcc82d7093c138415f8b62174209dcb411f5104a62b286310f89041e1c790f081fb195c02540f98056045a07acbc515b2106456240f38482095a075cf1f152103a63a98bc081c72aa44dd40e180c60cec24782fb0b722b1206dc32703ed035e04d8ea881931a545a840b5834a057c69c40b3a1ca0032058c63911ad028e0e884fd26390226110800080ef26d42ff89bb136e26cc25d850b0b2a0032039c6b326960c4a038c6a3136d01a6908806280c31b14424882b001a169c31390e500c61aec36b89a31fde018431c80690c46093c1b389ae80d3003487286c51092268c36b84731fdd01862d3862708e6187202fc9c726a6187c1bc89af049a0eea02ac6091375013e6e082431fe9012e90f8dc0808f114486b40439536080c57b403f8dfa0b2438040399dd2364c0a88f50806f3a0c74c82451aa1007e5e281b101623aa2000c0011eb100161ae8b34800302240028fcd0366007c7e4807701c6162c71380391f8648b40bf81d90ece00dc00f8fc900ee389c01c8fc3000a48b4027912706ea010c0008fc707b600fc204857103a500de00f87190e42007c7e480e3006e3a3c0448aaf1b39010e00f8fc900023f1c46680431f8a10bc00f80771c4e3f347e4858b036600dc7478005089e3f2c6ce805f0191010e217801f00ee389c7e68fc9036600047e38089000a0f5c01c8fc308ba3f2c278841d0f9a1da402f8984807300047e380b5003f3f340d980011f8e00dc747808900723f0c023804300aa007c21784531b3a3f1406d80730e4206a200fc0391f8600047e3801f08ea389a00fc039003e3f141d88043006e3a3c01c8fc3008e3f340d980011f8e022402581a90e4201cc6ce401f800a342c8ec801f1a7247448818cd9269d015602180011f8e00e47e18fcd092206cc0408fcb00aa3672021c6610cae010a01ccfcd036600dc747808900c200e477980b31d821d1484387670e46035c05181d71b3a01a403840d79f9a00e477980b3006e3a3c07880011f8e12440d980810112012c88b40b389fe03aa01cc0391b3a02cc7a180db00b201840008fc71f9a12440d98081011238347e280e10832035c3a0913b0aea201c32b86431f9d03860598f4301ae00047e383d71b3a036c02c8fcd092206cc04081a90e621ce489287dd1012108c233857f0c76038206bc1c1010a001415080d1093e3f3c15480d68167367406d80371d1e016403080011f8e3f3424881b30102022438f83d50eaa1d3c059876303ae01a616780d6807303a47a1808501e607046ce80011f8e3f3424880371d1e022400280590072036c039871d0f8e1f0c03482a101a2127c24e8fcf1f8a0f5c6e6863d08cd03ce7e680371d1e02247798d9d0072036c039871d053203aa074c0371d1e07946ce40c980721c348978d3e80c300dc747817f030e1754713405f82fe48b202ac0590882036c87080608097036c6ce40019eb2012c7e480e300be3f0c0448fcd0366162c02a81d902fe367421f800080ab017c7e180890ece1c848e18d9c80973d6402a93dd0095017e0748e2700ee0154064805e81d3015422e804f000a440c90b83dd080e4ec429640559f9a118c6ce805501b63d6202acfcb1f8e00dc7478d9d0072022402a82071f91015601b8e8f1b3a00e404480050936015425b842f00e61c743e3845b1f963f0c2b990031f8901566ce80551f9600dc747803901123f0c22080730e3a1f1c2b9819b1f8901566ce80551f16022400286610cae3eec17d8fcf01ba0aa439e87250f321c4c16c8e2704ca485a02ac05908b6160401b8e8f0112001468580550b9e198425786570cb63eec06a840906663f3c37682a907ba3f1466c84971c4e0a347ac8fcd0366061c3a040d5896e15b420240779f9202246ce80770bca1c9c3f88fcd18323d62064c44f20f901de7e4871901ea) (ReplayFast.packedGroup 6 0x431c03984eb0c1e1824076cb15160e0182039c0ed00e61ad486381710002088454c4171885a21f41e640ed81da01cc83d8baf02e207cc55384bb0c1e18245ca8bc1061227b42f9417181da41ec266932d03f503b603986d301da05c40c180610a1e04d404485eb1e29060e9968113140d05c6076932d144e044e089806081db13344f080ed0c1e18245c48ba707ee2e9c36a862d149103b60f985090aea40c2039c1830da6043c34e86b5218e183c3048b5316b22a445a78b57083201cc5a881710976142c1fb8563099e03b43fc40738c12183c3698685218e10542758073162a2c1a0c1d07b218e2d7a0b8c6b5218e2d4c50e8b59265a07cc07cc60f0c122d3c2468b56811f431c30182e703521ec202fc1a50c2100ee3498a9e80673b2401d800d0c4e1b5c47e8033045e0abc35186a103fe03e45d440418ac231d2019c033055a01040d288ec80830ab401f8747227a2124415869f0d8215e44f790e508e6092c302852680670ab4019803b834a2742019c507223a0fbc156803f0dba1c54047803b00661e8c872403380660ab426189130a0e2c9c6478b89123a05c201dc51b00bd00ce0c4850700661a8c01d911d07de100400690e522a100ee156803b034a27aa01dc2ad007e0102019c2ad007e141c019803b10f6010636e811713fa1f8c0ff85a71c6100ee0d282ac80671a6c489927909864474020805307de0fec200811702f600cc0c181f10d3a283436e833d21ca00ec0478c8e855b157401342a190d2034437f82bb0cc50a668298dba852718d4108428d8a2213b20b8c56d0d361af40b8416b8c5605aa142ca990226281a138c0530156048477785c701fd09b60d28a9e84b72a545508337083217d4548425787e6134a129c561061508d631889d6845b1a8c4b842138a564e9a0c9c1050325081e043870680771a6c01d41f986ea11220f0cc9317dd06a642a823d0341054e2168d7f1b4a05640a98d4d21d2359a0b1c4df0809009e00681e1171607cc5db862902c6009c5cc416383ae2ecc0b181f3176e00340eb8bb3005606a20f9c1d70c062eca0f0c1d70c0a2eca0edc3790775075e0eb860f0c122e2c54e8bb1174a16944ae881d0fb20fd420c830300c1075e5db86910d42075c4f086c5109200340ecc6d70c5220c20ebc129065a28a45db86911c922124771800c839329046c941638bfe2ec2094c163176604a43018bb682c704a45db8609001a2ec490a81631fd607245b4416395f2093c2dd85a902522edc54e921510fe162446b881516f618e431d879b10422ee40b1888116a906be43f928f0bed04a657c800d0c561b5c09481d717661a841cb412995f218c40eb8bb3035e07642ac812903ae2ecc3508af9001a38742d486c516d22124429824f10561f0430f86390de62dec031932f06f2459c54e41d983ae2ecc35087d282532ee436a81d717661a8457c81d902522ec431783968253182c09441d995f21b0431881d7176621340d7c1af1761075e2ff8bb10e2a17fc5d88af9153a48540eb84f70d8e2dec1ce82d116d20d8400641d78bfe2a7457c8bb105de2ee20e4ce1d22a904a657c8bb90d3e1b543608691012228a446a8128835f48547fd41a9a2aa132c08b417185ee1a3a0b1d17724ce08b20a5cea70da23afa097c6d11b5503b61fb85c0818f44fc76b403f92fa00fc32b903e807f159c37e86850a9e3c1481f80c7007e03b422f8cb90a8503865958a64818f159c24d849f100100fe063903f007e40fc2b386850a9e02ac87d40c7a07e159c0a586850d661aec367854f128e4d744a9849b032a3a74652846b02c603840d280c681c31a149ae93130b5d031e0638703025e0aec1628635042603820b1c9251e15052e81f803f8dfa127c01f87010296070c172414ba07e1bf424f866a81bf19f419e91f6818f069440280df0296159c402903f01be031a03bc5a7164501c62da884880d329c4777406180d226ec02a805f138201844dc86030c1e26f40b889b280d306944dc855d0c12270430589b320c6212c348800d0dae18a43e2405580e2270c03b81a900d2015203bc071035e270a038c07700e226e40d289bb00be01a44e040719366270c03889bb02c618240484163936601c44dd81630c1227020b1c9890d8200344e089b30392017c4dd81a513721a44931884910a2058c40889a312a2003c4d841af9382017c4dd81a9834a015602a80778c1e270402f860b137501564da89b709ba27844dc89b308ae214402a92631381015630189bd09aa0fdc02a4073937201c62ae85bb0daa01dc4dd805f0c062702034c60f0c0626f44dd8061138626dc35489b306a620544108e9100190186038807280bf1b0402f89bd0352018403489c283531b0438a805f137a00342d3862709ee270c1f68e3080e7078403989b30c1e01cc4d989c1216a0fe449289b480e70d4c40d884f03521a5c03989a301ee06ba0d4ce49138105c624689b680e71acc905869700e619ac0d4873b02e101c62dd8070835f183c30189b3137a01ce0d78ed5136e01cc4da41a9835200344d889bb04ca266407182d106c205bc4d741af9daa0d5203bc3d3137901a6322806880c3270402f89bd001a169c89e8849102e18144ae89b280bf00342d3862713821c540d789b11c922124423882b20ce01844e180770c76017a030c00d0b4e189c350906f03fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1b7a03cc1930d2e1acc0f88fbd032e230481c8b1d02e60e9403c80d105fe01f403f85db1e8e039c18c83170c81065e3598193163a07c40cb8fbd0d661a5c03d807f118240e40e183a71c5a0c44714846a83e3064c359807d010201fc0f88b1d1e9107c60c981f1032f1a5c0cb819911321bb20f8c6b300f6020403f8b1d1c6506a62b7927f0351071e87d84c9128d06a6089890711d201ec0d289210c06249c2d281031195044e0d48933000614dc4888697022622644b988b48227044c3ad87f700c222f448b41138ac601f403d8112835f180c49341a9926607cc304855d010201fc7c6800c83471a5c44c93608227044c0c841938ad649fa0bdc6a30d5505c61158583219505a6013855d1d9218bc5da415b872619420acc213257a0d4a0a9d23d116904ae5908668823f0c84260823f04821ec43398260822b45b414f40f98dce2bfc373896311fd03ce8998214818f11ec0304099804e01844ad81cd1441023e55d8a1103a22b82039c67d1ce101ae4ea899480d303cc025405d862e268201bc5a50791004e07191f726be080c142400799aa1bb2001c6030c12001c063800702b2431c0018013006e21e4960815a806f431c03981590006004c30786830476001c1558069011e01ac0d480608027051c30790408007001c0348073006e431c34b860f00ba4a8c89f8193028a004c5978675005a006c0bd809f0a4208e4001405d80e60564003860f055601a4863806100ba215443c821108d2054c96080f9022a01d49938d7280bb01840398159000e0aac03490c7011e04ac7768d99026a01bc5a740078c0606bc1d58099266e13bc08f8373241a222c8638171268a12240d783ab01324cdc277811f06e6483444590c702e24d1447284c50d0a01cc2b881a300d2001c13f828702d20f2c4bf805c81330eac04c85cb11c9026686381c70756026430381708133431c0e390b90131071e30181af0756431c03983730ae2068c0348047057205a2035cf1f242a038c28a806a835f06bc1d585cd11c906be11883aa835b485407181cd023106a60d48eec82b339f4996803702b244c42cd859f0dd619841e5417b824a06c40308b8f00de14646ad4159824a056a095cf1f1dae231c57940998c0608e2035c135154635ca034c07300c201a428c860f152d01a6095806b06e206b4034815902b501ae8638069013206b4035817b02b7056c030417ba4d2051411188b709d501ae53e83b3218e00dc0398061013206b489f806909b202ac41d817b035e04d4776860f152e096c6b985d3153e06b40308edf039a2a5c0358099218e0ecc10088cb03e615b40e38efb12ee451478082051e11071e01b8a97035a01840398edf2632071c8458549082e42448bc82b11e120f0c78d417b821e18043068a97085216b40bd8a7f0c962ab20bdc13503e22a24705412b80d202ac04c856907ce130c0bd812a835b01a4503409980c201a4142812500e6431c0d68a91140e04d472f81450132051a0acd0c7028a056411140998446006c04c41ad80c201cc2878a9880d3018403980690a322a5c0d693430e2106b6039806100d214540f980730ae20184034851922722a5a034c609035a01a4063c60f080901a634b857124f200dc86386cd0c1e031c03441ad835a431c0098f23223a183c0dc4013828a2cbc00941afa18e2a42009c01b002506b6863807300c204d454841a9826a04b40758f54800f086453a800680e72a6c301860f00e505660a281ad003649b2001c0030422056474484791d09056608c8f1f0442385a0a9c2e7042103b62e6829280e701845c48ba9218e01bc0398b530442043c86380ed047200b40a2815a81db36940ac8d7e80e72e245d48073006e431c0a981a9015610a426c823901da08845a940ed97121a5c07686cd04e106a603786971ab614ac3668be5044235344ba815a82a72ea401b90c716a608845c4806f02a606a46a68d530cda08f44398baf0ee228ba0d4cb8900de431c5d48b53044201cc0d48af7048e06945d341a9824a15b40c1407380e6180c5d4404380862e9a0b8c42d1689017614f805d052903e61c5920f2231031e93f8e1c80e7431c5a9822100c2174c1b986970c1e18245c48ba700de091c57b86350352369479d934f004d00de0638609006e2e9c54d90c716a641ec5d7807315ee06bc006407386e20b9c31a800d0c761fba01bc60f018e01cc35a90c7006e2a4454b81f100c100de3078609018e01cc35a90c700c203e4013932d2706084401b8089169e3c7c16b40378472136401b40f98d6a431c0b880c7218e022407c41f1826a106428c85a11e5644fc75c403790aa21f401b418990f24b020c1c371253903b64d38a5f088210ec7e940c78d6a07c435a81830312431c5ac80ed173a2a843698685082a431c063806083131ad40c48609177507c63078b8e83131ad40c190c716b241ec5e381f10c5a1a4c0c481f283e318b434981f30aba0dcc2494189945a157c24982e306d62db2076c6b51752431c35a86d30d0a01cc83d8bc716b203b45168b59099a018409281351a6e143c72f85752546251c01340ed897601cc99681f30aea33943f987fd21520182039c0730d6a03b40d886b500e6183c5c780ed173a41ec5e38189265a095c0f9418980e6060e35a8ba881db182430786d3021e1a1486380ed09d501ce369810f0d0a) (ReplayFast.packedGroup 6 0x91c014406b807e0d6a014c3c113c24d7c2fc9148803315a43e48018803f182400a806b215e00a42ff8855048e007a035c1a500d60054019800d1b0e020c0f989e10f65020e8aa87b280d74e8c00a81a5048e17fc304802900d61aec305865522fe2c7c5e2802714622e4c0068b83175a074425484190a2218a467784e080d72f1442a8082803f0cec031824a802b01ac01485cf0b92082c106860b0bfe18dc34c80851cc60bcc00a80c3003e0c6c1b280a7071209e473b80c10cc5007e0d2802906da0214731820d0416030c31b85ff0c161e240d58609048e173c04786571f0a155c29e8d7b1c0e007a047c93f236e2062042c6090052091c03185ff178a173c10581ab06da185c041c33b01ce0002035c1ab0c1201ac123817314622e0c5b88bcd03a2103c5d6406b848e06ac0b985ff0c1601ac72288530f822144408884720ce020c5ba8b8502f20afa041c083172a19e451140838a5225445198225144d01ae5b08a1f0f2a2d8a02ec0bb1529007e1a1813701ae007c78e914880534e8c0478029214618240058bcd034a182400585ff178a075c304800b0c1601ac02e8b9280d7002c3048bac80bb0694304860b0bfe002c5e285110aea095c0fa880d101e1f5460d83ef0b260712014c2470c12002c30581a522fe0de4014805d00d629ec5378a65095214440ba406b834a091c304860b001645fc1bc802900ba020c2ff8bc500d607440eb4083986230f442b8c27095205d2035c1a5048e1824305800b06f200a402e85ff178a0ee40eb8bad0f7e204428893a480bb307462d8a5318d22e240e883e080531824005860b172602b42e3808f073a1aec30585ff0c6e01ac0af84290d3203d401484e3149a3eb418889a0805317fc304800b178a1cd45d684190dd602b4305863700d6057c214808f0052020c042805c8107100c2db87de80bb020c70940298bfe182400580ad0b8e023c35d860b0c6e01ac0af8429034a00a417a85b71f5a08cc07c805d03f903e6978827b023d03d620186370d324a0407c8aff09b64baa056c08f073a182c31b806b034a18242d98ab70d12151427384eb0dd60822035c1a50c12002c123806a811f1824123833b0c6e06942ff860b1286096c005860b0c1217fc0d2800103c202b40478375169204ca047c60b034a002c30485ff04b600040f080ad048e023c86b80f51ed502b60008bc5044202b45ec84a90531096e2ff85b304721824123833b0016092e0008bc501cf039c552411590ea3cdc00e91030229091e30593832746227400781a5048e0cdc18c812516320182123c609067d081e00686d70066373a0f9c32d013d07166408e571dc62972039c33b00e502ee1748b4c8153182405d83a3034a1aec04f860b1af617fc49e81f3038a259c05e80a883e700a4981823712ce2fd410341c587461aec45640bb834a027c2a040a98bfe027c31981a50c16182432a853d1af602a425b82a10e020e940e2806306763c545e28e5103e502a604f860b034a182429e80b901763e1c03092c102860d0c05440bb8176027c30581a50c1217fc51f800b046e04cc6bd853d068630ea099c9e1152e2b3c56c8c3701ea04ca0afc3ff02bd08ce56c8ae101ea30dc288904e813f006464b85e28033130c304824700c2027c00c86eb09be259c19f8a0b0151006612381a50c12100400c809f848e10042ff8609156a002c86b863311ca100c04f81a50d32138c11984d904e208dc35d811b06920cfc61d42478c66239434c85690986044470c854f07d62962119c3991fbd08c61088116835314740d4899080f301e415a422f80f21cca115c0790e7108a603c913a844701e4871421980f24442109c2050b76073c1098b950d3e02cc08b802b0375084e10985bb039e08cc424882b172a00345c78627193e118c2f1421389422e1a102c1ff04ee0806424807a80e701cc5e241f38ba610b403941bb87ea06ea0f8c6d10a05078e76584b683974e0c3688002838714fc001830e835f1b4400041a987ee19bc36d84b8834714dc001412f825e36c20c7c8b903c609ac7cb4135a4f6049206bc54101ad044e5568ae715aa2b7c09a82eb0aea19dc7c040e784422d72039cbe901122b62035c343024a01ac039408194620234580407d8c5608a203cc00d00fa01e493b882d00ff212c03d407d810201fc03e88491056039c493800d0b5218a431140e78bfe2482068c1250d363bda03ec07900f700cc36440798226241c03c88e91196039c03e807b00fe0b4406881a304e61b740c7875f0f7e4562068c0e7126607440f980d10406069449040d185a2039c03d807f04de03440d1c78f0f7a4562068c1cb00c101e60688939126601e4089803f116a241c0f9923d03a21d7c3df924a832f00fc01341538d262afa068c00d01a2044c0a9807d00fe240c938890682a71eac3d6882f0ebe49dc03c8113120e054c4908173834a009a073c07911690346073836d0daa24cc03c80d11186159494e85670ad225ec4b5923d0d2a1d8436f862d0c122602068c36d01a224cc94e856703e5034603c855d0daa24cc040862901a222ec2ba9049035d0346040807f247a1d743b0882f01a1039e089890680f324cc08981a900f20dbc0d14079920e01e40c9807d00fe240c49c927107021e9c3dc83b72012039c16888f703aa221a073c8dd217e220a068c6230cca)) (q (ReplayFast.packedGroup 6 0x34cc30280790182176401e8d0f045e4bc402480bc80b7028400884b1085e016c0208059000e03d432b8a0f1a6234646958d330932037415480f919d213fc0de80df23c503e6371867f06324a8c2a840f58d36004425886970136030622d8d2681431154008405b8022008400886970d360adc690404380221a5c34d82b68083004434b869b00420adc65f40218d2e1a6c04d84b10af1004600891ef0dc619fc0108ce919ce1542010c6e30d2e1a6c2ce8540802347bc01081ff002246cc34c8ba70d36010434f92e50e6e31c2020c62d0d36021463a80410211004600386e10cc61a6401084690142084413291a323de18e434b869b008634bc6608d1b1a5a3444121817d00b6175c07a8011159d016e34c869b010a1a8c3618849102e3964568825115c5010e02d81bd09fe010a050c4a523a5010e0038d291a2a32ec68680a109160a941218222804347bc00386e10cc618e434c86e50d2e1a6c02180c1004217bc97886f9052e03e4247808501d20f6427f8d15048a32ea07ccd0709fe3402060c12d0d2e1a6c06080f501f22b3c0358bc481f3001c37086630c7204b406080f50d3602142be86c3109e209c07c8acd15a216941ec84ff0bb903e634d8085025a03042be86ab01eb1a6454f40c1800e1b8433186390d32191430285ef006e2a7c34b869b01822b3c574850113c2158c4b48a10818319ec340869b0e2a0cd41bc883915a208b45754043800e1b8433186990d2e1a6c02186450c0a17bc01b802115a62b645638ad715b60fdc7bd40438d2e47bc34c869b00862b4c56c8ac7010a15f439b4043800e1a5c34c861100b647bc37086630dca008497886f9052e02f422e80431956340c6838cf919ee340467f8d17037a122c39f91250bcd010e34c8042817b001c0ef40a1800e345c0728cb0804302840108cab048633d2010c245004102860038cb119f209046844049800e1a6437286e103d60122026c007196211046894049809a0842003c0490142001c05e8cab00c233ac06080f4817b012434b869901f2028434b8007006a0d0a003c699000e33ec99c80e281431b8c372869b05162d0a003c007023d012605e80fb0d36049434c867b0d021a5c0248cb305fe0d0c1d983c3066a339c6518ca9196a329c0c085ab195e02846559339023103ee34d81250d2e03ec33e8ca281f7086c34d8125059601ec4278781049201841428ca280931a5c19f8048817b018434d81250d2e4d442a0809b19e6055c66d4007996633b437186e50d361b8405e81570382001c07d8134823f33b437186e50dc232cc05e81572216001a060cceb0d2e0cfc37186e50d36055c0608cd3038204fc09a40f9a672123a07ac0c102ae442c66940df8fa208aa060c6990d36055c0a88cd10312338205ec0bd19c5012637186990dca1a5c34d86e1024a012205ed1fd1965028634c85848093037c0034037817a180c5c780bd0c120034050862901ea18ec01b86a700920d4425f88e6814300340508a971046030407a85f7169d028605e8609171a1a4c02481270141030607a86a7006e012405e8609171a0d442d280f9001a189c53580c111ce09340ed40f993d203d2060c22711cd00de05e86090092049c5c68a97006e2bca024c0f50182156402480bd15e63d2c0608a97017a2dd430480f9171a089c4f486a702071b7496b839b10e221b411f88250bbd03e62ac8049017a1a5c47d91c506de152a060c559009202f43048b8d0b4a2a5c0608e93238a2dd41b784250206062c51140c1817a18245c68a9710fe205441480bd0c122e345b18a5b0019012605e8609060a00340608b8f0c7616a40248b750c6a2bcc5c68127152e1c2c01b85e908ee040a060c60301790126024800c815f1b447cf4049815e1b9c31280bd018218240c181cf171a1c2c2d38b9515e62d3c02488a10f51030605e80030dce18240c18b8d04221c2c5b18e1d01f2030418240f9971a02f429b84050a4204940dd8e84818302f437381830c4a2e2405e80030182018405e860906a2000c28381291446073429740f5817a182418240af815e1ba405e86e72539035e09d8faa815f02f419b86030c12197432d8a9704222e3405785991f4a0bec1f8832521723ba47cf846d1f46400c7d081231f51030605e87490a6e232205ecb93017a06949848b9301821a44093871b00f50306060801f171903065c9807b109216ec348812711c64c2441840bd971a084c03040bb835e3f62042c00d007e021403d884913c20582042c085011f00a400f80a8810b01ec4248085007e278434880bb010a00fc01180bd004e147c04740bd801600fc0118b9916ee00cc05140bb83b229ca047c00b004e28ac0518b7c810b00a4047801f010902b63cf8830811f24f404740a184c620c2047c08506ea144c1d18023011e07e405e88ac811f02141ba8513215e0e8c01190fd011e482c419408f8c6a0dd49a488ac810b1a4401f89e100f6212470e80a9120a020e4ce81690f3d018e4af8830804700fc01186bb0053002c0314023804627843598ba10d662eb401386b9178a00a45df806b8b4a0042014c60b0c362e4a011c6b30135006645c818f04ce38da005c9670046002c0cd879f007e009c2ae895f1ae22e9a005c699001600642e680a08033006401f86c10a8200a400c806b024a1b044b3833f1d5100a600c806b007e) (q (ReplayFast.packedGroup 6 0x2c72b848100c5020e72b89e10105018e0318b98800b001413e835d06da222400f803300fe05c401a801f1e4e0014165800d0dae020e1bc90750269001600686d700fe001401b801f001600cc2d3808302e20fd4467406396ee11f4031408386ba15ac4fa4005803e09641b686350106021c141821500a20012043c08304b20d7404340958676039c00040878c6a0db414f809505f9020e30292f103da007c793800b0582021c126807f006a05c406c83a1125202c40ff808281b30034313816d0c25020e006800b0c4e3c9c36b8379073a0cec047800105f6078423e80828163003431a801f0cc602c400540418c6a087201ac89d048e00d40078405029e01040a88635006e0b9c06c866301ca068430888790bda1cac0d7852281cb0b9c31a86630c72091c0e9800a81b3010497f84af096a056c63c4041801e00d401b8247001601842a38d7b01b206bc0928d5b00de010403d40d986e218d400780351af6151c05f8061006e091c530814f1b9601bc0424035801a4e0c01a9119095a12cc19f92ff02b6227201ac60506e20b9c12383b30c6a099431c81f5113a0b241fe893100c204c461c864f090a129419f82ff063203641c68d6f022a0cb405f819d033204ac18380e5006a0a8c10c877d107e06d201ac00b11ae00d42bb41f5a5fe12b425982d3113907ce146803683df05a4056802702521aa42ae85751c8d002e0058bbe837b002c0de40e78016039a039c00b00e50206005808083c3002c0f040e1801603820b6c00b02d907b60058bc483d7002c24741df80161e920edc00b15850766005851683af002c91f414f8016053a0e7c00b163d073600589a8838b002c3c141b3801611120d7c00b0cf9067e0058734832f002c598417b801632820b8c00b22fd05a60058bac826b002c5c1412980162dc208bc00b16b903be0058ba08167002c5f040ad80162f32051c00b1601023e0058a30810b002c552408380162aea03dc00b159d018e0058a5c8067002c6d4402b85e602f2014c977047210b4805400b8052002c00f920880171b04005802b005200cc031807b10921a446ba883080c7062c4f0403380564554103402b834a00a60158029046100ae005803300562f02019c00d006618d4014800b005622a4041811700c60a24234915b098626fa031d13d109200ac03189eb12be0af2041c635027e00ca03fc63506da04fa031c02b14c61a4477140338c5200a40158a69068900a601480f700f6214c3e08033001601fc015841f0106018c5e0408380562daa031c02b00c6242c57d406380562df2019c1350053009c005855d00f6212401588a90d22018a005c197011e021404180330052002c015832d16fa00ac35d80a31455020e07780831c3a01ec424802b0d220d5c2ae80ac810700a435d80850bf6045a03fc083016601fc077c0a9005101fe5538083003e01fa059c01f010501fe04186ef0d822134059807f0b021e141a58a04816744f4424807f0daa1a441598a7c810700ac54f407f804e00ac1364079875a0182015c2050056045c038c375035d00ae223802b00f601e442480710db216d2038c02b00f601e42c08083109100ae07780b3156601ec4239067040200ac038807f010500ae01580b3840202cc36c85b5032d02ce100803f010703bc2dd80830b6a2da203fc1690d222c0c316812902e220c2038c0ef02d22c4c03d85a300e100ae03f802b01662c0c5e3804908fd02ce492869f006e0fd4059407f8c5a05ec03f8b7706020fe401b90b50c0a2dfa03fc19f00fe1eea0bdcba302f62eba0cfc3bd01de01ec1a28849108e158440b906716ca2434865915726a61c240cf849905aa0b340d984b1045200dc4038353267e18fa03cc079004d03be07782ad0c5a03bc38a8169068a0abc0ff811711d61f844d58b3911b22c6a077ce1d00f303bc26185bb022e453403c8341260103be0e6862f022e07fc03d884901de1a440e241cd822e07fc077807b109216ec4d2831d068e2b046e741c593b220c20cfc3450ab2167205dc42f0d66106428886550175001614d8005033d070629d800282a315bc0a8403583fe00d491f8bbe837f142c01b41bd8e6a06be31a813a83571b2c36880cb0cc2180c0b082fa831f1824202407580ea118401b40dd81ba3bba0c5c1f31099001e00389408307001c14040db800e036a0c0c007215905f6003850482f3001c35f4173800e07b20b0c00703ed05460038410813b001c04e4139800e04e209fc00706fd04ee0039360826f001c17640b7800e02da09ac0070e7503de00380f68267001c194412d800e0952093c0071cc1048e0038974823f001c43b4109800e2c9207fc00701fd03ee003846481f3001c70c40f5800e47c206fc007239d037600383de8183001c0f740bf800e1bb205ec0070d1d028634988f080f3130c2b48117042e0e5202dc06113960b7202cc503006d0136295803680930fd449280368087001c47d404187ee1014759403d87f2170c1294021840640ea008c43d006d001e34c869b008200f401b8043000e101405f844108763492003c007008600f4020801100421a6434d84051a4e460c3968d0e800f010c01e8037000e1a6434d8d19080a013201ec0110d2e1a6c15b8011007a12c4507403d8022195c69880a11a56125402d8d23037e001c68c82a70082037421780590022) (ReplayFast.packedGroup 6 0x45e056802702d2026c2974107802a387207ac3630aa102362b3836b011a045c07a8106811b02343108177011d045e0308013067e069410881eb1d06050401c408d801a023431081670026069400581eb01f204ec67840f982fe008c40e875f01020642046c17f0102045c36b817f0046159c07c862500c2004c19f808d02ce4a8c0c88761029e087c17c8168829f008c72b86de81eb03d42ce40af82ce154a046c5670aa6071c2ce40659b8240840739028809335440738ea48027017c024808d00ca017c02481a5035e000c009821123ee06bc20281bb015d02360e081ae80bf15bc2ce837301bd0126087856d034600d40248e230b3a11bc2254049924a068c02f81a5034600d410881eb0016012405181b302a2171440e881f0fce1e440d181a50016012401a81b3043e00340a7808d046a09d430c8e2482a73e846c980e51f49054608786470ada32e42f1414f8346023a09fc08f01020744664413b834a002c02481d6826340fc0d2800b002a0204095802312be129c25880a711e504ae36a803f0159020e00a80830146008c0478007034a02b400586d502a61e440c680848107020c36a8115800e02b2041c0150146023c01381d112be494c3dc8082806f10c401b410b886e00da073c435006d039621c803681b710ec01b40c5887e00da036c06d006d030e220803680df01bc01b40bb8a4a00da05ac433006d02a62218036813f146401b4099883200da04ac511006d00f6316803c80cb072c01a401d803a019203cc6e900f1024e003809280c7018c21640918c12062a03cc6e70169018e16280da802b001c002c005006a04d405681290c6a005479386d512be018c41887b9012204fc03c819e8123005479380ad0daa00d44af883110d604d41c080270dee05a2031c265004603dc03189e081074564042407f806a18c4051407384ca02140f5816a80c70cb4051401f800e0242002c0050046007c005800d1e4e189c36b883d10361db40314005800a030c0aa40238aca023a003c07f000e02543048356800f025430786b3004600fc0398007117e070a039c03f004e026404a860f0c1201cc011897d01060cb45cd803700c205645ce408380e6020c36c80950c1e00dc30480a90076027a054c0950c1202a4039860f006e0ecc57d80610b7a14ac8ac87bf10224e92054c69300e6020c36c80950c1e00dc04fc91b00c1020e03980950c1225f403f808300c22dac0ea8aef16da10945494099812a008c0c980950c1e00dc01f80730c1213344f08083004e06a434a8b6b01ca2bec36c92272245025604a8007013202a40d981cf012a001c04c80a912fa07b401f800b0b4a07ac1568abc8133008c0bf81bc812b008c0bf81bd1c3a008a039c073026a008c01a8e1d12ce001a039c07300ff18d40118375027501ce4be80230c12183c03983a30106259c04a8099027a084412f82c316fa4a4c40a881f10521e445b08af1001a093c47083611f2209d41658317011606dc50485d900fd026603989670c122df4039808312ce1824161932f0c72025409e9293102a20a45b081e515e102564be8b7e810705bc01140738046387400340238176039c01b8095000e0264041897d007e07b4308833b013e008c1cf823b00e6195429e8d7b200902ee08580e7006e031404a897d007e1824336802716ae2eec11080bb174d042e0738037007e45541fa80f38e5e0032073c095010602644be803f0c16183c0d9821103da05c400581eb0676169467e8abc818b039406280370c1e0212072c0850c122a7a062c03f004e03142468a9a818b25f455040a787ea00da04cc0950336001a04ac967012a48440c08083215e0dda04ac0830152156404a860f001a031400540958d761bf404186bb012a25f405486110caa00dc01f86570a7e137c0f840958d7625f432a8083015200fc9088657006e084426381ad0641020e4be80830d0e1aec3598007000a07b401a80a7047a0252041c099000e366c04c800701ca183c7d6803712fa2824021801f0106058c18740e58132001c00287008133007c4be803f215e003436b809903da002c313817101ca07740eb8a4881cb0fbc5244099801a01844be860f0caa00fc4b380370dae007c013852b01320364073841916f22e9c0728a2681cf1b5c5bf8bbb145a039634986270abe277c6ae40d99ed61b447bf40c583d63faa03dc183084d001e01f807b01b21a944be86b30c1e282401b860901ca41ec085806108f6001c06281e303e1039619c80d992fa01ec359860f14121e8437e865700061b4401b860906d2140c060c211006e0a7423d80e3039102ce06080f2810707c403a407b92fa00fc04186330c16250c06c8083003e182c01b809f00462c744be81ed007e01ec1f980e703be3edc2e78f8880f7008c0f6807b0166088432a81db0a7a35ec7ec40d992fa07b4041801f013e07fc51f82390c16008c58e803f01ce077c6bd853d1f71020e4be81ed00163c9c31680d903d600d40418085022e04a409a86d90f390366005862d12fa07b42d2803f004e04a42ae8386810f0cfc2a2811b1f4d020e01f89e1065a05c203fcf931c4209a47cc406383ae25b2002c76d001a007c36b8033006a0db431a800500c60a5c165807f0105018e002807f06f200d40ff800d003e00cc36b808700c502c62548036810f0db431a85f080c7)))) (q (q (ReplayFast.packedGroup 6 0x2d406d8db4800b04d405480e5000901d6074811302323844075405380a637540858ddc80a702a40729050809b007c00a808b0102014c026807480a7022c01c801501e6003c029868b01b9014e00a803901e60204045807f020200cc02980bd01a20bd42c785e280ff42642e3807e809b01347858428800b036400241358282001202dc1ab0009000e001805a823b000c08e405d80060172097c959000904ae09780048253000c16d412780061922090c0031395047e30a8004823719b400240a5814a0012086c0030219045e93f80048013000c00441158006261a089c0030279041e83d800481ff000c7f440f980061dda07ac53b000903ce366800481df1b2c00240e18d6e0012058c539000902be0018ab8815b000c5bb40a780060ea2051c0031855028600183ae813f000c5bf409d80062a5204dc00316f902560018b4c81271b4400240918da60012047c537000902360018b608117001430780050296022c75b80db1ab1022e045801f21ad022e002814b1d62030c6ac4087800a18243168bdc810b000c5bc4081800a1b4401c406386de05dc07a4041800e2a9a01cc0611eda00546dd815d02ae24548168ea701a60164673910b019a07a4785908a8017018c00a8003000a2a9c03b800b129e010401c407d800a141c36880d912b2039c7b440398c06001406c80390ccd018e0028aa700c649e429c832d001e03a410886d11b26019e037806080c700142b4927f000a3b54030810f00c6009c0ea805e80c7001455380630c1a000c5818b85004e2fdc0508bc080c7010403781650e2e1efc581915900bf000c5c2404d8ad2435c5364041808227ec04a8a008083027c0268c88807301bc4ac403380060ce200ecf9f07de364c00e80c525b63e9200ecfa11f3e039c6c94019884e0162009c405203e36fc03781b880070014307800500061b440028019003a0494001853f002601840198ea3007201bc6a840398032304a019c0050032007409280030a7e004c03084051aa218040378aa121ae2a6c04c8ea4803b001400c800300be14fa00cc00500061b4401c8081003222dc0028019000600e426f8371238a0a3c1e7401980320014001803909be0dc4304863505ce010408f801c8033007c00280390006019c25384df09ae02040d18507000e182410886cb0cb6198474983cd06f2018c09382fb00322cf40194067800a180c01c8047000614e427180810c12053a01cc111000e001400185390c060204055842909b21b4402c8067227e08e400280030da2000430180810346141c30486610cae4e0c10883cd05f60de4030803900fa0b1c0d685d901b1019e00280030da214e43018081015610a402c80670cc223145284081800a15c41b991c5000a000c368865d0a1901fe07f936680fb2ea456f8515022501ce86b8e77201a031480840459cd2016201ec06f1b6d00d66d98f9d048a3fb2019ca83151e05d45424023831e001200fc603000900563078004801f1824002400b9daa001600a800f026a00140d28007015a002c019803d0ad2130c107802312be05a4013813f003d00ce305800480170014048803c800b00cc01e8045000a24940838035000e002c34981ee800b001408a800b0d261b540118831101a0454047802702d2069c0304045800a011400a8107022a009c00580a703661a4c058807c808b00540d98007038a00f426180050016011458b83ef015e001415640458366001c0e2800b0046029c057400d8c5a0112002c035000e01cc0568005001a028a03bd07d0bc501ce0948015020e008c0d9800b0276028c03b8084806b003c09a401f816207ca006c0730019003e01a800f011a00f4261800f003e00d403f86bd026e00f44928085034a07ac108806100de077c6c8407f801e00f401a8013067e0694049821103d62eac741407d80461b540f980e111e501466de901d01ce4092007c01f0c0a01f401e800f010e041c040821103d60034005807f00a2007c9e8881f0f22077c13a808b013a00f42a2811b17022392043c07d0016029c079408180fa00f400781eb0422021a03ec5ff003d014601e800f014501160538a48803f00d4022803d00fa007c7c380510122048200fc045007a182c00f863302be10a403e8007025606940f6917102d2026408d80a3004618c401380810162332c3db80ac80fb00f402281a50c16151493c4045807a003c0d981eb0016184401e800f000e07b42d285bf102a20a401e800d0ad2130c2a884e902ce043c07c80ad0146023c03e8107032d00f608b803d008a278472b8007015a257c46f881b01de00d42b586f3001a002c0f5870e808b049401e81af13c2257c2a0809b1cf633740ec80450399045e0038135007a045c0838007000a028c0568e5712be278436a88310f7205440944117804e278472b895f011e074408b403d81de395c01e41519216021201ec007007901de101800700ed053e10880c119ce061408c8152828325646c5810b1b1100de01b8db501ca405a01bc037018a36da024c0491d4501de006817b00ed04c680680e7201d03ce01180f3001504ae16f81c4815f07ac8404083815236da01ec005014602b42b0895f02561f143fb883d1036216489481a5007a002c098856f020e04a40068197221a0d3c23180ae807b06940058083026a004c0f5803c8107020c1c081070251) (ReplayFast.packedGroup 6 0x5436a800d13d21a9c00480110702040a008c0050ab2010c03883c4801701c45194009801e002400f809e801300540028061015a02ec0048084800b005400085690b36009c0008569000a130c93c89090cb607a405f81951e51001693c810f00ee0134002858b00a50026035809a8003024c00040038066000600380030022002407a811f001e007c00580010032012402c8125246e062432d86570b2e03ec07b801d00ca065407180e900261bc42a8804f07e2005a000c009002203d40078003023e002c20280008017002400880f5003e10ac21484f9001604cc00d400180220024001800100c203d4007811f00fa06e40ab8db48003000c004801101ea007c070802519ce00640008323027201642cb81790aa5000600080190006002400880f5003e003c08f82fb01da11a4108842900ae03dc32b804b036100660048003002203d408f8022800300940048003002203d400f800f023e198432e800101f2049c00c81428003000c0048661004a004407a801f001e047c07080f705c206c40008323046e04e402240018012198401c8659002203d400f8001006e10ac27c801a8003000c0008009002203d400f800f023e011c93e8068804b043c012800b0006002408f801f002203d407b81b103f6008c02c865700ca18ec8a4400b8006002400880f5003e0384215800b0271009600780030422002400880f5003e047c23d80e3080a007200dc00301c2005c01580cd0252006a004c01f0011006e05b832a802f05f4001400b85e6000c06781290149002600a800b2082002400b80110b76018414e847b162a050a00bc0110a7e006c00180e1002e04b4179801100164b6c29f80090b7615a408885510166037c0ca931b00fa016c08a40178022130c29f400b8006004429f80e10016005c016803105ea10a4148805909ae0582005c003001216ec07080cb019e10ac0b980110b76002c02c40178072000c0708237004a0cc405282f30252005c2158036804b004429f801b99ce07a200bc011001216ec005c29d018d0026007801500c22eec0048c8d0132004429f85e300164a1468f4009801202bc04280a300de15d46df4009802214fc5dd85070012005c5698c8300de07540974017813215d42f18add250a00f2004cf7103aa2b740378dbe8007005400180172546007c004800f000e44fc8be8147028a255c05c801b020a21e432b866105f62a9c06b8025024200a40274025a6823bf48938074802f000c00f80090006004401c92a324d2007c007803701a603bc0918001000a00942ab852d030a058c2ce811513061ab40378016805307a42024025807200dc53085508033102c02c4009885210ac01780cd0291000e00f80510006009c0048085012a018404e809f006a022424380290119002600180190076009c00880b113c2002454880110a0e01840ea85911016419c41b80408013000c00c803b004e004405889e1004a01540048b9c80ab004405885070192018c4e486d5010e491a012c05517522d4c004c003004e009400440558006006401d8027002202c44f08061084220343fa930b021e3aaa01dc003004e00ec0208009801200d602e805f02360002004c05100aa00240038bc7175e02241bd802916e500260038a03011210b443e88550052002401a4063800e2f8a02ac00716bd00ee2ba808517522a6c5a9802584420e0c02a8000803301440018007001e006401d8aa70daa018c0368a8700e600944f081b910623e7c435921501d6044c8f38a9a804b001c45f80a7024200940274073801e001c0288011080a22fc2718061014e04843bd406d801e05fc132832d022e10140dc8db500da06749df81e71c7901b67878db51d460534030406380a2003c031401980a2003c00c806380e2084202bc0592666198a00cc00300a2003c00c801105f61974330805714c2045c09380c080af000c028800f00320bec330801101de016402b807101fd015e942896f00f5006611d8239019e1a0c01890b90031014600f801100a2000c058800f018e136405584e310ba08e4214805900fa00740008115023a090407e4051802a000c0284055885a21f442a803480a314fc008402580e636ca001c03f0022023c001812508f60152001c969004a000a027c1311b65000e001801102fe023c07a803f12d2013c028810d001201bc23d88a51ad63c2c27f91d91b6d014601f80a7002203d46d9900d01ce403c8ec80ef0305013e008803f014e03d42c08e0d009e11ec0048db31e1a4054750900f1ece01b407884ff030e2112027c01101ea0972001c00300a200e2001c04f00c200fc55382dd114a000c37881090ca60b1a028c04f0022018407a803f00a204846d9877b018a09748064051809e15bc031404f92d200fc0538025821205dc03c4011802a0094008801f1cee003c25784b5009e03542cd4011803e00e400a8010809f01fc028404b8002013c02585d91fe10096012800f003e02440088685007239dc03f802321722c542b4890910ce153a012c01f002a0204012865700ad020600a866100af004401c4025802a004401c8e7700a2196c04880e10102041c4a186830046410401285690826028402b8aac81031d5c42a8b6680230044040804701064092008c08b002202a46da408ba03a03146de4081821603946de407f80fe36dc061901680ff)) (q (ReplayFast.packedGroup 3 0x460068027007e002c001800f178227a4030806f025619646ef400d800a000c0078b9b000e2f045d389e90ab60182005c0050006003c5cd80610a1e2e9a001c005000e007c00a800317462f1c1fc800d00c202ec00587f910360942005c005000e2e8c48c800a801b001400a800700062e8c1fc80091606019c0094003800a005400f800900c201bc006800315ea2e74008887e8007003400a800300c201bc00f800907f202ec0098afd0b4a1a9c4f4809700c2002440a881d20ce1fec37a891906f20e0450a87e115dd004e44680118efe0082006c005002a007c0068705000a01845ce83f901761b543168554801b) (q (ReplayFast.packedGroup 1 0x2a7c55386d5153606fc25d89fe80030004001800f003e2eea000c001002a0014004801105a20034013800b0006003c57d806100de03dc8fb81251ab5) (ReplayFast.packedGroup 0 0x5000e003c00a80011532)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34413 : (runProg 6 (evenMask 217) (s34413,get4 s34413 0) p34413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h64 h68 h76 h80 h84 h90 h102 h107 h109 h111 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s34413 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3722,Z7713,(R u1 Z4 1)⟩,⟨Z871,(R Z4888 u76 76),Z871,Z871⟩,⟨Z1752,(R Z5558 u107 107),Z1752,Z1752⟩,⟨(R u116 Z2694 116),(R Z6902 u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z3978 u76 76) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1107,(R Z5061 u84 84),Z1107,Z1107⟩,⟨(R u38 Z1949 38),(R Z5784 u117 117),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u121 Z2953 121),Z7084,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4258 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1355,(R (R Z5206 u26 26) u90 90),Z1355,Z1355⟩,⟨Z2209,Z6374,Z2209,Z2209⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7234,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z653,(R Z4679 u117 117),Z653,Z653⟩,⟨Z1557,(R (R (R Z5348 u26 26) u90 90) u117 117),Z1557,Z1557⟩,⟨Z2454,(R (R Z6782 u68 68) u80 80),Z2454,Z2454⟩,⟨Z3512,(R (R Z7471 u80 80) u111 111),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3784,(R Z7747 u28 28),(R u65 Z25 65)⟩,⟨Z926,(R (R Z4939 u26 26) u90 90),Z926,Z926⟩,⟨Z1790,(R Z5618 u107 107),Z1790,Z1790⟩,⟨Z2743,Z6952,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z304 7),(R Z4022 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,(R (R (R Z5083 u26 26) u84 84) u90 90),Z1129,Z1129⟩,⟨(R u71 Z2016 71),(R Z5871 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),(R Z7128 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4291 u26 26) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1378,Z5251,Z1378,Z1378⟩,⟨Z2255,(R Z6554 u28 28),Z2255,Z2255⟩,⟨Z3353,Z7267,Z3353,Z3353⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z4766 u76 76) u84 84),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1595,(R (R Z5380 u26 26) u90 90),Z1595,Z1595⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6811 u68 68),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3578,(R Z7524 u28 28),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3837,Z7793,(R u1 Z41 1)⟩,⟨Z973,(R Z4982 u107 107),Z973,Z973⟩,⟨Z1833,Z5665,Z1833,Z1833⟩,⟨(R Z2849 u56 56),(R Z6995 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z325 71),Z4096,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R Z5132 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2099 57),(R (R Z6018 u68 68) u111 111),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3071,Z7169,Z3071,Z3071⟩⟩,⟨⟨(R Z540 u76 76),(R Z4334 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5305,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z6721 u28 28) u68 68),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3417,Z7320,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1634,(R (R Z5407 u26 26) u90 90),Z1634,Z1634⟩,⟨(R Z2584 u52 52),(R (R Z6847 u28 28) u68 68),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3619,(R Z7588 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3877,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1074 u117 117),(R Z5022 u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1866 u68 68),(R Z5698 u117 117),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7050 u111 111),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4172 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1212 120),(R Z5176 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2175,Z6178,Z2175,Z2175⟩,⟨(R u126 Z3204 126),(R (R Z7199 u80 80) u111 111),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4500 u117 117),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1495 u125 125),(R (R Z5327 u26 26) u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z6748 u68 68),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3458,(R Z7427 u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z817 1),(R Z4844 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),Z5471,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2637 u52 52),Z6884,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3670,Z7636,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3757,(R Z7727 u111 111),(R u1 Z12 1)⟩,⟨(R Z889 u26 26),(R Z4906 u84 84),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1761 u102 102),Z5571,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6912,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3984 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1113,(R Z5068 u84 84),Z1113,Z1113⟩,⟨(R u7 Z1984 7),(R Z5801 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),Z7090,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4266 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1363 u28 28),(R Z5226 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2243,Z6406,Z2243,Z2243⟩,⟨Z3319,Z7244,Z3319,Z3319⟩⟩,⟨⟨Z665,(R (R (R Z4735 u26 26) u76 76) u90 90),Z665,Z665⟩,⟨Z1566,(R (R (R Z5354 u26 26) u90 90) u107 107),Z1566,Z1566⟩,⟨Z2461,(R (R Z6786 u68 68) u80 80),Z2461,Z2461⟩,⟨Z3522,Z7489,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3801,(R Z7753 u28 28),(R u65 Z29 65)⟩,⟨Z940,(R (R Z4945 u26 26) u90 90),Z940,Z940⟩,⟨(R Z1815 u107 107),(R Z5624 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6964,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4042 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),(R Z5088 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u38 Z2041 38),(R (R Z5970 u68 68) u80 80),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u57 Z3030 57),(R Z7133 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4297 u26 26) u90 90) u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1387,Z5271,Z1387,Z1387⟩,⟨Z2259,Z6634,Z2259,Z2259⟩,⟨Z3373,Z7273,Z3373,Z3373⟩⟩,⟨⟨(R Z704 u80 80),(R Z4779 u76 76),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1601,(R (R (R Z5385 u26 26) u90 90) u107 107),Z1601,Z1601⟩,⟨(R u57 Z2518 57),(R Z6822 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3593,(R (R Z7528 u28 28) u111 111),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3859,Z7802,(R u1 Z45 1)⟩,⟨(R (R Z995 u28 28) u52 52),Z4989,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1843 u52 52),Z5670,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u120 Z2858 120),Z7009,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R Z5150 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6041 u80 80),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7178 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),Z4366,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1464,Z5312,Z1464,Z1464⟩,⟨(R u109 Z2326 109),(R (R Z6733 u68 68) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3428,Z7337,Z3428,Z3428⟩⟩,⟨⟨Z764,(R Z4803 u76 76),Z764,Z764⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R (R Z5413 u26 26) u90 90) u117 117),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u116 Z2590 116),(R Z6858 u68 68),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3644,(R Z7592 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z158,Z3881,Z158,Z158⟩,⟨Z1079,Z5036,Z1079,Z1079⟩,⟨(R u109 Z1908 109),Z5707,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u57 Z2939 57),Z7061,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4191 u26 26) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u120 Z1224 120),(R (R Z5188 u84 84) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2185,Z6218,Z2185,Z2185⟩,⟨(R u126 Z3208 126),(R Z7205 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z620,Z4564,Z620,Z620⟩,⟨(R Z1499 u125 125),(R (R Z5333 u26 26) u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z6753 u68 68),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3472,(R (R Z7445 u28 28) u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z830 1),(R Z4861 u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1703 65),(R Z5479 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2643 116),Z6888,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3689,Z7656,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3762,(R Z7736 u28 28),(R u1 Z16 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4919 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1765,(R Z5582 u117 117),Z1765,Z1765⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6923,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z284,(R Z3998 u76 76),Z284,Z284⟩,⟨Z1119,(R (R (R Z5073 u26 26) u84 84) u90 90),Z1119,Z1119⟩,⟨(R u7 Z1992 7),(R Z5810 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7099,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z444,(R (R Z4275 u26 26) u90 90),Z444,Z444⟩,⟨Z1368,Z5234,Z1368,Z1368⟩,⟨Z2247,(R Z6438 u111 111),Z2247,Z2247⟩,⟨Z3326,(R Z7250 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4742 u76 76) u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1583,(R (R (R Z5359 u26 26) u90 90) u117 117),Z1583,Z1583⟩,⟨(R Z2477 u64 64),(R Z6794 u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3534,(R Z7502 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3818,(R (R Z7763 u28 28) u111 111),(R u65 Z33 65)⟩,⟨Z958,(R (R Z4950 u26 26) u90 90),Z958,Z958⟩,⟨Z1819,Z5636,Z1819,Z1819⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6975,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4056,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),(R Z5105 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2073 120),(R Z5986 u68 68),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3034 57),Z7147,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z497,(R (R Z4306 u26 26) u90 90),Z497,Z497⟩,⟨Z1391,(R Z5284 u107 107),Z1391,Z1391⟩,⟨Z2264,(R Z6690 u111 111),Z2264,Z2264⟩,⟨Z3384,(R Z7287 u111 111),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1605,(R (R Z5397 u26 26) u90 90),Z1605,Z1605⟩,⟨(R u121 Z2541 121),(R Z6835 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3609,Z7548,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,(R Z7827 u111 111),(R u65 Z69 65)⟩,⟨Z1044,Z4995,Z1044,Z1044⟩,⟨(R u116 Z1847 116),(R (R Z5676 u107 107) u117 117),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7033,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4131 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1193,(R Z5156 u84 84),Z1193,Z1193⟩,⟨Z2159,Z6102,Z2159,Z2159⟩,⟨(R u116 Z3117 116),(R Z7189 u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z551,Z4462,Z551,Z551⟩,⟨(R Z1472 u30 30),(R (R Z5317 u26 26) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R Z6738 u28 28) u68 68),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨Z3443,(R (R Z7401 u28 28) u80 80),Z3443,Z3443⟩⟩,⟨⟨Z774,(R Z4825 u76 76),Z774,Z774⟩,⟨Z1659,(R Z5434 u107 107),Z1659,Z1659⟩,⟨Z2611,(R Z6864 u68 68),Z2611,Z2611⟩,⟨Z3651,Z7601,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z162,Z3886,Z162,Z162⟩,⟨(R Z1098 u30 30),Z5041,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u38 Z1928 38),(R (R Z5757 u107 107) u117 117),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u57 Z2943 57),(R (R Z7072 u28 28) u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4218 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R (R Z5195 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,(R Z6322 u80 80),Z2194,Z2194⟩,⟨Z3231,Z7216,Z3231,Z3231⟩⟩,⟨⟨(R u109 Z629 109),(R Z4596 u107 107),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u126 Z1541 126),(R (R Z5338 u26 26) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2393 126),(R Z6759 u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3498,(R (R (R Z7450 u28 28) u80 80) u111 111),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z847 65),(R Z4866 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u38 Z1713 38),Z5494,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R u116 Z2647 116),Z6892,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3696,(R Z7690 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3778,(R Z7742 u28 28),(R u65 Z20 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4927,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1773,(R Z5589 u107 107),Z1773,Z1773⟩,⟨Z2735,(R Z6937 u80 80),Z2735,Z2735⟩⟩,⟨⟨(R Z295 u102 102),(R Z4010 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1125,(R (R (R Z5078 u26 26) u84 84) u90 90),Z1125,Z1125⟩,⟨(R u7 Z1997 7),(R Z5858 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7118 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z462,(R (R Z4286 u26 26) u90 90),Z462,Z462⟩,⟨Z1373,(R Z5243 u117 117),Z1373,Z1373⟩,⟨Z2251,Z6518,Z2251,Z2251⟩,⟨Z3339,(R Z7256 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z687,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),Z687,Z687⟩,⟨Z1588,(R (R Z5375 u26 26) u90 90),Z1588,Z1588⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z6802 u68 68),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3550,Z7515,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,Z7777,(R u1 Z37 1)⟩,⟨(R Z967 u84 84),Z4967,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1825,Z5646,Z1825,Z1825⟩,⟨Z2825,Z6985,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z320 71),Z4084,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R Z5121 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,(R Z6001 u68 68),Z2083,Z2083⟩,⟨(R u121 Z3055 121),Z7154,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z515,(R (R Z4311 u26 26) u90 90),Z515,Z515⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5297,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2282,(R Z6715 u68 68),Z2282,Z2282⟩,⟨Z3390,(R Z7298 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5402 u26 26) u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2556 u117 117),(R (R Z6842 u28 28) u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3615,Z7574,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3873,Z7845,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,Z5015,Z1054,Z1054⟩,⟨Z1855,(R Z5689 u117 117),Z1855,Z1855⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7045,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4154 u84 84) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1205 u56 56),(R (R Z5163 u84 84) u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2166,Z6142,Z2166,Z2166⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7194 u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z559,(R Z4480 u107 107),Z559,Z559⟩,⟨Z1484,(R (R Z5322 u26 26) u90 90),Z1484,Z1484⟩,⟨Z2348,(R Z6743 u68 68),Z2348,Z2348⟩,⟨Z3452,(R (R Z7413 u28 28) u80 80),Z3452,Z3452⟩⟩,⟨⟨Z780,(R Z4839 u76 76),Z780,Z780⟩,⟨Z1680,Z5452,Z1680,Z1680⟩,⟨Z2632,(R Z6874 u68 68),Z2632,Z2632⟩,⟨Z3658,Z7614,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z194,Z3918,Z194,Z194⟩,⟨Z1103,(R Z5052 u117 117),Z1103,Z1103⟩,⟨(R u38 Z1937 38),(R Z5770 u117 117),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u57 Z2948 57),(R Z7077 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4228,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R (R Z5201 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2202,Z6358,Z2202,Z2202⟩,⟨(R Z3235 u64 64),Z7222,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u109 Z641 109),Z4654,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1553,(R (R (R Z5343 u26 26) u90 90) u107 107),Z1553,Z1553⟩,⟨(R Z2423 u45 45),(R Z6767 u68 68),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3505,(R Z7461 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4874 u76 76) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u38 Z1729 38),Z5526,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2656,Z6896,Z2656,Z2656⟩,⟨Z3712,Z7701,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,Z7714,(R u1 Z5 1)⟩,⟨Z877,(R Z4897 u76 76),Z877,Z877⟩,⟨Z1758,Z5567,Z1758,Z1758⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6907 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z3979 u76 76) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,(R (R Z5064 u84 84) u107 107),Z1108,Z1108⟩,⟨(R u38 Z1950 38),(R Z5796 u107 107),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u121 Z2955 121),(R Z7085 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4259 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,(R (R Z5207 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2210,Z6382,Z2210,Z2210⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z7240,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z654,Z4702,Z654,Z654⟩,⟨Z1560,(R (R Z5350 u26 26) u90 90),Z1560,Z1560⟩,⟨Z2455,(R (R (R Z6783 u28 28) u68 68) u80 80),Z2455,Z2455⟩,⟨Z3517,(R Z7479 u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3786,(R Z7749 u28 28),(R u65 Z26 65)⟩,⟨Z928,(R (R Z4940 u26 26) u90 90),Z928,Z928⟩,⟨Z1791,(R Z5620 u107 107),Z1791,Z1791⟩,⟨Z2744,Z6955,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z305 7),(R Z4026 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),(R Z5958 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),(R Z7129 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4292 u26 26) u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1381,(R Z5254 u117 117),Z1381,Z1381⟩,⟨Z2256,Z6586,Z2256,Z2256⟩,⟨Z3355,Z7268,Z3355,Z3355⟩⟩,⟨⟨(R Z701 u80 80),(R (R (R Z4768 u26 26) u76 76) u90 90),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1597,(R (R Z5381 u26 26) u90 90),Z1597,Z1597⟩,⟨Z2507,(R Z6813 u68 68),Z2507,Z2507⟩,⟨Z3579,(R Z7525 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3839,Z7798,(R u1 Z42 1)⟩,⟨Z976,Z4984,Z976,Z976⟩,⟨Z1836,Z5666,Z1836,Z1836⟩,⟨(R Z2850 u56 56),(R Z6996 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4107 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R (R Z5134 u84 84) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6029,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7173 u80 80),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4342,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5306,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6724 u68 68),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3422,(R Z7322 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4798 u26 26) u76 76) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1637,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1637,Z1637⟩,⟨Z2585,(R Z6849 u68 68),Z2585,Z2585⟩,⟨Z3620,(R Z7589 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3878,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1075 u117 117),(R Z5023 u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1871,Z5701,Z1871,Z1871⟩,⟨(R (R u120 Z2928 120) u128 128),Z7055,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4176 u84 84) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u120 Z1217 120),(R Z5182 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2177,(R Z6194 u28 28),Z2177,Z2177⟩,⟨(R u126 Z3205 126),Z7202,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z571 u28 28),Z4510,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1496 u125 125),(R (R Z5328 u26 26) u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 Z2367 62),(R (R Z6749 u68 68) u80 80),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3469,(R (R Z7434 u28 28) u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z823 1),(R Z4847 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),Z5472,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2638 u52 52),Z6885,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3674,Z7639,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3758,Z7729,(R u1 Z13 1)⟩,⟨Z897,(R Z4908 u84 84),Z897,Z897⟩,⟨Z1762,(R Z5573 u117 117),Z1762,Z1762⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6913,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨Z247,(R (R (R Z3986 u26 26) u76 76) u90 90),Z247,Z247⟩,⟨Z1114,(R (R Z5069 u84 84) u117 117),Z1114,Z1114⟩,⟨(R u7 Z1986 7),(R Z5802 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),Z7091,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4267 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1364 u28 28),Z5228,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2244,(R Z6410 u28 28),Z2244,Z2244⟩,⟨Z3321,(R Z7245 u111 111),Z3321,Z3321⟩⟩,⟨⟨Z667,(R Z4736 u76 76),Z667,Z667⟩,⟨Z1574,(R (R Z5356 u26 26) u90 90),Z1574,Z1574⟩,⟨Z2463,(R (R Z6788 u68 68) u80 80),Z2463,Z2463⟩,⟨Z3525,(R Z7491 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3803,(R Z7754 u28 28),(R u65 Z30 65)⟩,⟨Z942,(R (R Z4946 u26 26) u90 90),Z942,Z942⟩,⟨(R Z1816 u107 107),Z5632,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 Z2781 62),Z6965,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4046 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1141 7),(R Z5089 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2055 u56 56),(R Z5974 u68 68),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3031 57),(R (R Z7134 u28 28) u111 111),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4298 u26 26) u90 90) u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1388,(R Z5273 u117 117),Z1388,Z1388⟩,⟨Z2260,Z6638,Z2260,Z2260⟩,⟨Z3375,Z7274,Z3375,Z3375⟩⟩,⟨⟨Z705,(R Z4783 u76 76),Z705,Z705⟩,⟨Z1602,(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),Z1602,Z1602⟩,⟨(R u57 Z2521 57),(R (R Z6829 u28 28) u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3594,(R Z7530 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,Z7808,(R u65 Z66 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z4990,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1844 u52 52),(R Z5673 u107 107),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u120 Z2859 120),Z7011,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,(R Z5151 u84 84),Z1182,Z1182⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6073,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u116 Z3105 116),Z7183,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z547,Z4400,Z547,Z547⟩,⟨(R Z1469 u30 30),(R (R Z5313 u26 26) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u109 Z2330 109),(R Z6734 u68 68),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3430,Z7378,Z3430,Z3430⟩⟩,⟨⟨Z770,(R Z4812 u76 76),Z770,Z770⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R (R Z5414 u26 26) u90 90) u117 117),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u116 Z2598 116),(R Z6859 u68 68),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3645,(R Z7593 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z159,Z3882,Z159,Z159⟩,⟨Z1082,Z5037,Z1082,Z1082⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5754 u107 107),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u57 Z2940 57),Z7064,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4192 u26 26) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u120 Z1228 120),(R (R Z5189 u84 84) u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2186,(R Z6294 u80 80),Z2186,Z2186⟩,⟨(R u126 Z3209 126),Z7210,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4575 u117 117),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u126 Z1530 126),(R (R Z5334 u26 26) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R (R Z6754 u28 28) u68 68),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3475,(R (R Z7446 u28 28) u80 80),Z3475,Z3475⟩⟩,⟨⟨(R u65 Z840 65),(R Z4862 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1704 65),(R Z5480 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2644 116),Z6889,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3691,Z7668,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3763,(R Z7737 u28 28),(R u1 Z17 1)⟩,⟨(R Z913 u84 84),(R Z4920 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1767,(R Z5583 u117 117),Z1767,Z1767⟩,⟨Z2722,Z6925,Z2722,Z2722⟩⟩,⟨⟨Z287,(R Z4002 u76 76),Z287,Z287⟩,⟨Z1121,(R (R (R Z5074 u26 26) u84 84) u90 90),Z1121,Z1121⟩,⟨(R u7 Z1993 7),Z5845,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7100,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z453,(R (R Z4276 u26 26) u90 90),Z453,Z453⟩,⟨Z1369,Z5240,Z1369,Z1369⟩,⟨Z2248,Z6502,Z2248,Z2248⟩,⟨Z3328,(R Z7252 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z683,(R Z4746 u76 76),Z683,Z683⟩,⟨Z1584,(R (R Z5361 u26 26) u90 90),Z1584,Z1584⟩,⟨(R Z2479 u64 64),(R (R Z6796 u28 28) u68 68),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3545,Z7505,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3821,(R Z7765 u28 28),(R u65 Z34 65)⟩,⟨Z961,(R (R Z4951 u26 26) u90 90),Z961,Z961⟩,⟨Z1820,Z5637,Z1820,Z1820⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6976,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4058 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R (R Z5106 u84 84) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 Z2075 120),(R (R Z5990 u28 28) u68 68),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z3045 121),Z7148,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z499,(R (R Z4307 u26 26) u90 90),Z499,Z499⟩,⟨Z1392,Z5292,Z1392,Z1392⟩,⟨Z2267,Z6698,Z2267,Z2267⟩,⟨Z3385,(R Z7294 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4787 u26 26) u76 76) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,(R (R Z5398 u26 26) u90 90),Z1606,Z1606⟩,⟨(R u121 Z2542 121),(R (R Z6839 u28 28) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3611,Z7557,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,Z7829,(R u65 Z70 65)⟩,⟨Z1046,Z5000,Z1046,Z1046⟩,⟨Z1849,(R Z5678 u107 107),Z1849,Z1849⟩,⟨(R u120 Z2907 120),(R Z7038 u80 80),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z334,(R Z4136 u84 84),Z334,Z334⟩,⟨Z1194,(R (R Z5159 u84 84) u107 107),Z1194,Z1194⟩,⟨Z2161,Z6114,Z2161,Z2161⟩,⟨(R Z3120 u128 128),(R Z7191 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z553,Z4466,Z553,Z553⟩,⟨Z1475,(R (R (R Z5318 u26 26) u90 90) u107 107),Z1475,Z1475⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R Z6739 u68 68),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨Z3445,(R Z7404 u80 80),Z3445,Z3445⟩⟩,⟨⟨Z775,(R Z4833 u76 76),Z775,Z775⟩,⟨(R u1 Z1663 1),Z5444,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z6865 u68 68),Z2613,Z2613⟩,⟨Z3653,Z7605,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z163,(R Z3895 u76 76),Z163,Z163⟩,⟨(R Z1100 u30 30),(R Z5043 u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u38 Z1929 38),(R Z5759 u107 107),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u57 Z2945 57),(R Z7073 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4220 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),(R (R Z5196 u26 26) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2196,(R Z6334 u80 80),Z2196,Z2196⟩,⟨(R Z3232 u64 64),(R Z7217 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z631,(R Z4602 u107 107),Z631,Z631⟩,⟨(R u126 Z1542 126),(R (R Z5339 u26 26) u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2406,(R Z6760 u68 68),Z2406,Z2406⟩,⟨Z3500,(R (R Z7452 u28 28) u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4869 u76 76) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u38 Z1723 38),(R Z5512 u107 107),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u116 Z2648 116),Z6893,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3707,(R Z7693 u28 28),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R Z7743 u28 28),(R u65 Z21 65)⟩,⟨Z917,Z4936,Z917,Z917⟩,⟨Z1779,Z5591,Z1779,Z1779⟩,⟨Z2738,(R Z6939 u80 80),Z2738,Z2738⟩⟩,⟨⟨(R Z296 u102 102),(R Z4012 u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1126,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),Z1126,Z1126⟩,⟨(R u71 Z2007 71),(R Z5859 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7120,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4287 u26 26) u90 90),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1374,Z5246,Z1374,Z1374⟩,⟨Z2252,(R Z6522 u111 111),Z2252,Z2252⟩,⟨Z3341,Z7261,Z3341,Z3341⟩⟩,⟨⟨Z695,(R (R Z4755 u76 76) u84 84),Z695,Z695⟩,⟨Z1589,(R (R Z5376 u26 26) u90 90),Z1589,Z1589⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),(R Z6807 u68 68),(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,⟨Z3572,Z7518,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,Z7778,(R u1 Z38 1)⟩,⟨(R Z968 u84 84),Z4973,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1827,(R Z5649 u117 117),Z1827,Z1827⟩,⟨Z2836,Z6988,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z321 71),(R Z4087 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R Z5125 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),(R Z6002 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3057 121),(R Z7155 u111 111),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z518,Z4316,Z518,Z518⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5299 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2285,(R (R Z6716 u68 68) u80 80),Z2285,Z2285⟩,⟨Z3412,(R Z7300 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4793 u26 26) u76 76) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5403 u26 26) u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2560,(R (R Z6843 u28 28) u68 68),Z2560,Z2560⟩,⟨Z3616,(R Z7578 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3874,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1070,(R Z5017 u117 117),Z1070,Z1070⟩,⟨(R u116 Z1856 116),Z5691,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7046,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4162 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1206 u56 56),(R (R Z5164 u84 84) u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2167,Z6154,Z2167,Z2167⟩,⟨(R u62 Z3181 62),(R Z7195 u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z561,Z4486,Z561,Z561⟩,⟨Z1485,(R (R (R Z5323 u26 26) u90 90) u117 117),Z1485,Z1485⟩,⟨(R u62 Z2360 62),(R Z6744 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3454,(R Z7416 u80 80),Z3454,Z3454⟩⟩,⟨⟨Z783,(R (R Z4840 u76 76) u107 107),Z783,Z783⟩,⟨(R u65 Z1689 65),Z5466,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2633,(R (R Z6875 u68 68) u111 111),Z2633,Z2633⟩,⟨Z3661,Z7623,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3939 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1104,Z5056,Z1104,Z1104⟩,⟨(R u38 Z1939 38),Z5772,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u121 Z2949 121),(R Z7078 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4240 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R (R Z5202 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2204,(R Z6362 u28 28),Z2204,Z2204⟩,⟨Z3255,Z7223,Z3255,Z3255⟩⟩,⟨⟨(R u109 Z644 109),(R Z4659 u117 117),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1554,(R (R Z5345 u26 26) u90 90),Z1554,Z1554⟩,⟨(R Z2425 u45 45),(R Z6772 u68 68),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3506,(R (R Z7465 u80 80) u111 111),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4875 u76 76) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1740,(R Z5528 u117 117),Z1740,Z1740⟩,⟨Z2658,Z6897,Z2658,Z2658⟩,⟨Z3713,Z7705,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,Z7719,(R u1 Z6 1)⟩,⟨(R Z885 u26 26),(R Z4904 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1759 u102 102),(R Z5568 u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6909,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3982 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1110,(R Z5066 u84 84),Z1110,Z1110⟩,⟨Z1977,(R (R Z5798 u107 107) u117 117),Z1977,Z1977⟩,⟨(R u121 Z2956 121),Z7087,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4262 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1361,Z5221,Z1361,Z1361⟩,⟨Z2212,Z6386,Z2212,Z2212⟩,⟨Z3317,Z7241,Z3317,Z3317⟩⟩,⟨⟨Z657,Z4730,Z657,Z657⟩,⟨Z1562,(R (R Z5351 u26 26) u90 90),Z1562,Z1562⟩,⟨Z2458,(R (R Z6784 u68 68) u80 80),Z2458,Z2458⟩,⟨Z3519,(R (R Z7483 u80 80) u111 111),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3787,(R Z7750 u28 28),(R u65 Z27 65)⟩,⟨Z935,(R (R Z4942 u26 26) u90 90),Z935,Z935⟩,⟨(R Z1813 u107 107),(R (R Z5621 u107 107) u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2772,Z6958,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z306 7),(R Z4030 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),(R Z5962 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),(R Z7130 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4294 u26 26) u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1384,Z5257,Z1384,Z1384⟩,⟨Z2257,Z6602,Z2257,Z2257⟩,⟨Z3357,(R Z7269 u111 111),Z3357,Z3357⟩⟩,⟨⟨(R Z702 u80 80),(R Z4774 u76 76),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1598,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1598,Z1598⟩,⟨(R u57 Z2509 57),(R Z6814 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,(R Z7526 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,Z7799,(R u1 Z43 1)⟩,⟨Z982,Z4986,Z982,Z982⟩,⟨(R Z1839 u52 52),Z5667,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u120 Z2856 120),Z7002,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z327 71),Z4114,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R Z5136 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),Z6030,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7175,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4356 u117 117),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1447,(R Z5308 u117 117),Z1447,Z1447⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6731 u68 68),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3425,Z7332,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z748 71),(R Z4799 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1643,(R (R Z5410 u26 26) u90 90),Z1643,Z1643⟩,⟨(R Z2586 u52 52),(R Z6851 u68 68),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3627,(R Z7590 u28 28),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3879,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,(R Z5027 u107 107),Z1076,Z1076⟩,⟨Z1883,(R Z5703 u117 117),Z1883,Z1883⟩,⟨(R u57 Z2935 57),(R Z7058 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4182 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1222,(R Z5185 u84 84),Z1222,Z1222⟩,⟨Z2180,Z6202,Z2180,Z2180⟩,⟨(R u126 Z3206 126),Z7203,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4554 u107 107),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1497 u125 125),(R (R Z5330 u26 26) u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z6750 u68 68),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3470,(R Z7437 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z825 1),(R Z4848 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1700 65),(R Z5474 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2640 116),(R Z6886 u80 80),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3675,(R Z7644 u28 28),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3759,(R Z7733 u28 28),(R u1 Z14 1)⟩,⟨Z909,(R Z4909 u84 84),Z909,Z909⟩,⟨(R Z1763 u102 102),Z5576,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 Z2706 116),Z6920,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u38 Z267 38),(R (R (R Z3988 u26 26) u76 76) u90 90),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1116,(R Z5071 u84 84),Z1116,Z1116⟩,⟨(R u7 Z1987 7),(R Z5806 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),Z7096,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z436,(R (R Z4273 u26 26) u90 90),Z436,Z436⟩,⟨(R Z1365 u28 28),Z5230,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2245,Z6422,Z2245,Z2245⟩,⟨Z3322,(R Z7248 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z675 u30 30),(R Z4739 u76 76),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1580,(R (R Z5357 u26 26) u90 90),Z1580,Z1580⟩,⟨Z2472,(R (R Z6789 u68 68) u80 80),Z2472,Z2472⟩,⟨Z3528,Z7494,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3805,(R Z7759 u28 28),(R u65 Z31 65)⟩,⟨Z943,(R (R Z4947 u26 26) u90 90),Z943,Z943⟩,⟨(R Z1817 u107 107),Z5633,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6972 u28 28),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4050 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),(R Z5097 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2062 120),(R Z5978 u68 68),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3032 57),Z7138,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z493,(R (R (R Z4299 u26 26) u90 90) u117 117),Z493,Z493⟩,⟨Z1389,(R Z5280 u107 107),Z1389,Z1389⟩,⟨Z2261,(R Z6642 u111 111),Z2261,Z2261⟩,⟨Z3378,(R Z7275 u111 111),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1603,(R (R (R Z5388 u26 26) u90 90) u107 107),Z1603,Z1603⟩,⟨(R u57 Z2524 57),(R Z6832 u68 68),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3595,Z7532,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R Z7812 u111 111),(R u65 Z67 65)⟩,⟨Z1023,Z4992,Z1023,Z1023⟩,⟨Z1845,(R Z5674 u107 107),Z1845,Z1845⟩,⟨(R u120 Z2860 120),Z7017,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1184,(R Z5152 u84 84),Z1184,Z1184⟩,⟨Z2136,Z6074,Z2136,Z2136⟩,⟨(R u116 Z3106 116),(R Z7185 u111 111),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z548,Z4404,Z548,Z548⟩,⟨(R Z1470 u30 30),(R (R Z5314 u26 26) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u109 Z2339 109),(R Z6735 u68 68),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3437,(R Z7398 u80 80),Z3437,Z3437⟩⟩,⟨⟨Z771,(R Z4813 u76 76),Z771,Z771⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5417 u26 26) u90 90),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u116 Z2599 116),(R (R Z6860 u68 68) u111 111),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3647,(R (R Z7594 u28 28) u111 111),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z160,Z3883,Z160,Z160⟩,⟨Z1088,(R Z5038 u117 117),Z1088,Z1088⟩,⟨(R u38 Z1925 38),(R Z5755 u107 107),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u57 Z2941 57),(R Z7069 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),Z4200,(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨(R Z1229 u84 84),(R (R Z5193 u26 26) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2187,(R (R Z6310 u28 28) u80 80),Z2187,Z2187⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7211,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4576 u117 117),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u126 Z1535 126),(R (R Z5335 u26 26) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2386 126),(R Z6756 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3489,(R (R Z7448 u28 28) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z843 65),(R Z4863 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,Z5489,Z1706,Z1706⟩,⟨(R u116 Z2645 116),Z6890,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3692,(R Z7688 u28 28),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,(R (R Z7738 u28 28) u111 111),(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4921 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1768,Z5586,Z1768,Z1768⟩,⟨Z2723,Z6928,Z2723,Z2723⟩⟩,⟨⟨Z290,(R Z4003 u76 76),Z290,Z290⟩,⟨Z1123,(R (R (R Z5075 u26 26) u84 84) u90 90),Z1123,Z1123⟩,⟨(R u7 Z1995 7),(R Z5849 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7103,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z455,(R (R (R Z4278 u26 26) u90 90) u107 107),Z455,Z455⟩,⟨Z1370,Z5241,Z1370,Z1370⟩,⟨Z2249,Z6506,Z2249,Z2249⟩,⟨Z3333,(R Z7253 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z684,(R Z4749 u76 76),Z684,Z684⟩,⟨Z1585,(R (R Z5362 u26 26) u90 90),Z1585,Z1585⟩,⟨(R Z2480 u64 64),(R Z6799 u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3546,Z7508,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z35,Z3823,Z7769,Z35⟩,⟨(R Z964 u84 84),Z4959,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1822,(R Z5639 u117 117),Z1822,Z1822⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6978,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4059 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),(R (R Z5118 u84 84) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2076 120),(R Z5994 u68 68),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z3046 121),(R Z7149 u111 111),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z503,(R (R Z4308 u26 26) u90 90),Z503,Z503⟩,⟨Z1393,(R Z5294 u117 117),Z1393,Z1393⟩,⟨Z2279,(R Z6713 u68 68),Z2279,Z2279⟩,⟨Z3386,(R Z7295 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4789 u26 26) u76 76) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1614,Z1614⟩,⟨(R u121 Z2547 121),(R (R Z6840 u28 28) u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,(R Z7568 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,Z7839,(R u65 Z71 65)⟩,⟨Z1049,Z5001,Z1049,Z1049⟩,⟨(R u116 Z1850 116),(R Z5679 u107 107),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u120 Z2908 120),Z7042,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4138 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1196,(R (R Z5160 u84 84) u107 107),Z1196,Z1196⟩,⟨Z2162,(R Z6130 u28 28),Z2162,Z2162⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7192 u28 28) u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z555,Z4476,Z555,Z555⟩,⟨Z1476,(R (R Z5320 u26 26) u90 90),Z1476,Z1476⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6740 u68 68),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3446,(R Z7407 u80 80),Z3446,Z3446⟩⟩,⟨⟨Z777,(R Z4836 u76 76),Z777,Z777⟩,⟨(R u1 Z1669 1),Z5447,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2626,(R (R Z6866 u68 68) u111 111),Z2626,Z2626⟩,⟨Z3654,Z7608,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z164,(R Z3903 u84 84),Z164,Z164⟩,⟨(R Z1101 u30 30),Z5045,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u38 Z1931 38),(R Z5760 u107 107),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z2946 57),(R Z7074 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4226,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1276 121),(R (R Z5198 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,Z6350,Z2198,Z2198⟩,⟨(R Z3233 u64 64),Z7219,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u109 Z632 109),(R Z4614 u107 107),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u126 Z1546 126),(R (R Z5340 u26 26) u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2407,(R (R Z6761 u68 68) u111 111),Z2407,Z2407⟩,⟨Z3501,(R Z7454 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4870 u76 76) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 Z1724 38),Z5520,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u116 Z2649 116),Z6894,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3708,(R Z7696 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3782,(R Z7744 u28 28),(R u65 Z22 65)⟩,⟨Z922,(R (R Z4937 u26 26) u90 90),Z922,Z922⟩,⟨Z1787,Z5596,Z1787,Z1787⟩,⟨Z2740,(R Z6942 u80 80),Z2740,Z2740⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4014 u76 76) u107 107),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1127,(R (R (R Z5081 u26 26) u84 84) u90 90),Z1127,Z1127⟩,⟨(R u71 Z2010 71),(R Z5865 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3018,Z7121,Z3018,Z3018⟩⟩,⟨⟨Z473,(R (R Z4288 u26 26) u90 90),Z473,Z473⟩,⟨Z1375,Z5248,Z1375,Z1375⟩,⟨Z2253,(R Z6542 u28 28),Z2253,Z2253⟩,⟨Z3351,(R Z7262 u111 111),Z3351,Z3351⟩⟩,⟨⟨Z696,(R (R (R Z4759 u76 76) u84 84) u107 107),Z696,Z696⟩,⟨Z1592,(R (R Z5377 u26 26) u90 90),Z1592,Z1592⟩,⟨(R (R (R Z2504 u80 80) u111 111) u128 128),(R (R Z6808 u28 28) u68 68),(R (R (R Z2504 u80 80) u111 111) u128 128),(R (R (R Z2504 u80 80) u111 111) u128 128)⟩,⟨Z3574,(R Z7522 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3833,Z7783,(R u1 Z39 1)⟩,⟨Z969,Z4979,Z969,Z969⟩,⟨Z1829,Z5652,Z1829,Z1829⟩,⟨Z2838,(R Z6993 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z322 71),(R Z4088 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R Z5128 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2091 57),(R Z6003 u68 68),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3059 121),Z7157,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z519,Z4322,Z519,Z519⟩,⟨(R (R Z1443 u76 76) u90 90),Z5301,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2289 u107 107),(R Z6717 u68 68),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3413,(R Z7303 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5404 u26 26) u90 90) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2581 u52 52),(R (R Z6844 u28 28) u68 68),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3617,Z7581,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3875,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1072 u117 117),Z5019,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u116 Z1858 116),(R Z5694 u117 117),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7048,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4163 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1207 u56 56),(R Z5172 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2171,Z6155,Z2171,Z2171⟩,⟨(R u62 Z3191 62),(R Z7197 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z564,Z4488,Z564,Z564⟩,⟨Z1487,(R (R Z5325 u26 26) u90 90),Z1487,Z1487⟩,⟨(R u62 (R u38 Z2362 38) 62),(R (R Z6745 u68 68) u111 111),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3455,(R Z7419 u80 80),Z3455,Z3455⟩⟩,⟨⟨Z811,(R Z4842 u76 76),Z811,Z811⟩,⟨(R u65 Z1692 65),Z5467,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2634 u52 52),(R (R Z6878 u68 68) u111 111),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3663,Z7629,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3947,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R (R (R Z5057 u26 26) u84 84) u90 90),Z1105,Z1105⟩,⟨(R u38 Z1940 38),Z5777,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u121 Z2951 121),(R (R Z7079 u80 80) u111 111),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4254 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1282 u90 90),(R (R Z5203 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2206,(R Z6363 u28 28),Z2206,Z2206⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R Z7224 u111 111),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z646,(R Z4660 u117 117),Z646,Z646⟩,⟨Z1555,(R (R Z5346 u26 26) u90 90),Z1555,Z1555⟩,⟨Z2426,(R (R Z6779 u68 68) u80 80),Z2426,Z2426⟩,⟨Z3508,(R Z7469 u80 80),Z3508,Z3508⟩⟩,⟨⟨Z859,(R Z4884 u76 76),Z859,Z859⟩,⟨Z1741,(R (R Z5555 u107 107) u117 117),Z1741,Z1741⟩,⟨Z2665,(R Z6898 u111 111),Z2665,Z2665⟩,⟨Z3716,Z7707,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,Z7723,(R u1 Z7 1)⟩,⟨Z887,(R (R (R Z4905 u26 26) u84 84) u90 90),Z887,Z887⟩,⟨(R Z1760 u102 102),Z5570,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u116 Z2700 116),Z6910,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3983 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1112,(R Z5067 u84 84),Z1112,Z1112⟩,⟨(R u7 Z1981 7),(R Z5800 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),Z7088,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4263 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1362 u28 28),Z5223,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2242,(R Z6390 u111 111),Z2242,Z2242⟩,⟨Z3318,Z7243,Z3318,Z3318⟩⟩,⟨⟨Z663,(R (R Z4733 u76 76) u84 84),Z663,Z663⟩,⟨Z1563,(R (R Z5353 u26 26) u90 90),Z1563,Z1563⟩,⟨Z2459,(R (R Z6785 u68 68) u80 80),Z2459,Z2459⟩,⟨Z3521,(R Z7485 u80 80),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3789,(R (R Z7751 u28 28) u111 111),(R u65 Z28 65)⟩,⟨Z938,(R (R (R Z4943 u26 26) u90 90) u107 107),Z938,Z938⟩,⟨Z1814,(R Z5623 u107 107),Z1814,Z1814⟩,⟨(R u62 Z2777 62),(R Z6961 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4034 u76 76) u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,(R Z5966 u68 68),Z2030,Z2030⟩,⟨(R u57 Z3029 57),(R Z7132 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4295 u26 26) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1385,(R Z5268 u107 107),Z1385,Z1385⟩,⟨Z2258,Z6614,Z2258,Z2258⟩,⟨Z3359,Z7271,Z3359,Z3359⟩⟩,⟨⟨Z703,(R (R Z4775 u76 76) u107 107),Z703,Z703⟩,⟨Z1600,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1600,Z1600⟩,⟨(R u57 Z2512 57),(R (R Z6815 u68 68) u111 111),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3591,(R Z7527 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,(R Z7800 u111 111),(R u1 Z44 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4987 u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1842 u52 52),(R Z5668 u117 117),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u120 Z2857 120),Z7005,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4124 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R (R Z5148 u84 84) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),Z6031,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7176,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4362,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1461,(R Z5309 u117 117),Z1461,Z1461⟩,⟨(R Z2294 u76 76),(R Z6732 u68 68),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3427,(R Z7333 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z759,(R Z4800 u76 76),Z759,Z759⟩,⟨(R Z1654 u128 128),(R (R Z5411 u26 26) u90 90),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2589 116),(R Z6856 u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3642,(R Z7591 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z156,Z3880,Z156,Z156⟩,⟨Z1077,(R Z5028 u107 107),Z1077,Z1077⟩,⟨(R Z1897 u45 45),(R Z5704 u117 117),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u57 Z2938 57),Z7059,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4190 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1223 120),(R Z5186 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2183,Z6206,Z2183,Z2183⟩,⟨(R u126 Z3207 126),Z7204,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z599,(R Z4556 u107 107),Z599,Z599⟩,⟨(R Z1498 u125 125),(R (R (R Z5331 u26 26) u90 90) u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z6751 u68 68),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3471,(R (R Z7444 u28 28) u80 80),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4859 u76 76) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1701 65),(R Z5476 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2642 116),Z6887,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3677,(R Z7648 u28 28),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3760,(R Z7734 u28 28),(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4914 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1764 u102 102),Z5579,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6922 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z268,(R Z3990 u76 76),Z268,Z268⟩,⟨Z1118,(R Z5072 u84 84),Z1118,Z1118⟩,⟨(R u7 Z1990 7),(R (R Z5807 u107 107) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7097 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z440,(R (R Z4274 u26 26) u90 90),Z440,Z440⟩,⟨(R Z1366 u28 28),(R Z5231 u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2246,Z6434,Z2246,Z2246⟩,⟨Z3323,(R Z7249 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z676 u30 30),(R Z4741 u76 76),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1582,(R (R Z5358 u26 26) u90 90),Z1582,Z1582⟩,⟨(R Z2475 u64 64),(R (R (R Z6790 u68 68) u80 80) u111 111),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3531,Z7497,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,(R (R Z7760 u28 28) u111 111),(R u65 Z32 65)⟩,⟨Z956,(R (R (R Z4948 u26 26) u90 90) u117 117),Z956,Z956⟩,⟨Z1818,(R Z5634 u117 117),Z1818,Z1818⟩,⟨(R u62 Z2790 62),Z6974,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4054,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),(R Z5102 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2064 120),(R Z5982 u68 68),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3033 57),Z7145,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z496,(R (R (R Z4300 u26 26) u90 90) u117 117),Z496,Z496⟩,⟨Z1390,(R Z5283 u107 107),Z1390,Z1390⟩,⟨Z2262,(R Z6678 u111 111),Z2262,Z2262⟩,⟨Z3382,Z7283,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4785 u26 26) u76 76) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1604,(R (R (R Z5389 u26 26) u90 90) u107 107),Z1604,Z1604⟩,⟨(R u121 Z2535 121),(R Z6834 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3606,Z7547,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,Z7823,(R u65 Z68 65)⟩,⟨Z1032,(R Z4993 u107 107),Z1032,Z1032⟩,⟨Z1846,(R Z5675 u107 107),Z1846,Z1846⟩,⟨(R Z2877 u117 117),Z7018,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4130 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1187,(R Z5155 u84 84),Z1187,Z1187⟩,⟨Z2157,Z6075,Z2157,Z2157⟩,⟨Z3107,(R Z7188 u80 80),Z3107,Z3107⟩⟩,⟨⟨Z550,(R Z4434 u107 107),Z550,Z550⟩,⟨(R Z1471 u30 30),(R (R Z5315 u26 26) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R Z6737 u68 68),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3441,(R Z7400 u80 80),Z3441,Z3441⟩⟩,⟨⟨Z773,(R Z4821 u76 76),Z773,Z773⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5422 u107 107),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u116 Z2602 116),(R Z6863 u68 68),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3649,(R Z7596 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z161,Z3885,Z161,Z161⟩,⟨(R Z1097 u30 30),Z5040,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u38 Z1927 38),(R Z5756 u107 107),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u57 Z2942 57),(R Z7071 u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z387,Z4216,Z387,Z387⟩,⟨Z1235,(R (R Z5194 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2188,(R Z6321 u80 80),Z2188,Z2188⟩,⟨Z3211,(R Z7212 u111 111),Z3211,Z3211⟩⟩,⟨⟨Z628,(R Z4594 u107 107),Z628,Z628⟩,⟨(R u126 Z1536 126),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2390 126),(R Z6757 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3491,(R (R Z7449 u28 28) u80 80),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4864 u76 76) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,Z5492,Z1712,Z1712⟩,⟨(R u116 Z2646 116),(R Z6891 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3694,(R Z7689 u28 28),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3776,(R Z7741 u28 28),(R u65 Z19 65)⟩,⟨(R Z915 u90 90),Z4925,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1770,Z5588,Z1770,Z1770⟩,⟨Z2729,(R (R Z6936 u28 28) u80 80),Z2729,Z2729⟩⟩,⟨⟨Z294,(R Z4004 u76 76),Z294,Z294⟩,⟨Z1124,(R (R (R Z5076 u26 26) u84 84) u90 90),Z1124,Z1124⟩,⟨(R u7 Z1996 7),Z5855,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7114,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z461 u26 26),(R (R (R Z4279 u26 26) u90 90) u107 107),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1372,Z5242,Z1372,Z1372⟩,⟨Z2250,Z6514,Z2250,Z2250⟩,⟨Z3337,(R (R Z7254 u28 28) u111 111),Z3337,Z3337⟩⟩,⟨⟨Z686,(R Z4750 u76 76),Z686,Z686⟩,⟨Z1586,(R (R (R Z5373 u26 26) u90 90) u107 107),Z1586,Z1586⟩,⟨Z2491,(R Z6801 u68 68),Z2491,Z2491⟩,⟨Z3547,(R Z7512 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,Z7771,(R u1 Z36 1)⟩,⟨(R Z966 u84 84),Z4960,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1823,Z5645,Z1823,Z1823⟩,⟨(R u126 Z2816 126),(R Z6982 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4060 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R Z5120 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2078 u102 102),(R Z5998 u68 68),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z3048 121),Z7153,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z514,(R (R Z4310 u26 26) u90 90),Z514,Z514⟩,⟨Z1427,Z5296,Z1427,Z1427⟩,⟨Z2280,(R Z6714 u68 68),Z2280,Z2280⟩,⟨Z3388,(R (R Z7297 u28 28) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5401 u26 26) u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R (R Z6841 u28 28) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3614,Z7570,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z88,Z3868,(R Z7843 u111 111),Z88⟩,⟨Z1051,Z5014,Z1051,Z1051⟩,⟨(R u116 Z1852 116),Z5688,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7043 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4142 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1203,(R (R (R Z5161 u84 84) u107 107) u117 117),Z1203,Z1203⟩,⟨Z2164,Z6138,Z2164,Z2164⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7193 u80 80),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z557,(R Z4478 u107 107),Z557,Z557⟩,⟨Z1481,(R (R Z5321 u26 26) u90 90),Z1481,Z1481⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R Z6741 u68 68),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨Z3447,(R Z7412 u80 80),Z3447,Z3447⟩⟩,⟨⟨Z779,(R Z4837 u76 76),Z779,Z779⟩,⟨(R u1 Z1672 1),Z5448,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2629,(R Z6868 u68 68),Z2629,Z2629⟩,⟨Z3656,Z7613,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z166,(R (R Z3911 u26 26) u90 90),Z166,Z166⟩,⟨(R Z1102 u30 30),Z5050,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u38 Z1933 38),Z5769,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u57 Z2947 57),(R Z7075 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4227,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1277 121),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2200,Z6354,Z2200,Z2200⟩,⟨(R Z3234 u64 64),Z7220,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u109 Z635 109),(R Z4618 u107 107),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1547 u90 90),(R (R Z5342 u26 26) u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2408,(R (R Z6764 u68 68) u80 80),Z2408,Z2408⟩,⟨Z3503,(R Z7457 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4871 u76 76) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1726,(R Z5523 u107 107),Z1726,Z1726⟩,⟨Z2651,Z6895,Z2651,Z2651⟩,⟨Z3710,Z7698,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3783,(R (R Z7745 u28 28) u111 111),(R u65 Z23 65)⟩,⟨Z924,(R (R Z4938 u26 26) u90 90),Z924,Z924⟩,⟨Z1788,(R Z5613 u117 117),Z1788,Z1788⟩,⟨Z2741,(R Z6949 u28 28),Z2741,Z2741⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4016 u76 76) u107 107),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1128,(R (R (R Z5082 u26 26) u84 84) u90 90),Z1128,Z1128⟩,⟨(R u71 Z2013 71),Z5868,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3019 57),Z7124,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z484,(R (R Z4290 u26 26) u90 90),Z484,Z484⟩,⟨Z1376,(R Z5249 u107 107),Z1376,Z1376⟩,⟨Z2254,(R Z6543 u28 28),Z2254,Z2254⟩,⟨Z3352,Z7265,Z3352,Z3352⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z4761 u76 76) u84 84),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1594,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1594,Z1594⟩,⟨(R (R (R Z2505 u80 80) u111 111) u128 128),(R Z6810 u68 68),(R (R (R Z2505 u80 80) u111 111) u128 128),(R (R (R Z2505 u80 80) u111 111) u128 128)⟩,⟨Z3575,(R Z7523 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3835,(R Z7791 u111 111),(R u1 Z40 1)⟩,⟨Z971,Z4981,Z971,Z971⟩,⟨Z1831,(R Z5663 u107 107),Z1831,Z1831⟩,⟨(R Z2848 u56 56),(R Z6994 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z324 71),Z4094,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),(R Z5131 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2097 57),(R Z6014 u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3069 u107 107),Z7163,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z531,Z4332,Z531,Z531⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5302,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6719 u68 68),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3415,(R Z7310 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1633,(R (R Z5406 u26 26) u90 90),Z1633,Z1633⟩,⟨(R Z2582 u52 52),(R (R (R Z6845 u28 28) u68 68) u111 111),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3618,Z7584,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3876,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1073 u117 117),Z5020,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u116 Z1861 116),Z5696,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u120 Z2920 120),Z7049,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4170 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1210,(R Z5173 u84 84),Z1210,Z1210⟩,⟨Z2173,(R Z6173 u80 80),Z2173,Z2173⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7198 u80 80),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z569 u28 28),Z4494,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1490,(R (R Z5326 u26 26) u90 90),Z1490,Z1490⟩,⟨(R u62 Z2364 62),(R Z6747 u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3456,(R (R Z7420 u80 80) u111 111),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z814 1),(R Z4843 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z5468,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2635 u52 52),(R Z6880 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3666,(R Z7633 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3974 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1106,(R Z5058 u84 84),Z1106,Z1106⟩,⟨(R u38 Z1945 38),Z5781,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u121 Z2952 121),Z7082,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4256 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,(R (R (R Z5204 u26 26) u90 90) u117 117),Z1341,Z1341⟩,⟨Z2207,Z6370,Z2207,Z2207⟩,⟨(R (R Z3259 u125 125) u128 128),Z7231,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z652,Z4666,Z652,Z652⟩,⟨Z1556,(R (R Z5347 u26 26) u90 90),Z1556,Z1556⟩,⟨(R Z2427 u45 45),(R (R Z6780 u68 68) u80 80),(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3509,(R Z7470 u80 80),Z3509,Z3509⟩⟩,⟨⟨Z864,(R Z4887 u76 76),Z864,Z864⟩,⟨Z1746,(R Z5557 u107 107),Z1746,Z1746⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6900,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3719,Z7708,Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34413 ok34413)
