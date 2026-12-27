import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s18559 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 134704671309866) (lf 155653) (lf 155653)) (node (lf 1433647) (lf 882809987951788094) (lf 1433647) (lf 1433647)) (lf 104576584825608357357961242) (lf 3195211)) (node (node (lf 10805715085) (lf 6272559594774731063308) (lf 10805715085) (lf 10805715085)) (lf 9076653869361651826838) (lf 108203214782563847118798918) (lf 6863008536317934354460)) (node (node (lf 972878685320413320) (lf 101165002768404) (lf 972878685320413320) (lf 972878685320413320)) (lf 106115691421873) (lf 1859763) (lf 7084369473998944649260)) (node (node (lf 2886000675) (lf 972886382169604132) (lf 2886000675) (lf 2886000675)) (lf 7315529797) (lf 3227913) (lf 9372062987713613070400))) (node (node (node (lf 1409392645) (lf 134704133947472) (lf 1409392645) (lf 1409392645)) (node (lf 12819226791) (lf 8560226107782356140102) (lf 12819226791) (lf 12819226791)) (lf 6241869909) (lf 3424613)) (node (node (lf 12013707411) (lf 7674539165976971395084) (lf 12013707411) (lf 12013707411)) (lf 855787295844221098) (lf 66527500755045) (lf 119857237147676)) (node (node (lf 15944730714125) (lf 1044936278686892054) (lf 15944730714125) (lf 15944730714125)) (lf 15235326147) (lf 17114800375) (lf 126455380754476)) (node (node (lf 10773348923200854310916) (lf 101166210727974) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 14027448523) (lf 3277079) (lf 1103463281693196296))) (node (node (node (lf 9664798852) (lf 7231862342004387381256) (lf 9664798852) (lf 9664798852)) (lf 483379) (lf 122610177917086) (lf 3252619)) (node (node (lf 14295408773) (lf 909828289194442764) (lf 14295408773) (lf 14295408773)) (lf 69823350956063) (lf 892973) (lf 105565330604086)) (node (node (lf 4228128799) (lf 8191246166121964421146) (lf 4228128799) (lf 4228128799)) (lf 116561454579844) (lf 1121531563521933496) (lf 9371927874227233570870)) (node (node (lf 126455515504802) (lf 999917876343980080) (lf 126455515504802) (lf 126455515504802)) (lf 14295916739) (lf 3195179) (lf 1103472078054785036))) (node (node (node (lf 1433745) (lf 8191237149027105013768) (lf 1433745) (lf 1433745)) (lf 11437512784544503578646) (lf 59930162274341) (lf 3539325)) (node (node (lf 12416376969) (lf 828750302298767380) (lf 12416376969) (lf 12416376969)) (lf 140200551866543) (lf 974931) (lf 125358553464916)) (node (node (lf 14966841503) (lf 999917875270238240) (lf 14966841503) (lf 14966841503)) (lf 5436399625) (lf 140204310257855) (lf 9371927876426256826426)) (node (node (lf 24741897609229) (lf 999907981276201030) (lf 24741897609229) (lf 24741897609229)) (lf 9003002018649834406036) (lf 3424567) (lf 134702523744288)))) (node (node (node (node (lf 1204357) (lf 16443441336) (lf 1204357) (lf 1204357)) (node (lf 7449485359) (lf 1044953873557291070) (lf 7449485359) (lf 7449485359)) (lf 122610379350171) (lf 3391829)) (node (node (lf 11879456905) (lf 7231790286609372577804) (lf 11879456905) (lf 11879456905)) (lf 16711688377) (lf 135805324288199) (lf 8486322014807327686684)) (node (node (lf 102814874558611) (lf 972891878654083092) (lf 102814874558611) (lf 102814874558611)) (lf 106115557105825) (lf 2007269) (lf 102266124582956)) (node (node (lf 12013838499) (lf 118758262554660) (lf 12013838499) (lf 12013838499)) (lf 12249124504285802479684) (lf 3195149) (lf 9150611997831264501844))) (node (node (node (lf 10000343173) (lf 5903588682303826657288) (lf 10000343173) (lf 10000343173)) (lf 11215908654132681342992) (lf 6241820701) (lf 3408231)) (node (node (lf 14161207443) (lf 7305631306099873546252) (lf 14161207443) (lf 14161207443)) (lf 12953559227) (lf 15638257893) (lf 8486529180390187106332)) (node (node (lf 121506840682637) (lf 8560181045397803286550) (lf 121506840682637) (lf 121506840682637)) (lf 14161633475) (lf 17114783927) (lf 7822257256844736544822)) (node (node (lf 1026915284114751620) (lf 972886382303821862) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14966972619) (lf 3277083) (lf 738665113934135304))) (node (node (node (lf 95118293082253) (lf 855785093397463048) (lf 95118293082253) (lf 95118293082253)) (lf 12282388643) (lf 6913040483) (lf 3449251)) (node (node (lf 3691175955) (lf 7231979437793722482700) (lf 3691175955) (lf 3691175955)) (lf 96114251522628260181950494) (lf 1648378493358686254) (lf 139650191573046)) (node (node (lf 4228112407) (lf 972868789714862112) (lf 4228112407) (lf 4228112407)) (lf 1630279) (lf 1007707) (lf 9371972910223507357750)) (node (node (lf 1400875) (lf 118760007991358) (lf 1400875) (lf 1400875)) (lf 981901281160872082) (lf 3457325) (lf 1103496267310956556))) (node (node (node (lf 1695919) (lf 8191246156226359771144) (lf 1695919) (lf 1695919)) (lf 105015777091735) (lf 13134568226422339960868) (lf 3441023)) (node (node (lf 12416360585) (lf 972865490374623252) (lf 12416360585) (lf 12416360585)) (lf 7084410014100092207262) (lf 1007667) (lf 1785946)) (node (node (lf 1297054836638056464) (lf 828759099465662500) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 7046995977) (lf 17114579134) (lf 9371981919621785370682)) (node (node (lf 97318390292645) (lf 1044946176573243466) (lf 97318390292645) (lf 97318390292645)) (lf 6376022039) (lf 3440955) (lf 1103473179177041956)))) (node (node (node (node (lf 1597587) (lf 1103492972534120516) (lf 1597587) (lf 1597587)) (node (lf 4228243495) (lf 8560181070686570725444) (lf 4228243495) (lf 4228243495)) (lf 122610245066955) (lf 3359063)) (node (node (lf 14027202705) (lf 972858892767887372) (lf 14027202705) (lf 14027202705)) (lf 11585104751532957909034) (lf 135805189808295) (lf 8486340029205837201436)) (node (node (lf 837756402579759250) (lf 828752501456273430) (lf 837756402579759250) (lf 837756402579759250)) (lf 869299194036617376) (lf 8121147495) (lf 8486367059599694495788)) (node (node (lf 15235080355) (lf 855785095410728998) (lf 15235080355) (lf 15235080355)) (lf 5436465223) (lf 3244303) (lf 126458467762266))) (node (node (node (lf 11074117765) (lf 828743704423596040) (lf 11074117765) (lf 11074117765)) (lf 12953460911) (lf 14832803997) (lf 3309935)) (node (node (lf 1220629) (lf 828753600296828940) (lf 1220629) (lf 1220629)) (lf 12953559197) (lf 15235375275) (lf 105564659515436)) (node (node (lf 8117288054694580748428) (lf 7674566195271317061658) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 6778560579) (lf 206716307161192) (lf 9150422830154240180278)) (node (node (lf 56628540137507) (lf 882806693846089776) (lf 56628540137507) (lf 56628540137507)) (lf 14027440272) (lf 3227941) (lf 1103489669972656136))) (node (node (node (lf 94568470126724) (lf 936849886690279432) (lf 94568470126724) (lf 94568470126724)) (lf 837769598262853778) (lf 1876195) (lf 3187075)) (node (node (lf 12282224791) (lf 972891878117212172) (lf 12282224791) (lf 12282224791)) (lf 140200686117051) (lf 15638077617) (lf 125356808634426)) (node (node (lf 10805829783) (lf 891813892027105312) (lf 10805829783) (lf 10805829783)) (lf 126457663250626) (lf 2007261) (lf 105565599039546)) (node (node (lf 11611234467) (lf 936856486981271620) (lf 11611234467) (lf 11611234467)) (lf 1531274456545771540) (lf 3309873) (lf 134702523645972))) (node (node (node (lf 2214731789) (lf 8560226073697495678984) (lf 2214731789) (lf 2214731789)) (lf 105015642841255) (lf 1099005867797004452) (lf 105563585773596)) (node (node (lf 14563942537) (lf 972874286467776532) (lf 14563942537) (lf 14563942537)) (lf 9371810785588483047582) (lf 13651140118577370775602) (lf 2031736)) (node (node (lf 12953329823) (lf 891813892295540772) (lf 12953329823) (lf 12953329823)) (lf 1486237360290619458) (lf 3293443) (lf 9371900858127027437632)) (node (node (lf 95119232770189) (lf 114361558220880) (lf 95119232770189) (lf 95119232770189)) (lf 1540295949250248726) (lf 3350935) (lf 891802894427799588)))) (node (node (node (node (lf 872488965) (lf 1103496271203270726) (lf 872488965) (lf 872488965)) (node (lf 11879702695) (lf 1044953873959944260) (lf 11879702695) (lf 11879702695)) (lf 999920078253867162) (lf 3318163)) (node (node (lf 1812127763) (lf 972859992279531532) (lf 1812127763) (lf 1812127763)) (lf 103916399583387) (lf 9076843046387410583718) (lf 8043735265026314502172)) (node (node (lf 981886983952621714) (lf 855785094336987158) (lf 981886983952621714) (lf 981886983952621714)) (lf 97322144410151951708749891) (lf 1040503) (lf 8412670155297269645356)) (node (node (lf 1351717) (lf 936849888703545382) (lf 1351717) (lf 1351717)) (lf 7449731147) (lf 3227925) (lf 139653412798566))) (node (node (node (lf 13221798021) (lf 828750301493461000) (lf 13221798021) (lf 13221798021)) (lf 12953460881) (lf 8523604059) (lf 3391859)) (node (node (lf 10537312403) (lf 828759097855049740) (lf 10537312403) (lf 10537312403)) (lf 35738356244535) (lf 15168258218) (lf 126455380754476)) (node (node (lf 8117414157133615890572) (lf 855785094605422618) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 6778691653) (lf 136905775456473) (lf 9150449851752004452406)) (node (node (lf 1324114369164197927) (lf 7231979457584931782704) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 745555) (lf 3227943) (lf 134704671031304))) (node (node (node (lf 647199) (lf 972881982243979272) (lf 647199) (lf 647199)) (lf 20669825044) (lf 15504007363) (lf 3416479)) (node (node (lf 14563860629) (lf 7231817312605183361044) (lf 14563860629) (lf 14563860629)) (lf 140200686117039) (lf 15570960560) (lf 125357211287616)) (node (node (lf 12819095707) (lf 972881983854592032) (lf 12819095707) (lf 12819095707)) (lf 5436399685) (lf 2089087) (lf 116560715481146)) (node (node (lf 837765199746654370) (lf 107764488454212) (lf 837765199746654370) (lf 837765199746654370)) (lf 121510599237829) (lf 3473717) (lf 134702523662358))) (node (node (node (lf 5435957257) (lf 5682263784414951669772) (lf 5435957257) (lf 5435957257)) (lf 7010591510958326464662) (lf 61029942616103) (lf 139648446742556)) (node (node (lf 972865490509791368) (lf 936849887495585812) (lf 972865490509791368) (lf 972865490509791368)) (lf 175926223028272) (lf 2023651) (lf 139653278580836)) (node (node (lf 12953329809) (lf 101166076510244) (lf 12953329809) (lf 12953329809)) (lf 5436432453) (lf 3547567) (lf 136352327729216)) (node (node (lf 792728653582860428) (lf 1044957171689521246) (lf 792728653582860428) (lf 792728653582860428)) (lf 16644776148) (lf 3522881) (lf 134704671260708))))) (node (node (node (node (node (lf 286725) (lf 134703329247300) (lf 286725) (lf 286725)) (node (lf 3288719403) (lf 972886383914434622) (lf 3288719403) (lf 3288719403)) (lf 104576584816600607743361050) (lf 3342667)) (node (node (lf 11879456909) (lf 6493920523659648335884) (lf 11879456909) (lf 11879456909)) (lf 12953526455) (lf 108203214755541699262988326) (lf 7084369465202851627036)) (node (node (lf 1269787) (lf 7674728321559367811092) (lf 1269787) (lf 1269787)) (lf 106115691389105) (lf 1728691) (lf 8412535047308448284716)) (node (node (lf 3422871587) (lf 972891879727824932) (lf 3422871587) (lf 3422871587)) (lf 5436383245) (lf 3260681) (lf 125358553464916))) (node (node (node (lf 2483200005) (lf 134705745428584) (lf 2483200005) (lf 2483200005)) (node (lf 1450033) (lf 1044953874094161990) (lf 1450033) (lf 1450033)) (lf 761947) (lf 3457381)) (node (node (lf 14161191059) (lf 972862191302819852) (lf 14161191059) (lf 14161191059)) (lf 855787295844221082) (lf 7047274597) (lf 125354795368476)) (node (node (lf 18143888187405) (lf 972881983183503382) (lf 18143888187405) (lf 18143888187405)) (lf 13624729795) (lf 16712130791) (lf 139649520484396)) (node (node (lf 125905692565637) (lf 7231979452087373643814) (lf 125905692565637) (lf 125905692565637)) (lf 14027448519) (lf 3293463) (lf 1103464381204840456))) (node (node (node (lf 1155085) (lf 828753600028393480) (lf 1155085) (lf 1155085)) (lf 417827) (lf 139652943790238) (lf 3375481)) (node (node (lf 117108525670533) (lf 936849886958714892) (lf 117108525670533) (lf 117108525670533)) (lf 69823216705591) (lf 69826438291535) (lf 1490998)) (node (node (lf 6375612447) (lf 999883787054333978) (lf 6375612447) (lf 6375612447)) (lf 125357547602052) (lf 1121531563521802424) (lf 125356540198966)) (node (node (lf 126456052375714) (lf 882809992917844030) (lf 126456052375714) (lf 126456052375714)) (lf 14295916691) (lf 3244331) (lf 1103473177566429196))) (node (node (node (lf 1695889) (lf 8560172030501967134728) (lf 1695889) (lf 1695889)) (lf 105015777091763) (lf 13134568226422340206660) (lf 3359103)) (node (node (lf 14563860617) (lf 7231844334202947633172) (lf 14563860617) (lf 14563860617)) (lf 140200551866527) (lf 974899) (lf 126458065109076)) (node (node (lf 8191210140627843104918) (lf 828753601907441700) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7047012361) (lf 17114775774) (lf 125356808634426)) (node (node (lf 26941055082509) (lf 1044943977549987910) (lf 26941055082509) (lf 26941055082509)) (lf 9002984002601856041108) (lf 3522871) (lf 101165808181280)))) (node (node (node (node (lf 1335429) (lf 134705745166440) (lf 1335429) (lf 1335429)) (node (lf 3154468903) (lf 7674737355146901635140) (lf 3154468903) (lf 3154468903)) (lf 121510733439179) (lf 3473749)) (node (node (lf 14026940553) (lf 7305577262904345001996) (lf 14026940553) (lf 14026940553)) (lf 136352328261814) (lf 135805324288167) (lf 9371765730346996776988)) (node (node (lf 120407060603027) (lf 8560226080294565445652) (lf 120407060603027) (lf 120407060603027)) (lf 869299194305118384) (lf 2007253) (lf 9371783753541599313964)) (node (node (lf 15235063971) (lf 828755801064947750) (lf 15235063971) (lf 15235063971)) (lf 12249124504285399777292) (lf 3244301) (lf 9371972926716181774420))) (node (node (node (lf 11074084997) (lf 828739306377019400) (lf 11074084997) (lf 11074084997)) (lf 1369129474381430800) (lf 761885) (lf 3457383)) (node (node (lf 12013756563) (lf 7674566187574735667212) (lf 12013756563) (lf 12013756563)) (lf 12685107373) (lf 16712016103) (lf 9371972895929856196636)) (node (node (lf 103914386137229) (lf 828750302701420570) (lf 103914386137229) (lf 103914386137229)) (lf 15235375299) (lf 16577781943) (lf 102266795671606)) (node (node (lf 125355399856260) (lf 999917875672891430) (lf 125355399856260) (lf 125355399856260)) (lf 14966972615) (lf 3178785) (lf 1103473177297993736))) (node (node (node (lf 95118293049477) (lf 882806691161735176) (lf 95118293049477) (lf 95118293049477)) (lf 12282388627) (lf 6913024067) (lf 3473785)) (node (node (lf 3691241495) (lf 972885281047347212) (lf 3691241495) (lf 3691241495)) (lf 106115691405495) (lf 1648386740299874350) (lf 105565599039546)) (node (node (lf 6375596055) (lf 972874287273082912) (lf 6375596055) (lf 6375596055)) (lf 647239) (lf 1007675) (lf 9371981917422762115126)) (node (node (lf 1342097980676988962) (lf 999903583229689918) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1744981) (lf 3178801) (lf 134704671064076))) (node (node (node (lf 113261375897744) (lf 8560181037701221892104) (lf 113261375897744) (lf 113261375897744)) (lf 135802505339063) (lf 128108474425509) (lf 3539327)) (node (node (lf 14563844233) (lf 972867689397911572) (lf 14563844233) (lf 14563844233)) (lf 9371810785588751548590) (lf 811091) (lf 139652607492186)) (node (node (lf 1297071879269629968) (lf 7231916400593078714404) (lf 1297071879269629968) (lf 1297071879269629968)) (lf 7047094281) (lf 3195139) (lf 9372062984415078187066)) (node (node (lf 103915728511147) (lf 118761215950928) (lf 103915728511147) (lf 103915728511147)) (lf 6375923735) (lf 3244351) (lf 134702523777060)))) (node (node (node (node (lf 1597603) (lf 1103496271069052996) (lf 1597603) (lf 1597603)) (node (lf 7449468967) (lf 972891881875308612) (lf 7449468967) (lf 7449468967)) (lf 122610245066907) (lf 3408215)) (node (node (lf 1204243) (lf 8191020978444014092300) (lf 1204243) (lf 1204243)) (lf 11585104751532957909018) (lf 1108013067185963206) (lf 9371783744745506291740)) (node (node (lf 981871590655615122) (lf 7231862349700968775702) (lf 981871590655615122) (lf 981871590655615122)) (lf 869298094524989600) (lf 991351) (lf 9150449846254446313516)) (node (node (lf 12013887651) (lf 882806693175001126) (lf 12013887651) (lf 12013887651)) (lf 7449747535) (lf 3260687) (lf 136354072559706))) (node (node (node (lf 13221601413) (lf 7674512142180183867400) (lf 13221601413) (lf 13221601413)) (lf 106114751766673) (lf 121510666338460) (lf 3342703)) (node (node (lf 5704425491) (lf 972868788372684812) (lf 5704425491) (lf 5704425491)) (lf 12684992669) (lf 1851594) (lf 116559775957036)) (node (node (lf 8117414157133615939732) (lf 972865490777276442) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 696389) (lf 206716307161192) (lf 7822284278442500816950)) (node (node (lf 56628540203047) (lf 891813893100847152) (lf 56628540203047) (lf 56628540203047)) (lf 1728595) (lf 3309861) (lf 1103490769484300296))) (node (node (node (lf 385041) (lf 118759604944904) (lf 385041) (lf 385041)) (lf 20669939748) (lf 15369789635) (lf 3219847)) (node (node (lf 100615985488019) (lf 999876090472939532) (lf 100615985488019) (lf 100615985488019)) (lf 106115691372719) (lf 1900752) (lf 139650460008506)) (node (node (lf 12819112095) (lf 936849888300892192) (lf 12819112095) (lf 12819112095)) (lf 15436669122) (lf 2007229) (lf 8412580091001303466042)) (node (node (lf 12550774955) (lf 118760410644548) (lf 12550774955) (lf 12550774955)) (lf 1531274456545656852) (lf 3375413) (lf 101165002874900))) (node (node (node (lf 3288473613) (lf 1044953869933412360) (lf 3288473613) (lf 3288473613)) (lf 105015642841239) (lf 1099004218327990436) (lf 1277980)) (node (node (lf 14564139169) (lf 855785094202769428) (lf 14564139169) (lf 14564139169)) (lf 9371806279240076607646) (lf 2023669) (lf 2080894)) (node (node (lf 10805813393) (lf 118759605174308) (lf 10805813393) (lf 10805813393)) (lf 14698537163) (lf 3318163) (lf 9371927879724791709760)) (node (node (lf 103915460059277) (lf 122060287705182) (lf 103915460059277) (lf 103915460059277)) (lf 1540295950055555094) (lf 3375425) (lf 1103492970386636836)))) (node (node (node (node (lf 1409359877) (lf 134704671539270) (lf 1409359877) (lf 1409359877)) (node (lf 12819243183) (lf 118760410038340) (lf 12819243183) (lf 12819243183)) (lf 999920078253801626) (lf 3514795)) (node (node (lf 5570224147) (lf 828747003226963980) (lf 5570224147) (lf 5570224147)) (lf 105015911276715) (lf 1108013067185733798) (lf 116558702215196)) (node (node (lf 1286173) (lf 882806692101259286) (lf 1286173) (lf 1286173)) (lf 13356277955) (lf 8523800631) (lf 9371900847131911159852)) (node (node (lf 6778298403) (lf 118759605190694) (lf 6778298403) (lf 6778298403)) (lf 6375989319) (lf 3162391) (lf 139654620758136))) (node (node (node (lf 1122313) (lf 972865489569316872) (lf 1122313) (lf 1122313)) (lf 864788446912544912) (lf 140202699612367) (lf 3424627)) (node (node (lf 14295408787) (lf 855785093665898508) (lf 14295408787) (lf 14295408787)) (lf 69823350956091) (lf 15168258218) (lf 136350985551916)) (node (node (lf 1302559) (lf 882806692369694746) (lf 1302559) (lf 1302559)) (lf 125908377182403) (lf 136905775456441) (lf 8412670160794827784246)) (node (node (lf 10847144912193109418018) (lf 972881984928333872) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 680003) (lf 3260711) (lf 1103509461182251016))) (node (node (node (lf 647215) (lf 7305793433487435923464) (lf 647215) (lf 647215)) (lf 1499191) (lf 1859779) (lf 3441021)) (node (node (lf 10805764233) (lf 7305604288900155785236) (lf 10805764233) (lf 10805764233)) (lf 140200686117023) (lf 15570960560) (lf 126456722931776)) (node (node (lf 14966579355) (lf 972885282389524512) (lf 14966579355) (lf 14966579355)) (lf 7047012421) (lf 69826438225983) (lf 9371900854828492554298)) (node (node (lf 1417261) (lf 909835988728627270) (lf 1417261) (lf 1417261)) (lf 119311307415701) (lf 3522869) (lf 134704671146006))) (node (node (node (lf 3288604689) (lf 5903624713299868942348) (lf 3288604689) (lf 3288604689)) (lf 9076653869361651925158) (lf 57731273252903) (lf 7822194192156302082076)) (node (node (lf 972878685320429716) (lf 118759605043220) (lf 972878685320429716) (lf 972878685320429716)) (lf 175926223028256) (lf 2023635) (lf 136354877866086)) (node (node (lf 864779649745649808) (lf 7231979450987862016036) (lf 864779649745649808) (lf 864779649745649808)) (lf 5436432397) (lf 3383707) (lf 8486529200181396406336)) (node (node (lf 846773498580123788) (lf 127555697754216) (lf 846773498580123788) (lf 846773498580123788)) (lf 1794139) (lf 3547567) (lf 1103509463061299236))))) (node (node (node (node (node (lf 286739) (lf 134703463465030) (lf 286739) (lf 286739)) (node (lf 3288719399) (lf 972891881472655422) (lf 3288719399) (lf 3288719399)) (lf 122610379350227) (lf 3391821)) (node (node (lf 14026940557) (lf 828743704692031500) (lf 14026940557) (lf 14026940557)) (lf 136902151184567) (lf 128108608643271) (lf 7822239228152575868956)) (node (node (lf 10404368998033204142098) (lf 972885281584218132) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115691323553) (lf 1108019663920054450) (lf 9371765739143089799212)) (node (node (lf 11208532131) (lf 999917875538673700) (lf 11208532131) (lf 11208532131)) (lf 7315529741) (lf 3293449) (lf 136353669906516))) (node (node (node (lf 4630814725) (lf 5460866824533992112136) (lf 4630814725) (lf 4630814725)) (node (lf 11215908654132681342992) (lf 118760544256070) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 6241869853) (lf 3506533)) (node (node (lf 10403111059) (lf 828750301761896460) (lf 10403111059) (lf 10403111059)) (lf 846779546229620890) (lf 8121032807) (lf 126454307012636)) (node (node (lf 103914386186381) (lf 972885281718435862) (lf 103914386186381) (lf 103914386186381)) (lf 14161600707) (lf 16712130743) (lf 9150611975841031946284)) (node (node (lf 94569074278532) (lf 972881984257245222) (lf 94569074278532) (lf 94569074278532)) (lf 14966989007) (lf 3195163) (lf 1103469878763061256))) (node (node (node (lf 3020136461) (lf 972868788104249352) (lf 3020136461) (lf 3020136461)) (lf 3959873587) (lf 1144036915530023070) (lf 3408249)) (node (node (lf 954848892909928580) (lf 118759604977676) (lf 954848892909928580) (lf 954848892909928580)) (lf 96111964126363120197550110) (lf 69826438291503) (lf 125356540198966)) (node (node (lf 2080595991) (lf 7231862355198526914592) (lf 2080595991) (lf 2080595991)) (lf 1026937276495052932) (lf 1121530463204868280) (lf 126456051843126)) (node (node (lf 126456052433063) (lf 891817192172601406) (lf 126456052433063) (lf 126456052433063)) (lf 14698569923) (lf 3260715) (lf 134702523580428))) (node (node (node (lf 1433759) (lf 7674737322161552801800) (lf 1433759) (lf 1433759)) (lf 101717107957927) (lf 13134568226422340206628) (lf 3383707)) (node (node (lf 14564139159) (lf 7305631310497920057364) (lf 14564139159) (lf 14564139159)) (lf 140200551833775) (lf 1007715) (lf 136353669906516)) (node (node (lf 1318945) (lf 7231871364596804927524) (lf 1318945) (lf 1318945)) (lf 7047094341) (lf 17114775742) (lf 136351925076026)) (node (node (lf 59926672416805) (lf 108864000081990) (lf 59926672416805) (lf 59926672416805)) (lf 9003002017000365523092) (lf 3359035) (lf 134704671227936)))) (node (node (node (node (lf 1597573) (lf 134704671473726) (lf 1597573) (lf 1597573)) (node (lf 4228243499) (lf 972886384317087812) (lf 4228243499) (lf 4228243499)) (lf 121510733439131) (lf 3490133)) (node (node (lf 11879587985) (lf 7453151215494289850380) (lf 11879587985) (lf 11879587985)) (lf 1531963) (lf 128108608413863) (lf 7084387479601361141788)) (node (node (lf 120409073885339) (lf 999917874464931860) (lf 120409073885339) (lf 120409073885339)) (lf 869299194305118368) (lf 2023543) (lf 105564659515436)) (node (node (lf 11476983971) (lf 828759099599880230) (lf 11476983971) (lf 11476983971)) (lf 1695823) (lf 3162383) (lf 9372062998708729348180))) (node (node (node (lf 13221568645) (lf 5682263782215928414216) (lf 13221568645) (lf 13221568645)) (lf 106114751783085) (lf 14832853205) (lf 3244399)) (node (node (lf 14161240211) (lf 972865489837752332) (lf 14161240211) (lf 14161240211)) (lf 12685107357) (lf 16712016101) (lf 100067101294636)) (node (node (lf 121506572181645) (lf 7231844337501482516506) (lf 121506572181645) (lf 121506572181645)) (lf 8338874188302428700867) (lf 1144050661371723958) (lf 8412553067204515938358)) (node (node (lf 1026915284114751620) (lf 828759099868315690) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1712209) (lf 3211553) (lf 134702523547656))) (node (node (node (lf 85771571798148) (lf 891813890416492552) (lf 85771571798148) (lf 85771571798148)) (lf 12550824099) (lf 6913024035) (lf 3506553)) (node (node (lf 1252030385236402194) (lf 8191246158425383026700) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 106115691405487) (lf 13503584176538181550126) (lf 116560715481146)) (node (node (lf 6375858207) (lf 855785095008075808) (lf 6375858207) (lf 6375858207)) (lf 843847) (lf 893021) (lf 9372062982216054931510)) (node (node (lf 1342104577880973346) (lf 891820490707484740) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 51132995510293) (lf 3211569) (lf 1103509461450686476))) (node (node (node (lf 1187857) (lf 972891877848776712) (lf 1187857) (lf 1187857)) (lf 101717107859607) (lf 128108474179749) (lf 94568469331996)) (node (node (lf 14564139157) (lf 828753600833699860) (lf 14564139157) (lf 14564139157)) (lf 9371810785588751548574) (lf 811059) (lf 1867876)) (node (node (lf 10805829789) (lf 972874287541518372) (lf 10805829789) (lf 10805829789)) (lf 1477237857080344584) (lf 3227907) (lf 8043735284817523802176)) (node (node (lf 97318390292621) (lf 999913478834339920) (lf 97318390292621) (lf 97318390292621)) (lf 1540295950055653446) (lf 3277119) (lf 101166076616740)))) (node (node (node (node (lf 106663500726404) (lf 134704671522884) (lf 106663500726404) (lf 106663500726404)) (node (lf 7449600047) (lf 8191291225207982391364) (lf 7449600047) (lf 7449600047)) (lf 122610245001371) (lf 3359067)) (node (node (lf 1543675923) (lf 8559955859918876213260) (lf 1543675923) (lf 1543675923)) (lf 11585104749883086422042) (lf 1108013067185963174) (lf 7822284264148849655836)) (node (node (lf 981886983952629915) (lf 828753600967917590) (lf 981886983952629915) (lf 981886983952629915)) (lf 5033730115) (lf 8121147447) (lf 9371810775139363586092)) (node (node (lf 15235113123) (lf 891813892429758502) (lf 15235113123) (lf 15235113123)) (lf 5302214727) (lf 3293455) (lf 9372063002007264231514))) (node (node (node (lf 11074183301) (lf 5903651732698609958920) (lf 11074183301) (lf 11074183301)) (lf 12953460909) (lf 1826911) (lf 3482023)) (node (node (lf 5704491029) (lf 8191102043237306908684) (lf 5704491029) (lf 5704491029)) (lf 864795044787617948) (lf 1851562) (lf 1409068)) (node (node (lf 8117414157133615939724) (lf 828753601236353050) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 827461) (lf 25233924214) (lf 8412580088802280210486)) (node (node (lf 1324087980348203042) (lf 118759605272624) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 696403) (lf 3162407) (lf 1103492968507588616))) (node (node (node (lf 647185) (lf 999900281473581064) (lf 647185) (lf 647185)) (lf 20669939732) (lf 15369789603) (lf 3375485)) (node (node (lf 100066162565266) (lf 972859992816402452) (lf 100066162565266) (lf 100066162565266)) (lf 106115691372703) (lf 1900720) (lf 116561118134336)) (node (node (lf 14966595743) (lf 118759605141536) (lf 14966595743) (lf 14966595743)) (lf 15436726471) (lf 1810621) (lf 8486367067296275890234)) (node (node (lf 12550791339) (lf 999906881764573252) (lf 12550791339) (lf 12550791339)) (lf 121510599237843) (lf 3391797) (lf 134704671129620))) (node (node (node (lf 2214731785) (lf 118756383506440) (lf 2214731785) (lf 2214731785)) (lf 100617327796375) (lf 1892455) (lf 125354795368476)) (node (node (lf 14564139145) (lf 882806691967041556) (lf 14564139145) (lf 14564139145)) (lf 1581121) (lf 2007267) (lf 126459138850916)) (node (node (lf 12953329821) (lf 999900283352629284) (lf 12953329821) (lf 12953329821)) (lf 14698504387) (lf 3449251) (lf 125357211287616)) (node (node (lf 97318390243469) (lf 127557845844072) (lf 97318390243469) (lf 97318390243469)) (lf 12618104422855913029654) (lf 3408193) (lf 1103496268921569316)))) (node (node (node (node (lf 2483101701) (lf 1103509465343000646) (lf 2483101701) (lf 2483101701)) (node (lf 11745452199) (lf 972891882009526342) (lf 11745452199) (lf 11745452199)) (lf 990912328639266970) (lf 3375461)) (node (node (lf 10134659219) (lf 7231817308207136849932) (lf 10134659219) (lf 10134659219)) (lf 105015911211163) (lf 1108012517094375590) (lf 8486457122796149047324)) (node (node (lf 18143888236565) (lf 891813891356016662) (lf 18143888236565) (lf 18143888236565)) (lf 13624713411) (lf 974951) (lf 119858310889516)) (node (node (lf 6778363941) (lf 999900283486847014) (lf 6778363941) (lf 6778363941)) (lf 7449731143) (lf 3211543) (lf 9372063008604333998182))) (node (node (node (lf 145136608681988) (lf 8560009900915381501960) (lf 145136608681988) (lf 145136608681988)) (lf 1466419) (lf 140202699612319) (lf 3473779)) (node (node (lf 10537312389) (lf 882806691430170636) (lf 10537312389) (lf 10537312389)) (lf 69823350956087) (lf 893029) (lf 139649520484396)) (node (node (lf 2214846491) (lf 891813891624452122) (lf 2214846491) (lf 2214846491)) (lf 125908377182341) (lf 136904835801273) (lf 8486457137089800208438)) (node (node (lf 127005875298467) (lf 972885283463266352) (lf 127005875298467) (lf 127005875298467)) (lf 679955) (lf 3309863) (lf 134699302109192))) (node (node (node (lf 1216014783430770704) (lf 7674728314962298044424) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 34638307581975) (lf 1859747) (lf 3473789)) (node (node (lf 12416458903) (lf 7674539170375017906196) (lf 12416458903) (lf 12416458903)) (lf 105015911309471) (lf 1007735) (lf 139650862661696)) (node (node (lf 12819095703) (lf 972886381901168672) (lf 12819095703) (lf 12819095703)) (lf 4765294601) (lf 14093884496544902529086) (lf 119859250413626)) (node (node (lf 26941055131685) (lf 936857586492899398) (lf 26941055131685) (lf 26941055131685)) (lf 121510330671253) (lf 3359031) (lf 1103509462121775126))) (node (node (node (lf 5436088337) (lf 6051198665889813790732) (lf 5436088337) (lf 5436088337)) (lf 9076653869361651925142) (lf 61029808365607) (lf 94568469331996)) (node (node (lf 972878684649324680) (lf 999900282278887444) (lf 972878684649324680) (lf 972878684649324680)) (lf 175926222913568) (lf 2023603) (lf 139654620758136)) (node (node (lf 2617548835) (lf 8560145024297365651492) (lf 2617548835) (lf 2617548835)) (lf 7315480645) (lf 3178761) (lf 9371972915721065496640)) (node (node (lf 846771849111306380) (lf 7305793463174249873470) (lf 846771849111306380) (lf 846771849111306380)) (lf 52232909840411) (lf 3457347) (lf 134701181157412))))) (node (node (node (node (node (lf 1161964990027153412) (lf 134704134553680) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 4228259887) (lf 999917877283504190) (lf 4228259887) (lf 4228259887)) (lf 122610379350219) (lf 3375445)) (node (node (lf 10805715081) (lf 7010429357724455305228) (lf 10805715081) (lf 10805715081)) (lf 16711622839) (lf 128108608643239) (lf 8412535038512355262492)) (node (node (lf 10404369013426501148690) (lf 972886381095862292) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115557171377) (lf 2040053) (lf 7084387488397454164012)) (node (node (lf 11476967587) (lf 1044953871812460580) (lf 11476967587) (lf 11476967587)) (lf 7315431437) (lf 3178765) (lf 139652204838996))) (node (node (node (lf 9463472261) (lf 5682227753418909384712) (lf 9463472261) (lf 9463472261)) (node (lf 1369121227842879504) (lf 1044953874765250640) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 761941) (lf 3539301)) (node (node (lf 12013723795) (lf 7231844329804901122060) (lf 12013723795) (lf 12013723795)) (lf 855786745484361882) (lf 8121032805) (lf 139648446742556)) (node (node (lf 103914654638221) (lf 972886381230080022) (lf 103914654638221) (lf 103914654638221)) (lf 15235342531) (lf 17114783975) (lf 9371972904725949218860)) (node (node (lf 125355869642914) (lf 972885282792177702) (lf 125355869642914) (lf 125355869642914)) (lf 13893198023) (lf 3244315) (lf 1103472077786349576))) (node (node (node (lf 9887652997286160605188) (lf 828759097586614280) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 12550856883) (lf 139652943691934) (lf 3424633)) (node (node (lf 1237015) (lf 1044936278015803404) (lf 1237015) (lf 1237015)) (lf 96114251527134608588390430) (lf 1648386740300070958) (lf 126456051843126)) (node (node (lf 4228112411) (lf 828753601639006240) (lf 4228112411) (lf 4228112411)) (lf 125358554259588) (lf 1040507) (lf 8486529194683838267446)) (node (node (lf 1035927981531652258) (lf 936853188446388286) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 14698569875) (lf 3326251) (lf 1103490769752735756))) (node (node (node (lf 1695903) (lf 972886380290555912) (lf 1695903) (lf 1695903)) (lf 105015777091751) (lf 13134550210374361710628) (lf 3408255)) (node (node (lf 12416458901) (lf 7674566191972782178324) (lf 12416458901) (lf 12416458901)) (lf 140200551833759) (lf 1007699) (lf 139652204838996)) (node (node (lf 10625612834976808796176) (lf 828755800930730020) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 5436383241) (lf 140204243140798) (lf 9371972912422530613306)) (node (node (lf 11068532859376786292772) (lf 936859785516154954) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 9003002018649834291348) (lf 3391803) (lf 1103509462792863776)))) (node (node (node (node (lf 1335443) (lf 1103490773510832196) (lf 1335443) (lf 1335443)) (node (lf 7449468971) (lf 8191246189211708604484) (lf 7449468971) (lf 7449468971)) (lf 121510733373595) (lf 3539285)) (node (node (lf 14027071633) (lf 7674512144379207122956) (lf 14027071633) (lf 14027071633)) (lf 34638576050203) (lf 127008828350631) (lf 8412553052910864777244)) (node (node (lf 120409073868947) (lf 972865490508840982) (lf 120409073868947) (lf 120409073868947)) (lf 869299194305052832) (lf 8523817079) (lf 8412580083304722071596)) (node (node (lf 12013854883) (lf 972874287675736102) (lf 12013854883) (lf 12013854883)) (lf 5436465227) (lf 3211535) (lf 125358956118106))) (node (node (node (lf 10000375941) (lf 5903624711100845686792) (lf 10000375941) (lf 10000375941)) (lf 11879702701) (lf 14832853149) (lf 3285391)) (node (node (lf 7748434236364146507923) (lf 828752500785184780) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953559213) (lf 136355080093924) (lf 102266124582956)) (node (node (lf 6936696433977169445004) (lf 7305631313796454940698) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1613893) (lf 2039929) (lf 8486340043499488362550)) (node (node (lf 125355869642884) (lf 1044936280029069354) (lf 125355869642884) (lf 125355869642884)) (lf 663631) (lf 3277089) (lf 101164197568520))) (node (node (node (lf 94567664820356) (lf 909828288926007304) (lf 94567664820356) (lf 94567664820356)) (lf 12550824083) (lf 15504023779) (lf 3539321)) (node (node (lf 12282159251) (lf 7674755338759085572108) (lf 12282159251) (lf 12282159251)) (lf 106115691405471) (lf 13503584176538181550126) (lf 1523770)) (node (node (lf 10805829787) (lf 882806692772347936) (lf 10805829787) (lf 10805829787)) (lf 13826056386) (lf 208915397443676) (lf 7822284280641524072506)) (node (node (lf 11745468587) (lf 909834889216999492) (lf 11745468587) (lf 11745468587)) (lf 1531274456545771588) (lf 3244337) (lf 134699570544652))) (node (node (node (lf 1140957193) (lf 8191291192222633558024) (lf 1140957193) (lf 1140957193)) (lf 135802102669479) (lf 1099005867797004484) (lf 100066027552796)) (node (node (lf 12416458889) (lf 972868788909555732) (lf 12416458889) (lf 12416458889)) (lf 9371810785588751483038) (lf 679987) (lf 1884262)) (node (node (lf 106113677910173) (lf 882806693040783396) (lf 106113677910173) (lf 106113677910173)) (lf 1663051) (lf 3285391) (lf 116561118134336)) (node (node (lf 103915460059301) (lf 1044949475108126800) (lf 103915460059301) (lf 103915460059301)) (lf 1540295950055653398) (lf 3309887) (lf 1103489671851704356)))) (node (node (node (node (lf 1089541) (lf 1103509465208782916) (lf 1089541) (lf 1089541)) (node (lf 11879702699) (lf 8560226106682844512324) (lf 11879702699) (lf 11879702699)) (lf 999920078253867210) (lf 3391835)) (node (node (lf 1812111379) (lf 666609718046916620) (lf 1812111379) (lf 1812111379)) (lf 105016045559979) (lf 1044962122311188646) (lf 9371810766343270563868)) (node (node (lf 981886983818403986) (lf 972874286601994262) (lf 981886983818403986) (lf 981886983818403986)) (lf 5033746499) (lf 8523800679) (lf 116559775957036)) (node (node (lf 8338730055520019054755) (lf 909828290939273254) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6375989323) (lf 3326223) (lf 139653278580836))) (node (node (node (lf 13221666949) (lf 828747002958528520) (lf 13221666949) (lf 13221666949)) (lf 11879686289) (lf 6376087631) (lf 3359091)) (node (node (lf 10182981046450943836164) (lf 828755799320117260) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1564735) (lf 1654954) (lf 125355869110316)) (node (node (lf 8117414155484147122316) (lf 8191102050933888303130) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 6778691653) (lf 25233924200) (lf 8486367065097252634678)) (node (node (lf 1324114368627269666) (lf 1044936280431722544) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 6107603027) (lf 3211559) (lf 1103496267042521096))) (node (node (node (lf 385055) (lf 101164197462024) (lf 385055) (lf 385055)) (lf 169328146415636) (lf 1892579) (lf 3391869)) (node (node (lf 12416376981) (lf 828747003763834900) (lf 12416376981) (lf 12416376981)) (lf 140200686117047) (lf 1704112) (lf 1572928)) (node (node (lf 10671579287) (lf 1044936279357980704) (lf 10671579287) (lf 10671579287)) (lf 126457663250626) (lf 16376365244) (lf 9150449853951027707962)) (node (node (lf 12550758563) (lf 1044942878038360132) (lf 12550758563) (lf 12550758563)) (lf 119311307530437) (lf 3424565) (lf 1103509461987557396))) (node (node (node (lf 3288473609) (lf 5534689831825006821388) (lf 3288473609) (lf 3288473609)) (lf 135802505322647) (lf 61029942616135) (lf 136349911810076)) (node (node (lf 828750302433935496) (lf 891813891221798932) (lf 828750302433935496) (lf 828750302433935496)) (lf 35738356162593) (lf 2007219) (lf 136354743648356)) (node (node (lf 106113677893777) (lf 1044936279626416164) (lf 106113677893777) (lf 106113677893777)) (lf 119860593516738) (lf 3514795) (lf 126456722931776)) (node (node (lf 846773498580123812) (lf 14497022062) (lf 846773498580123812) (lf 846773498580123812)) (lf 16711885013) (lf 3440961) (lf 936838890701586468)))) (node (node (node (node (lf 4630585349) (lf 134704671621200) (lf 4630585349) (lf 4630585349)) (node (lf 12819226795) (lf 8191291226307494019142) (lf 12819226795) (lf 12819226795)) (lf 1810525) (lf 3391845)) (node (node (lf 10403094675) (lf 7305604284502109274124) (lf 10403094675) (lf 10403094675)) (lf 102816351084699) (lf 1908841) (lf 9371900838335818137628)) (node (node (lf 18143888236557) (lf 118759605059606) (lf 18143888236557) (lf 18143888236557)) (lf 14161584323) (lf 7986798647) (lf 125355869110316)) (node (node (lf 6778298373) (lf 1044936279760633894) (lf 6778298373) (lf 6778298373)) (lf 7449862223) (lf 3227927) (lf 1103458883646619656))) (node (node (node (lf 9731907717) (lf 828752500516749320) (lf 9731907717) (lf 9731907717)) (lf 450611) (lf 139652943790286) (lf 3506547)) (node (node (lf 14295474325) (lf 891813890684928012) (lf 14295474325) (lf 14295474325)) (lf 69823350956079) (lf 7315693613) (lf 102266795671606)) (node (node (lf 2214846487) (lf 936849887898239002) (lf 2214846487) (lf 2214846487)) (lf 125358554259650) (lf 1121531563521933528) (lf 9371900852629469298742)) (node (node (lf 100067236438178) (lf 972891880533131312) (lf 100067236438178) (lf 100067236438178)) (lf 14698586323) (lf 3326247) (lf 1103463281961631756))) (node (node (node (lf 1302673) (lf 972885280778911752) (lf 1302673) (lf 1302673)) (lf 11437512784544503578662) (lf 1876069) (lf 3506557)) (node (node (lf 14563942551) (lf 972862191839690772) (lf 14563942551) (lf 14563942551)) (lf 140200551866551) (lf 974947) (lf 1736788)) (node (node (lf 14966579351) (lf 972891879459389472) (lf 14966579351) (lf 14966579351)) (lf 7047094343) (lf 14093884496544902398014) (lf 9150566947541339553850)) (node (node (lf 26941055131661) (lf 118760544862278) (lf 26941055131661) (lf 26941055131661)) (lf 9003002018649834406084) (lf 3408183) (lf 101165405528090))) (node (node (node (lf 9731940489) (lf 6124985642184786214924) (lf 9731940489) (lf 9731940489)) (lf 9076626847213796245654) (lf 61029808136231) (lf 8412490002516081475612)) (node (node (lf 972878685320429704) (lf 1044936278552674324) (lf 972878685320429704) (lf 972878685320429704)) (lf 106115691421881) (lf 1859795) (lf 6863008545114027376684)) (node (node (lf 2885984291) (lf 972885282657959972) (lf 2885984291) (lf 2885984291)) (lf 5033730061) (lf 3211529) (lf 9371981922920320254016)) (node (node (lf 846773498580074636) (lf 972885284402790462) (lf 846773498580074636) (lf 846773498580074636)) (lf 104576584825608357357961290) (lf 3490121) (lf 1103496269055787046))))))
set_option maxRecDepth 524288 in
private def p18559 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeac1aa4b1986362c5e1d5834e961709041484a59959a29641484ac987460ec2559c4ad034d2ab618d83409553004c1a14a518a0e155a2d5c58d0b55199623a83568cc300c4026465f8102013a32ec3a50761196e04283b08cb30214026458b808e162c2c0803c8ca30214027464986420c7c2824129807a2aac55a4127824e04a42ab45c1840607740bf85c1039516c62d885c28c83023c1d84589876e0ccc1e742818b12011a13cc27909fa0a022dec39f0b7910de0a684368c7f00dc528463b827e2aa231ac207155918ce09f8b0a8c6304fc559462f8a962b222afc5470abd0a462a582908807152420144018a92100214ac54b05290a4e2a582928abb151c2ae46218c9218ea2f0c6490bc1186e32486208c0b196431f45fb8cb218122b6c6410ad916c632085b08b3319042cc458d8ca216322fcc5fb0bf1176e2fd85da8c1b186c30645ff8c3617fa18cc635063118ae31a862a8c4718d431145718cca15c22f8c5f10c65186630c86308b6718642d945af8c5e16ba2a7c6610a9d195e32f854e8c7f195c2a7463d8cba153a31bc65b0a9d13c631f84f08bfb18f427845718c6e13c218cc5fd0631001e2b880068adb15b40034ab581322ad257ec3a315f911c628484708a7f141c29f43e18a160f82239c50908e50f9e28583e687c7142c1f143df8a160f7a1f2c50b07c9150628385408a87141c2a14a798a4629e252ac32314a92c560158a4a9627022c55c4b1188b60052561c077158504c615781f6825f04c42aa812e95c7009c03f80409563051c12e8ae2886f10e421b8ab1059117160aa84468b5317142d44b0f8b0a17be30c85ee961b155418546038be2180a585c09501992c260ad8afe960f06140d54b05819e02ba2c9c3a509ad01762c9805c96070244580c3a300d52bfe048868d874a01aa340c681057a1a322cfc1750625164602e85910c82167c57680cc82cf0bdc0b34afd891a0d52329c31706e11806329860095f7085c0354af9846e01aa57bc03906852bd610c806a800b0974002459580ba165430c863109992bce04281fe8b2f165c02e4af18ab60b22577c4a903552bb612d81be8b1b163402e41af835e06da558cab100b918e632c863909e12bae15d86be95d3007401e4abb846a0c3a559c075040a0012556c2f7045516f62ad84cc800b161430c85bd036a00140018aac8b0b16142d18aba9563164c2f6c62f0bd905ae02e8ab102d515ae003805d156615aa0f8c03103e22b9e0c381a48b1f163c02e4ae5810608ea571c09901992b8610d82ee8bcf19642f345c58c5e171256fc3a315bb0c6c1a74adb8c8e17da56cc219037d14ce2998ad78a9e191432c86568aef15dc3064ad584322a72569c50f0a65185e32c86168c8f19243234ad18b2a0172304c6590c112b3e1208254959b09041294acb8942187a564c24505860a4a331c6650cc62a42563c18108fe06ea2dcc6410b71160632085808bcb19942f24ac580ce0bca55bc253151f2a3c2994589956e16222e0c5c1156f2adc1134ac3803600f2553c6530b112a865508226947713c42a78a3b0c6d18762788aa70c392b0632985c0957f164402e4abd830206da55dc03d0002033255cc02b00812ade32985cc8ba30e84035456f80ba15bc2c945738ae617422cdc6510b352aa600e8075153f00f402e8a9f0af9168631785a88adf15bc2d080cc8b6b2aa42da4ab5828a03322d2c6530b492ace329858e8b5716ac0b44ab1953e16aa557c05f047516ee2d0862f0b752ab6066803d1557166c554c6510af92a9e3328636954b15cc2de41af8b7a01742b98594834f069c00581ae9547029408c4225844a2a8602e85cb153f19442c64a9d830a06fa54dc31b06a52a660068655802606922bdc02d148d0bb62ae86630af619542a742eb85da019417545e380ce0bba2bcc5790bc5296652c85e4952f063c0c88504952b0fdc28382890a8515de2bb864c9527144425285309523143c53f4a7b94f61792547c6450bab19642ea45758c8e15d42fb82f8951b088c17c4a8b811e05ea544c51d069a0fb2543c16105de2a1603484469507149428382850a8529e62838a789503295c00a455f8a36157a2f9c5f30bbb19942ee4a7f8a8e157a53ec66314b319942e945d78a9e29642eb463b8c7613c230ac5210ac9181e30386650c2929ee332864294f312ac29f4a77811a08ea308c6650c2129d632485d694e708e4118806a94e3087c0ec446f8a1211ba537c51b057a097a536c3b5079d29ae0048011068129a646581e3137906260c481870549299e16882a294930c8c5244a6590da0d7c4334a63844e16d432885ca94c30aac1524a5f80be018c2204a5d855e155a244c62f0b41121624284890a09296e2a7862114b3192432d4a578312062c2824a55874e0d3a529c1550881294600880c48a8b141c2a24a4f8a0e14842a14a4d80ca05ea525c089008129261d3837688870c74520435187460c6c1a8443f8886019c21f4a4781160102522c155074a1112521c3a306a129061d08376947f0e8c1a74a3d8566155a1ffc3ff0a9e185451dc6650ca928e60c681d88c3f14cc23286450b93196430f41e78a92108c26081e70a9e172431a865c946f190c51ac6650cc528ce05681129463145429a43c187820f0c00a4a2f8a6a28b627182529457152c12282b9052128a60c6821d038d) (ReplayFast.packedGroup 6 0x31fe1e884ef04a931f62a3850f16a52b5e56b853698d30a2c404416980e205a262cc4a118b1011e03d8046956308445584c49875a31a242ec36310b9311e6238c48811b086c0464b4580422d1231ac07b0c69194e1ca8652958f083c5634c678072319a629c15b18a531ee15e855e98f305545454a678552299a62fc48718bd28e610e8a3898ef0efc63ac0bf07c931ce27d853e85af0b5c60a4c7184320712637c00f001206aa636c185038531ae281827e92672c7408041bb830206ea456c035018916ce2d988ad12651e7628e85130a321e72634c3610bfd2fae295844f092529965f58a64988721cc5f5cc4317d5162e00c858a98cf07a423681a9830e06a2632c3bf0831318e0ad8b928b1701bc2c54b3185de2cc4174466d8cda067433a4c6183a607da62fc4f909ea13fc54b8c5d8432070262dc4bd08c5316628884490b9214c251dc23f1475307e23f8c1e808f048c023457d8afa00f262bc35910dd315621083b7079d228e3228421076e228a613c17d184d15d62ba853698a710540894c51834a11ca508c50b0a0e0fe22ccc4cd06061662451c609079d16ce091811d114506862d981a0808f078c02340cd82960332505c337141917fe2ff836706d228822ffca0b06d628422d3c369101d16662ac82f0816f02dc2cc85a686db14c42ff836c90bb0d7c42e4c4f84ba18c2626c5130a69312e1b089ea989328341b48a22988f0d741b18a18988b20641b3880e98870d841b18a26988306040d7446997c611a255ec20b157930fe290853e97cf2f9c5674c3d8c8a17545f04beb943a0dac511492f8a4e115c24e485d86b621722ffc5ff0c99180630085b691531124231449b8422001224bc49b09f2125a44fc35d13a120d641a892f024222a241ac123023a227a417c645105b1754129482997d614da413c827105e209408f882c904f209c41481211069209e091811d104d30ee0ce84bf08d130e661a884c98570ab46154c37855e08d41894c3586c20d9c4e64c3397c6094a618c2bd0abe30be17c8c2d8bf219aa615c42f021a04ca614c42f0aad12662278498968705045a14c27840a06ba612c2ab0545308e2178138984305f460fc213036d307621883de983712345e14c1988ae124a60bc31d06ed3056294856495e3053410a8af09827052c5684c11865614120ddc20b0375303e05480d4981b06040db85bf0be213225efcbdf0991302e19e803508e52e5e1548b968b9319142e4846298130aa42ab4c078a4e158a601c4bd180530165f1825497b713842718bda98070cd425384629803054c5d64b8988e211bc01c8b8897ff073c25a4bfd857a0bea5fdc03300a12fe64ec885706ba27925fbc84313260d744ca4bf587ee150a4d7c9af118e077c4db4bf386f2264a5f8c5270ac922de0f188b689e313c430683ce97df0ac45f6c50b16652386220856891af238446b811f11092fae32285d5159d2fa612a8be78bb6193c29a4be588ca2f8e31185d897c308fc12a4bdf8c322b422ebc5d715992f7632285d515992f6e1e88bd984aa2f5e2ed860e97ab18f4311846297a714545e94bd197a209825e9c2610a6a2f462bc864e979f05d418648a18246047445046578cae0f3a456c12111592f3610e818d03812aae55580cc979708645e14bc9866a1b825e3c193032a14125e2c20315a12f0e0c281c0978308440a68abe977f056414e8110811b02340a9806a977b02340aa806a9777085c0f48bb9830e07625dbc15304360c1417446638cc6190a5dac37b06f222225d9c37709752ec60478081111d2ebe10d82e8975b087c0354bab812a026443c4ba9807211b40d54ba7807200525d2c52b0a092e8e101817f03ba072a5d0c06900c607045cfc00b00812e760ab80a501a92e3e1d38b8e9737056414e821f05d12e6614e8a70972f0b2c12382a0972b11242324b93813e04425c8c21f05e12e3e1918356868f141c51e433f867e00341a34b8d80720d1a5c5c03317130c741a04b87895a2d6a32bc60d0cad2e1621683bf07c113ae30485c908c613ac1e74b83877e0f925c0c5090aad2dfe086813696fb08fc15e8260863f13fc238846f00720c7c1a04b7b8bd229d45674b7983a629825bbc43508312dd6156855696e711442594b7189ee155a5b7c2b705452db6217810d08312dae287853496d3087c1774b678c8a14d257cc22f15f12d961558556880710842014adb95b60bea5b1c0bf07c12d8627a84b496bf074c25a4b5d8a9e137429a4b5b88a211c25acc1d305412d5e168856496ab08d426b429584820a525a9cad70a692d462b082a288070edc2014b4f810201aa5a6c00903492d2e019804c969300d40d54b4782aa023c346459b804201c45a286330b36161a5a2c123008d2d0e10382f705892d0622b84b28b5b055c052811082d3011c2d68168967f022459ec02d00812cee0888115015a105a59cc033009d2c4622e8b10966f0fec2204b35874a111a599c4310aad2cc62948562864f0c9c19285049563097455885bb03690c261848556965f086c0468305047506260c481aa965b05f457485b503690c1e1838556965711442374b2980d20ec2593c16105d12c96017804c9643020c0188b20859f0b3c0354b238436058457f4b2183ea013a2d8c17f039616c40d04b1f8be216fa58ec09d01a916b655385ac84ef09dc13985049637)) (q (ReplayFast.packedGroup 6 0x79e09281e7059e0ac411a81fb061e087c61b828305e6017c0338d308f0b1c5c097474180c201a4517471b97762df238bc15902310b3e69082cf017a181e5738b7c859f10bc0f38d21024a04bc201811900be2ae40ab82ce8807003c5a641e79a46107c228842f1a420664158812516fa07245738039006a337c237812f093e040c14e830d061e0a0c11184b306de181c3c68ced0a62191430b81e7105e1d020f3c40303ce1c6a303c7170f0a1e4c69e86068e2f151c2878b6b0c8a185c69c87169a430ac42848d210aad352618e80149a8f0c746a2ccb706ed34860ba842f024a0ac469f8d21061a34ec2288b7d08e60a74259812f065600dc65d4d438016004c65d4d21824a0ac469f842f1a4234ee5b9832b08a22df465d8377001601a40ec4d21824a0ac469f845108e60a0c69d830f167e2dcc1958341006e04bc1fc8d209a772df4228847319720494284829d053604bc01b8d3b1975350619583769a7f08d40ff4d3d86661e1269dc52d0c9116262ea8609159a1d6c2c487609a630ec45aa4cf386520dda5bec45109692a4e2188b808f2b10e43c9478d8f1a33cc3ca47178e3a100c38b49bb88a211ca0f8c22103810496092845108e607c425a476b8a362df23a6c76b05721d324d2c2bb05f525664d289bb10b22564318892293830dd45b9496192c2281c17b89c08ecb1d9415d8a068e9f2a4c3a74c5586b6219a4f9c9c913e6156c4fb4bd18a1e2f445b54aeb8a5634cc282417382e6315236ecc830f191b2636486d305721b7221bcd3115d61b0215fc2bb057e10dc3ae4d39898214ca69bc06100be0bba37ec3f9020112e622884b915ce11c2092c6fd0a122dcc5c58b3900c6305c59c805f00c60efc2188447083204942ab4d33849234ca69acb0b14f614da699c24b002934c615e82c30d951576287855c98ab1d5c1618738945f0ec426b46fd856614245b98b331715193609780f902ae033c08c460d8dfa33c43068c550dd51836307860d0bb619345174d2f86661e32549c3330ee1228e075812e8ee7214c2c588c484f7140c13d474f8f021dfc3b8877311462a4a399c2bb05211cc612886488cd31d3c161873282e70af415d87308147178433440a18142028c282416d82e605b2696c9e9118e0dec4f74d2b823204ba680c5251a0129f653e8ca49a5314b42824d27809204d2692c5130a61348e2288b5e859f0fe407c42cd859a0b3a66dc19d19b534865ce80f888d311a4129482d833a20b268fc10d08393476030805f05e1346e10d82f09a330af417c4d178cd23292534ca6912fd34561708564942b2854232442188420edc548c4390c8a190c30b8a3515221002331c50f0cc5188611f851b0c412d760ce8b5c9a272c8c2694b678a2a2d9a688c52309561502687c4230dd134360ce86bc979f0a245e74a7d94fa3302685c3a9088133162fc8cc48abb14d451b855c9a13019c1d84d0780d22382682c033026d340e19986568cab19541a04d01850e15025c8cceb08390a961528b91054533fe0078013079133f6031844699f70ccc5364cf9820604ba67bc33318a9197e099865f026d33d60058013068133ce1998606974b14242278ba496bb2d742ed825309d2138c5a94cf1894a1b8a39ec5150a221cf2677c23f0a2a097a303c4210c0d313e12782a092ab247c4cd8853136a255462789c899db143c28a85110e9533ae1d4844699d30a8c127c24d049e00525aec64f16b9329e034844094eb10c453a4c33855a2e025f4c3b309de2fa2617cca5057a30ba5f4cca707c929d61fb8ce8943f29d426e84e917d120b6569861f8c3e1914276882c942b138c619486f942a287c1ae886e99d302fc1f34ce797c62e52672c19d0d691aee0ce86ba98eb10c463a4ce38a020a82670c31d006e0d0a53acb530c6e138c53a4cdf889e12a42374cdd94aa125a66dcbe504b13366215867299af10ac3514b6f885a0efc01c803507c92a46548810316dd335628382470a4a1412669c22309ad33460ce86b0999f06fc24e4a2d8bb628b25b3c23f0c722d9a666c4f309ea124a5eccbd907a5332e0058ad895970a242a04571897e067422485111595147e11f851f0ae12a3615b8a8c9993091c295827e99330ed464c8be0998f0674417c82f146133160b282fc80a300c402844d984461362661c19d198308fc1294c118652304265fc4ad09a50cae009800d06550e2e022838a997b024411d4c518552091c16582a286570cac18e8c5099770d042394c7f884e10ac34d469588561a525edcbdb18fd32e622784a908e132de1d084d68acf14a42b34c938956324a52dca5b08c920be11f882e996b129437a4cb383d6135a658c0bb160932be03382f095b70ae456d4cad857a2b6a655c51316a532a610f815905dd329e0588254994b146c15e855c82db05b40354ca3811e04d2650c2bb15a629ec58546258c1a189264fc52709393276197846e9937047417d4c7f8a6a19142ea860918fd32665eb83d0992f14f441c4c9585ba09f2649c5230925310e290856294cb29946214607876e100c30383ce89d713ac3224c91801a06aa647c4f30aad323649980fe991708cc0ff46638cc614d2644c33714d930f661e8a3095b72b6c5184901834611ca47ec8f31202156c47e4a7594ea0952643c28304f132162a386050c8a2b4a641c3d317ae0962640c14f02f5) (ReplayFast.packedGroup 6 0x1cfc3ad82b90ee1334666886d89b7f34e426a4dbd874a34242234dbb850e09e26dccb3f09b5218e1b0835910c536de1b28a1c9b6b02dc0824b8997120cfa53dc4071afd237e5188a7b145516ce2d988de914f229c63d48db89fa140424945ff893e0d8c2ff4835906a236a674ccb30969043e00a810f19d1240619e89009b67074c1558b451b6307f46d7c0830099317e5e68c5f096936b606f827c9b5706ac6d4c1d103f5060e0be818304a52a3e28a8a8f1981369e67286ec9b4b13b41294da3824619b230fc509005606ac0c381a70aa62b8c58a81fa8c3b12fc30f44638c3a118a6d0c17d1b3f08140db4bd588922f526cec0b50ce5366e19f87b09b1f363c2694cbf895a32fc6c7cd8f09a9366602481fe9667142c1598b3294b3090452c461f833a187a6cbc505093a2a5c6cb4aa980162aa26cbc22104e206fa4b0c4a912c2134a6cac3a9168135060ad8d409b27004c00582ad189d32c61df8247021e32c2416c50f097e20b26c8c50b085a155a6c7cc43164618526c6c55503f530b601b83de85230b0c12282909257115c25a489b985a24ac44d4a6383c601cc5314651805e19426c5c43107c936262a98551026530b6091889a8eff08440dc427b89f609ea39bc77f0eaa0b0c39b4bfd87460d52496c33518b5229e6168bfc913b2274090811d114d227644e81231259236e46d888a9b0f28fc6c2c00d0081237e44888df023e23a246dc8e5023e236a44dc8a5023a226a495c12112551aee35d86f69b0707140e0826f152d2bfe2288d3915fd36061588134978f2f1c0ec4d7f8752305a6bec3fb022535ee19083429af32f1c5384d778602155a6b9c0091ae50a4e12282929aeb056c0884d7380220d0a398c01300221cc2115c203045511be015846f035535c60c6821d037d28561dd856c8c3f187c26f8a148c3f187c2984d6f816a10a45ed45778aee31326b6c3a906ed35ae3b182c30e8535a665b84b29acf05c416a83109acb176c5664abb855e2aea6b1c0391a91315662a8b6a9ac333a405280149abf11fc23c89e29abb022c346c1610d19356e10e806a9ab3025c09e8104832b07640ca84b29aaf022c32e4d55810a0e84026800d06ed31962168c649aa310bc5284d4b933609744e44be78a262f9a6a2c45716bd2d4627e84fb021a2db41568b509a87043415682a296c710c45b14d2f816a2f8268fc241052533ee1588c28942f0d7450b4cf188520f4a671c995198b0fac4ce484d908611fc4264c8b848a0ae412f4c61846a135262ac6450c1229b25acc2ab16b1311e20384b2808f2d7c0e98ce2804300840234b4d885e347a5a2c2ab18c128e60388b448ec3151c3b045bd842a16f2116c233045a01aa4f9c4230c6d25866038bf109522c8c26a4959884e33ea3cac03706811e0610d84d68ee70b6c16c806a8e9b0124645471b896a28e424e46dd988e217c62a88728b1309ac28240cf819e09fa2bfc4fb09fa02ba229c453067611ba222c5a50afd0f0e0b082ee857f0e841d841e7877e0f0c08c4125824a10c43c04125824a12a42278b8916e504963c081250e360acc3a681ff033207ec2c481e7083e10bc6a58451039e3314167801102da135c6848119088a04bc05886dd0ef20fe415f87728dbb34bc36e47818e361d961598b808e9b1c6c3b289bb0e361d343b2c1e916f91d3638d82b31702352c0f3842f0e36049415981fd0b122dcc18e837700ce0ea45b483f90f361de43ca87648c9b1d343c0460d82a604ba2c4c71b05662e0438d82b303ce049408d841f085e18346a583f9087e19340cc85890ee7114425a8bbb09ae27cc6848b688c9b19344dd445588aa350a3a7c015021233a2326c1db03fe2cfc3b9460d83ce107c2178d4b0e9e26ec0cc85891a8a114c5a683f9057f10bc21f81e70516096c38d8125096a073c5b98bcd177632dc26b816d1a120ec4589864d16d201b406b8959057e25822c4c5890c8a14dc306833319e135163a78d4b08a226ec662c42f096a2dcc5dd8d44969b2dac32285d5159a1d423a7c42f0e3604943a78d4b1aa60acc1a081a303fe088c2288b7308e20ddc24f80670a6e2d34662864e8e9f079c217841f0e9e2dac32286091aa1354e18e8b729aa30cbc536876e9a97348c38d4d219a72135a67cc2411a4131de0ee82f89867059467c471b8e361bca3b0c5490a961d82517c4230eb91c6e3788c3308a211cc38d8a2f1a960ab463b4c33945e1c6c6198d53067a11446a88451093e12d40e48ca10d9d354e0f386d698ef31dc3c6cb7d17761e326a8c60708e1353e0e48b0a935b072425a49678f26135a45bc9ad116e259a6a6c9c313aa156c4ec4d4182c20a8a37fc2bd05761bfa690c2bb05251c6e38d832b16e51c6e5b98d4108a21c6c6a582ad1a9a34840c384b49a9b0ab42288cbb001634826a5ca2f1701350638d8cb68f2701a43c94d3d95ce12d238dca2f0e3534e610b84b48e3714242ab8451055a1c6c5b9832b197612d40058d31842e0762695c64109ad348626b84b5076201840ec4d0980be3422517ca2f085e1e3225cc45108e212e4676c03908dd2abe0328aae969b002405e8d2a945f079c2178a2f16fa085c11d806315ce00341bb8b72945f11442398b73096a0c7410b83770f27018c11d41e78562142459982b10a12079c2ab478d96e60b3c6a041e782ea079a167ccb716e5))) (q (q (ReplayFast.packedGroup 6 0x2222002c89700aa016c029887f02760e7c449815f02c20014443422980f601dc106c2c110f5034e01e807906d20d8c447888906a2222a04cc151029e1e7c43b405380a6026441282290b9d026604c805302a221ec03a815f11260574443813b007a16040698d71110208340c7c39f112d034e11480528133014c03287bf003a007c43e8889030a07040df852b04ea034c3fd40538fb621dc029887b02a6221c0aa8893029e21e40328099038206fc23a825b112e2ad42d186190b79026643d8153110e053c43c818f031a2204153828f0d9d014e44b882500ea04ec16380530c76000400e856f10fa0824107809911060b74440463b827601d40298129153e21e410a8159110d173e03281bf00be2e7a2c2c4d111050c8e0c88882858f0e741cc87fe80a7096c02f8065037e35c40c2888110fa083c02987bb173e2092029c25b1ae222041078065037e061443e800b038a017c020882500a618ec44a839d091a222a0c8c4d1111d02660298895104a01940c28c1b11160d745d4888880a7225c4128075110e04ec0328053013221e40ad88930ab60b1c44181910c6a096c2e78a9d0b022ba443e42c7904a01d404c887902b6014c449839f0646096c56a82c68647221c449839f00ea04ec2c286190b7a11d45e582c78c7621f20c8c07505ee2c3c1634099904a02640b1c363111502660b280c70206058c0298067104a1efc04c8013032206140c6887d06ae124431d8a9707322084446409980a602641cc888d0646019c1a74099813204ec032859080a701944128053041e08541048881110e220c0c6815d02b221dc43c82dd10fa0074576812885bb2b5416e8bba91af084c23c889b835e15f62c680030af91eee0a9816110f61eec449482188222eca40fc20f112d20660ae80d4902735c444040a984ea141432480a907820f22408cd851485203e1b4835706362222406c479112d202e1f585c6900f134444a4805811201aa106c20d157d200606e88848ffb1ff444547ff8fae222a3fec39d112d1fee3248ba684db221413688768b9b082444b45c781aa21da265c36105831fcc412422984da2212101c203174607742e38ac10be217342c784cb058208a23facccb0081099e13388848f3f2ad443c44138ab2131c44b40a580721efc09d8143028204fc09e8893110e21dc43c83a5014a111c2208b9d0ac2104c1398a570f3d1fce07788848fdf1f9c589888e8fcf0d843eec8250fb7224407a88848fb308145ef47d794aa2232002c00510ed1f3e30c84c88f9b221407288908f83037443d813d173a21e23cfc64900291da607088848e972dec68f4749852e0acc53847378566012409c472f87c22d8c5c9459380d6164c2b147158e2a217c1b08a128e2b0d641ae886c8e0f226c46b47058e6e1da415c874a8e031d243be82b90ecd1bfe37f873505861d4a37fc2bd05761cb2326c737057a0aec39746338c661c0438382c30e2918ce37f870505721c2a0b9c1730c9916d651887488b3b1fd43f783830f810a8615582a082ff16d40bf859d0f4a1f742da87ad0b3b05fc2ce80ef01ea1f922cec17f0fc203c4404417f846a05fc12d85070a160fe43f3417f942220242da817f0f7107d652a84b282ff03a43ea80e90a0e08d43cf828b04ce09b40ed87db0f9a203431981ed03ea167440087f9158205fc10681ca8f931424583479f8b6a1e7c3e487cf01ca1eb23e7c5b50f711f263cf80e301c220223cfcdc70b6a076c3e487cf0f461e7c2cd87a101da1ee23e7cdc70f9203a407a81db0f9b1f2c3ed859b0fa91f262da84f309ee08dc11a81db04fe1f343e287d90b361f4401480408f8702542b745b59b8e16d23b8c39f0b19187e0a9817a8b6b1dc428485070a16187c26884af08ea1f0c3e488210b6a1ffc24688190f8f0d743eb45b580de16d23e1c5070a12187c257877100f20d843e1836106ce1424285837b067e204452a880e8f8711d43e787c7091a1f0c2dacae90b6a30823b8c7710a12142c3f9833f0fdd1fa601b80c48ee31dc43f447f383d22d823f4c5090a0e187c1b384af0fea07a449547718ee2134427a84f30fd2124c1d18509069e2954009800d03561fbc3f98b6103da0dfc3e047e989ea1fa45e684b48fd313d426887710fd207a425a47e98a12142c3fd87fd0fd21fbc23c86f510070ce437147e78a0e31a23eec0f30f711f36283828b0f59187e11a8dc10c3e1f343ee84f509e613dc2a984930ee2205c4078363102a1ec407a8ae301c609fc5e68bcb03f91f76283828b1b0e2014401880706c615ec3d647cd8f9a187c6e085090a161f5e19f88128f9b08dc564461f89ea08d40ed861f00760da44118d8704b6202c07280ed01e61f743eb87e70b3637143e6480b8c3e0da440547bb873e18ea30fc4f509e613dc2a982351b921eec6c3861f15c6207c24981fd179a208c07a80e304fd3726283823506b637241458805103e1eb26e4c35b09ea13cc27b85531b921ecc40d80f50c3e2b8c071849304fe2f340fe4dc9903e371c3cf8a5506fe1ed26e3c4f51b8b07b425a4d878a0e0a2c40547dd8f460da43ee481f9b8208dc6c3881f01ea201a6e0cdc106ca0d9c6e1c8230f7603d44054dc18a12142c19f881706d61ec440a80f510051dc6284850b067d132e10784ca854329840ac82a0822b056c20481148eb7134c6c78dbc8e7f) (ReplayFast.packedGroup 6 0x222c08388950fb620942688200838f041c4034191820e22540c88897038e21fc23f888b08ea2e3c0e641c7820e22540c88475000a0864035822b02c71f9c44541078fb62094083847502c621fc0e3822b111611dc44b422b84321f6c41281bb0581058e4068107912e127c3ed800504de058c43f849704ce2bec0358881020e086c55e88870b721f6c412836911122c641638bc11125058e3ed882502c61f6c4128219000a08aa147ca97038109b6136880a84df1f6c412826702c61f6c407882484cf1f6c412800500d20d8c445822b96060dac447422581162042106c48d17420d520ddc1bb074e07364468379153622220ddc1bb000a01aa0e3c00515ea06ee6388091111e2214137826504190516448810b81e62212083c82502c62094069888f06d22b7c44440ad891a0d440e0401f802202b4445801f10f2041c1c6839b072a224c0e6888c820f08ac43f8107112602b444580050216034c1148145111e220c03482c9042e110444b888108fe06ec3008266821702b444587cd10ee041c449801f10f2071c09f814910f6221c3f9882502162d1c100c361111d042e03080690b8a294c16c810b1901071e0e3825b051e221c056888b069a08ac43f801f10f208040078c41035e22040be829d17322e6c43e8bbb03b60bd41128882851f1f3443b822b10fe09740e3c7cd038e21da115c107112608ac1008219110608a43e688770442221c0a485970c06099c03480050881099e00f8879015a222c1fd84150ca62232115c7cd10ee041c44981450402024c00785910292221c0078266839b10541bb4145800a01b4069806b074a223a083c7cd10ee02b41f5888a803f225c0e6887f0f9a21dc0a280ad1116080423f839d003e041c4418229071e09741158886820f007c03480ad1116073443f87cd10ee05140498005042e086c4408887051e09741f58ac7112616dc2d28b37020d007e00f80ad11160e740e6887f0f9a21dc0a2820115a22a9416288830922307c2be8824858b1f3443b81cd10fe0e3c442825d110e02b4445839d028a08045688619058a11fc0028598871f02b4209888a858b02b4445839d0f9a21dc0a282010126096c2b7801f815a222c3e68877000a01b4069806b111e0e9400f41cd801e0734162822918ba220a162c1cd058a003c2de838e86470e9422042c5815a1ff20e6c00f039a0884133c267037d07361628895039a034c1148322839b221c1628895090e0734056888b112e104e1ce838f8f9a21dc0a281c6839b02b44458897073a1f3443b81450402024c008800f04b607344418229037e35c42c7806911021694147810707f62eca162c103015a1f3424f857f11b6124c27f80ae85830e8c44740ad8f9a21dc00880ad02962c5c44940ad815a21fc3e68877058209744438201058a11d42c2822b04b60014442838f11060c0c581888f01a60bc4568861908250e3e1148585058a11d43ec88968457086c10f8883110208a462040ad8b0a0b0412d87cd10ee003c56c8d71037e220c44082210452221c0a480ad178a0ae42b9822a85931f3443b8005164602444438af504ba21fa162c01106a50b062c183ab11261f3443b838d02960e8c44780d3038f024c100856e815b1f3443b8201012600140a480ad1106071c43f8219039a15bc1608896839b08640078aec838f1f3443b8149040209740e6838d0756017444988970bda2bc2056c7cd10ee05241008011099221e424d888d015a21fc12e81c70b4217ac55f82c505922d0c1c7839705ea156443d888f112631e40858a44838f0e341d58bc51126168c44b40ad899221e405680ab0f9a21dc0a4800f0f7e123c2668069071a0eac0e38bc51126225c12d85a38bde2bc2266c7bf099221e405580ad091e133224dc4c910f202b405580110f7e0e9c2d1849b10fd168e1d381cd8f9a21dc1008011030209742d085c3039916862dc8665037513263e688770292024c2d0810707f613241d583a711260ff444644c984021f3443b81490b462f1430c8897099a11d426445bd84b6070a2d1c8970732292444645a18f9a21dc0a482010b4201742c2c38d0b0700441a744cd80220d5a24dc48f06ad1246114847f184e1fbc43e437186e2165a247c48f09221412100c8970936080400781bf042a221c133849b891221fa1b8c60306e1122610988968727158c27c84b284d305343e08269110d0d46009835285bb156426642c187260e744478b03111508363df8367111219241b0836b111622542468352831f0e4c10a8abe82bb221c0a488770282037443d40538296050c43b880110f500163ee8005111e014c445806700ab0d9c02a40d380f201f4106405b976a2232029c005111e014c1b0882480a7014c3b4887680a70014447839100a621fc09d805b10f601f41f5889302c2056c4438bab0422026612e856e80b7055400fc3eb112500163ee805310fe04ec002889500b6221c0a9816110f6224c03a80991116063c2688adf11062224102801f153d026602d888702c2224c0ae83eb10ed016e00288950b0a016c43b815110f601d40af889300a621fc108813b0c6a225c3b885ca80b7014c43f8005112a04ec24d80770b090016029887f000a01d443d8151029e054c43b8879110e097404c8ab10b4612240018aa50b06034c23a877e800b014c43f80050276235c44b405595ba)) (q (ReplayFast.packedGroup 6 0x77a039c11f00e5132e5148b7c870f04744d243818dfe1c021bec37d07020e1c46744c9814e206208bc1170839126e28081f487db0ee421c83ec818302ec060801489230d7c431448f85621d32245c5470c411006032840085bb13d416e448981121fd2098c2350261121e08e8d5888e30a0c6b344698a5e1e720abc157154510860428b4a88270ab43a7440185b2341a1f7c2af1a7d0e9e2538cb48737069c0d581871b190e3e0408b4a81a710540694351806a2a02193c14915a10c8615682b31a610a06019831d068501ce0398280861f13ec635414d829a156c2ca40ad8e2a02b4506430b9872277216ec4f90a0205b2164c221038906be60381af17e10b1e31b85330c36137c60141b9837207fa162c4eb0a6d0b06299853109ca1722137c449125909b66078b1d07c109a62138d02815b02b450e40b7855e02da133c18b08d62d22122c0b519e108ae21d856284530ab4217810d0cbd08761568d508407100c456420183ae065a0efc27d04fe08841474129889204a20e6c5f304bd071e28a8532837f18f42a786230bb6369423241bb97ba2daa0dccdab034d06de1208468822f044408b815b082d010e02181df116d06be1108b2683230ccc5e44137806a00c409b418f855e36420c6c02f0cb105b6193835282c7074c15581fc82bb12b45c38039165504ce0688247192904a619c8c5a820f00d401580fc820b0aa418640d382b6342a064c4fb0a0609f205bc235061502b638a836710cd02965b98d7b0965014e02984fb09fa02b405280c9016e149c02c8523198e04943c740b7855a02da064c4fb09fa149c052805900a6032438e82ad09fa02de5b58423016d03266a280a4816f0ee454840a5816e029421880ad00a613ec05f80c9020a10d420b84fb014a31d418e80bf08620dcc06987630686129c0198b6f0c3a1c24159813903fe07f410b816c820b014c05680a5086202dc05f84fb01922dac3218a350a4631d429384f918f61d441588175027200cc092834301970dd425940c996d6190c51a86450c2e1d741dc843918f61d4415881750266040c5178400816f02941e580ad00a6046c12282c316d62f4c33186450196032421c85d50bce2f9c68f8acd020a008c05b40a58dbe04a427d805309fa14ac052852700b2057408384f9084e327462a415d885e1d8c6b58b6b0cc6191421a85e70832040c68f4129814a014c29584fd02ba1e3c21c8b6b0cc635ac156812882bb041c05684f908e206644174107815a014c0ae86e909f613f42938059085e014c24f8ad30c8a179c05681070d9d0166156805882bb149c1fd843f093e2b4c32186110916148c28683f9077210e433183ef04ba26aa094c78308421e3a052c0a50c8a04a20a2c07b154104a6286853482170a4431781cb0b520412083c62f0586040c5bb8662814b182405286de81a7149c2918124815b14ac36140a5876a0ce421383ce80b32db45a68d4119d5014e29386f2803f0584223401d855a2fb2002c2b1061d000e0ac860c8003000c12d805910fe000440f8812800700040018001000a207c4404005815a221c02c887f0f9a21dc3ed8825028a014c036801f000a063405288790252005c00e887d03d20692056c001042a225a052c29d177e2e6408c842f0e6d016e145853d01f10166244800080071734441400180020b1c44b400180b6000c43f87cd10ee014c03687db104a2a7c000801d0ade21f412d80588007000c02dc0530f9a21dc09f887b1762052c44987db104a0d9c44484cb1632222a001c05300da018c3ed8825157e2a7c2dc8003036e0d3423a8355111501660c2805300ab01840df405380b2222c05280550756014c449405580b6223c02c888b0fb6015441240a580b6223c3ed8825014a0d9c44440a580b2222c18d805911160d4c23a810680b70164445810b112e016444583a3000a05740698bad110202b443f80a500b60814606415d820e0164445810b88ea2ff2083c0a500b602b443f82050fb62094114889a81a7221c1d18005029a224c58d8bf1088d029602c888b112e0e643eb4059814a016406940a5803e0014052825b0b8e034c448813f021621ea052c0ad10fe1f9c44781070fb6209402d8205037216fc2f880d30452225c1ae888911222cb443e80a510f6037c43b814b11260e9416e85c4820f11fc44b40d380b602b443f82050fb62094114889708fe0e7444d40ad80b6334c056821d1102016c11480d30b8221f2069c0d3112a1f6c412801f030a041c6b183691111041e0c287db104a02b410e801f06d2222401c8015064212ea069c0d315fa222a069c0ad043a220444b80d3073a0884443805b0452041c101887c820f06145d440d38fb620941ae8888815b0014056888f0ba2223408380d31115041e056888f000a2c02069c0ad111e00141b780d311260e946ad84b681a7007c00283eb04d902b6056805b075a1362056c0ad02c5016e3ed88251106041c44a81cd038e223c02d887f043212340dd405b838e223c0698883039a0644002888502ba2bec02d838d075621f4449889702fa30841098aa5031e06ba0aec885038e223c0698883039a0644002888104162af42dc8aa502ba01ac1c683ab15a2224c0c7c269182621da0aec0d30436225c443815d031d016e0e3888f110607340838895000a2bec63383a700b5071e0e38882839b) (ReplayFast.packedGroup 6 0x34c2000c835104e0d7444e800106ca047c46c47ff971e2dca1b2c8e306ba23920b5c16b0ffe0d941b388728fff21b41b48a268f772d043dd892a8fdf35c45be447b8fde210a23bc47708f211ec4f24477932a11dc4d047fd8706231a3fdc92b16fa12ba3fac4d3057e12ca3f9c9df1896214a3f7c99506c226623f4ca5516e51f9e4308c5710d10dae58884b482d72864509836b10bd01c6038816a8fb31f6442247dd936626c41ae8846813b027418647d9934e0d744d444e1990a1b9a248c4e109210c2e18587d9113e21423edcb1b18851f6661a835910951e460348ac48ea327944d0847b13f51d1e41e8c9710751d062178b80884b19cc21286e8870f33e41c38ace838f152c0e3472f95f23664035469d869a1a72382caaf0f2629dc4028c8c8b7f0ed42df465998e21d040e246018982109c19984a4864b0d4c19283de8bd70abc30043a7874e17aa1f6c51907d90ca61d48328899310bc32c427384e6132204dc09b14291a961028a628087088c0214329865220820f3c1e70e5d175e2a585d685c30b8c170806a81ff109c36f409d81fe2064080809d01fd1a7e4a988a50706253a34ac5150a221d1a342cacd19821cb2330caf903d20a82326c64d0e0910ae21584270d3d18fe2138694829b0e7c0a645ff884e10ac342442388461e42273c2350ea106f60de81f6885310a405a8bd8810302040fd44e18bfe217442d836510c9129627084e7079d1266518864f0bf2168c1cf8cad1a32124e0a1814481531f6405442e585ca3052229c49f16b5113e21586a4863f342454541bd8cc207ea054c0a90379099624f8c60841b08646c141bd894a1bba054c52f041a049466f8cb90072113c295849f0152114c24a81bd092502a601c844f0a56142424f8cf506820c7c1fc831b093201545d2863f0152099407e417b80c6019c0bd47d9893e1a0a064c0c9051d05be0b7830c841b08341d34195832a12da3ebcd9d0dbd1f3607b8b3d07c9027e08b809f08391f26213842b08461a623e0c05f19f916f628583bf0a09124e28583c115d5121e172806a88b307dc24381fa841b0834295849f08b216f4249420d893e14ac1068c188b2f00240258596849730b41f0410585960412067c24b019d0bb62a382ec8f7f0b5403540478556011a3ddcd7119b91e7e0fd8a57090d1dfe29085650efe310a380c7010ac91e7615482d1054715942b484fd09f20424151471588ae1c545a047018e020ffa3c0c3c107c11dfe0b08ca705d11dc60308a4c8edb0c142b247698ed21db41bd837911791db64e7838311811da646189e706fe2742398c73106851d76699827e8ea30b443a88b510ac91d46168800502de2d5c47084f91ad11d3e24f861c8e4b074c392474d96be074c28084f9096e298406985628e4b0ffc2b1446588ca3594313471b843e1592328cb4108ae295424e4177856210bc2ab84f309ea08ac2b2856309661dcc20a823902ee36243008d810ca2135a32bc5690ac613ec27c852908322e6c25a441b9676106a270c65709c22d4a38bcb41095d1c5652a871a8e03087c0ca86771af1020e041813487ff12dc1ff84b48dff301c5f881610a4e115c5a0892b1b2a292433b8377175a327c38d8d97001a08dc3e4855315e6135a341c4d50d06134a34bc45716823654524869706ed1a8625784d48d2f004c667468b875a0e221c9c4d309aa0e4c2598b2309f21592341c529182a1a0659185628cef13ec2e385628ccb0abc18945f1855617c232fc2ad185119661568b7e8ca705ec64643ff88b635b2084c0d3096502e608480b880df15241ff405780de2cb45748057155518f64ef899b0c7711fc4fb42ff85fe155a31ac42d170518be1fd83768c430ae463b8a2a8c3715244f945778aee091230cc4bd17a9185e6a5891e8c1b148c2a1460392e2258c23f89788b8b1714491460182ee349a2f9c0371a0917c65b88b788bdf0efc51945ed8a0a0a7c5e345eb8dee128c37d4491892221c450b8a208b9f144428a86c689233124248886a8b9b25a429e896c8b9714a42e4c2df0ac916f652a8b40823b0474090811f11cd0476000811d115511be35084390d4d083651f84d283bb0774457405580560614020806100c62f0c02a820d15ba11ba2cdc35b1b6d0f1e50c8a2306b2289a13ac94d1232166c45d40a984ea0f1c0544055805601040308bc3030a01542de802b008201845e1818515dd171e20883a919e5171650383eb1405170606083e28b7f0ee43b643c78a0a0f1c1e2801488df00ac0d5844f08dd16f60c28beb035516e601581aa8b6f0a1c2928bf4890f00c40d54445897a06da0c0c1810416072a01ec487088a00f22d4c45d03a212d2266c2ab03a607ea161c4cd05861a4a2d2cbdd0a61168e5188a371949015602a80408b43135c6ab8562817302e40974345805a0d122ccc21f096912ee22d83750975162669985888b2b16540974597825e04e42178716807b006c03a803c8b2b308c0ab4591897a1304392426f894609ba0cbc1d1032d16161598676839b073417d458381f20104044808b137d15fe25e8686858f129c25e82c68afb1e04177456f83822f3410c81f889bf0aac1578ae109bd13ae008800d018908860648221061d133634082c3899a0b0c34b44e594d61fa2161c2c30d05137e5b481f889b30ae414944cd85760ae434541df8a02)))) (q (q (q (ReplayFast.packedGroup 6 0x2df44dd833b067a0aa416581d71ac2321a0a3c9bb032e043e4dd80970676011419e8d33077e2e94087842d08a22d6c284852f02a22e040a38301060e12cc62f837304f2057c539414788a214bc4dd80970676011419e8d33077e35a40c781510b7a14a4087842d08e2201422381e702e6135a087c2a905962e5c0eb810e812f011429781550a5e05444dd84e5028e29ac67a84510a1214bc04b8c09101621ac0168d691a561bf204bc9bb19ea11440228433012e21ac259840f18a1025e02282d7028e2c34165809682ab05440aa40978a5e0e244dd832f08a6025a0aac451137614241f7838f006630dc55d8cbb04c609ac32441478506011204bcc7f0a6e055432286090531011621489bb08a20114184811b08a614bc65c815115260ab41598873096a07242e785310c8a179c2ea83fb07961cac4148acd052a2c2c0118097028e36d2214c4a50a5e01142148d2309951296022842f0eca10a2184c52f008a0c2469184a50997114425a81cf137605440f98124894b0114184844f85661d02184c309008a114c2978389003a145429886450c9e17542f385f919821ad436786210dad110e29781248853011429783898a1226ec0a888730cbe216a184c0450a5e05465f782b108a226ec2848125185221c42598b55089e34ea022c45319720c24214873d0a62191402289bb094a054463f832f08a217ec64286e716fa12cc1b78389075a34843ce885082a30c242148045137612940a84429888632e422989bb065e132c322853109c61444214868889971824122866e894b08d41f7842109ad113e16888208887114c28a85310857191430489588613011418483ef031e08d4228883a86131ad402284530982336456b854b0a921ba436782a91b21029e60483070612029a0cbc87109ad05ce684850908a226ec6b4887107b20ec46328c0916fa0184088800f03b105566428ad70a961b4a055c2b71615029e38385ad01ed01162978045032e26ec0d782eb065e114c28980a7051614c4322860901560fe44e440ab885629b433440a7832e05cc2978045137606bc228890106760efc216828b1972204429685bd08860f6c22780a70156319440287c102aa1f32227c5a90029110e17589c913be0e161a6864c82e7065c4dd8045035e1d8429782eb065e114c289844f05162dcc0b987c908862e2c45d89c7070a14ca227cb7d137601142978197035e0bac227828b0c7e2722227c9bb008a0f644388cb317010fce2aa81fe832f26ec0228197035f36cc0198162832f11440cb87e9035e327a105c20b0b61065e0cb84cb08a220442ac852f05160fe44b9899b13be27dc0be839d183e084c23f8b1f099d07ce6a983f2832f011422889011b66113c5b9842d13760cec284852f0516218c25a85570cae065c67481f301a60c7c06087070ce5056e0ad806a889f011422889011b6626ec19d8b7d039e0fce4098b72808b32e402241018c361baa022c52f051626ec022845509ca04021ebcc7f094a138214cc54d14da054626086b2820329ac5b98d4907f200b4057c10101fa054406a404593760cec19e80af008a093c15a8d90815f26ec19e833b08a21424022850309fa093c259837700d22f1c25a40458a5e02bc4dd833d08a214240228877078234a2063cb3d010e03ea022c52f015e26ec14584510a120f5c02240af93760cf419d8bfb08a214bc1458453096a21cc1fd83bf085a36442e78657056a0a64298843503ae093c321861101822e1405780c701be038c383885d0c66113c1f946338fa61f7c3f1803d0f5d02be0eb8299015e0052022c2eb13762fec46289c90c66011416143d787ae34a20cbc7ef032d21de3f78200901733d4405487396e621c426b8793182d21c62218b7290db143c2a385330d2712f4349486b9a622df2385c49f0f751a4e26086b6871714d432285fb0a6631f42a5869307161c2a024c0491945121e1738486903f207c25b486988b6204c25b483d8a4e194233dc9590cf51c960e9883d0e49044e150811290cf0b645f8422f80c208bc10f81bc8d330ed41dc869890cb15942b484f9188d186619c861890c7140427e8bff0fe1218625b84b309f21c6a42dc45116fa2dcc428837310b52176260867c889f2d4c1a6844e90b701841d88d2090a32ee422a81d8908f035407c471b8e361fc63f88564908b13fc22d834307c91c061c986c90e0220f627c84b49077135c6aa84b2907312d425b845b06ed1fde6d9802f02c51fc659385628f531fc43fb83610f5120966b684b2904335fc2b4415f82be16b463245ff897a17fa065cb110196005240fc4070ac5204e6b683770ad2019c598470189aa134c698801314811b2638085628c7f10dc36445ff89821c9a2bbcb110b7905ce16186690aee05ca215c42b0bfe18fa408cb8f0965203e5fe84d2901b0d6c4e1459b971e166c4064801938a200434e478994120d6c50142c189ba0b021e2c839101e253a1bac10d085e0f141ba841c8e7f01a4657432d89f613e4196459b88b612ca1e3c59b078d1c6625e87188b37166c509835f1419194e03180670ca51ca66d881f686670cd419987888e33130438c46698e7e19a415d82bd0e5117fe15e85fe901f0d744a8480d86ae2e3c034819490173524052475f8a92152c3af4807875212da402cb910831200619b89c286cb11b4257411f8026) (ReplayFast.packedGroup 6 0x15a421782e3177204020d6c39309a60e8426a8091148220e4009800d0656085c57d81d9035a0b8c0808471855a0a8a234c4a90f751176030805f05d1114e52f865c888f30441bb444398e60f8a214c061165110961648614823b209c08e83611069104e45f882b06ba22f2208c39f073a2782207c8f710620d7447a43d986a6277a0f3c1e712dd0f5e5b48ae103f5047608e8931023a228446e43c1969e07fa0dec86f0fce0d841b38a0e810302040de438f865635b21c5c5090a5215945be856316e60b9c16f8d790752104422043898056038c3ae42d5838233fc14740c98a4a141c0648278818710c406185f31b1505be15882d502dd0e1e2138618859712fc1c34105848e0b2c6d68104870f067452d433b876a147427840fd848e0b7c5ac40c7818e03f2126c4fb09fe0932194c0bd00290c1e1808350821f043c40d4301802632420c7c18f08250b1e22f82c7022708d4297800502261a82163c45f0533069c002424d8e3612d2118c4490a3d063e0eb8c4e822724ac5a081a703a6073c0f48cb716aa19046848abb05320bca080c101012e099466b81130152144c299854b031e14a42e48762831f025c132810119ae044c0548513049a14ca089c265012e044c0c785490f1d063e04b82650a26335c0808b528227025c132851319ae04045a9818f1ade1e0c089824d093e287c62680b10c8a18d42fd832f046109362a38265012e1e5a089c09704ca040466b851316a6063c6b7878309d2152c29886450baa094c3b181131b4d063e04b82650202335c2898b530d0e0ca4417854b0d1e1d343364173849a063a0a3c4ff02e5040619d84c104ca001404b8147058e0c1c12380a9012e0c045a2810116b10c1e387874d0ef90b1e04b800504ca02a4123877515a6193c2fc82db04ca025c38f4147812e099419d800501521dd41c381470a2614c432285e70ec61e5c294800505ca0c1c2b28245056e353a0a3c097000a099419d80a90eea0e1c0a382b5058e17fa1c3cad30d460e1c3b1433b86761304132809707120e2c089871e8717025c13285130d4614d4322864f0baa179c2fc874317c21d8c15c8c9b09b10e1e322864f0baa179c2fc83868713025c13286a31ade1e0a19dc005012e099436c432998fa1aaa184cd6f0e750c1e29480a905ca159411582b705ce2be403584d7010a07e40e48d34858f14a416343018b9617fa16dcb59151a2d12163c50b1b221b22160c3fb14910a664958d71107909962538cd90401091643484b484630e4c269836f0d15080625e82c7066a0b020c7c45d040105de27f8328829b08540a6411f8566165a087c35d1029001604b810f03e6063c297811f046a123c00282db05b2164c6308527095d047e04b810f03e6063c29781df02ee047c16886ff095d047e0bb82b1000a15942b482a309f2209408f83fe83e7127c0efc39309aa08d4118823909a6174416d85650ad213f42798b09087a299c380418f821e0b5c087818f02620fbc04b852f1ae22d546308085159224bc25741c78a5e12ba0c7c10f05ae063c08780970f3a1a4c66c861d0d5e071c35641d1847e090435f418f821e0b5c04b8cd7021e1e7434986d1038e1b12087c10f04ca063a087c6f303be063c09881d1046a05d40878abb043e0bcc68484d68227074c6d981af0fee002431a8b5f0a02044c5bc41d183a2336464241d1897a077c56986450bce025c0c78131039207cc14181d083e704c40e480b7056e2c2c36841df831e08d45a241d18e860a443b1418f83a2077c0c780a90c3a1af20c7c1d103e6025c5f780a9031d07ce0e88097015209120efc0970df2074404b81df17de02a40f941df8e3e02a428785470982335c29941d183be1c2c0e8429597c630ea122c6930a8e2b4c32281f3105a1acc213860483e71b84213886c83cf20fc1ae897083bf025c29783a703a3025c0e886bd0c3a1be20e8c6ed105a1ad20c7ccd910d900160ba800482a3002c0e14147897a1c642608d6f0cfd025e65c8045808a051c04b89bb08a214a428482e516fa1594259856305be29ec2e38765178d051e221809682030adc1118574812f011404b8529028e14244dd8451067a0cec69985050b7a0f045be81d703a21b22060c0c10c69025e5be8453028e26ec022833b067a34cc04b818f08d214c432285e7039207441e0801501822c1408182950d9d025e0a3809708a605440ef82b51b2204020efcb7d09820724384872319421ac2080c4690a62191c0808425190905460228147012e26ec43989bb06760cf4658801503ae2df20a3c04502a2051c04b852f031e11444dd85290a121154172856503e612cc2b18a6b09ca032c2e383f9005a141413b826301f9063e0d789ba82a305442348453012e14c432785f90c8a179c2ea8147137606bc3b787590f0e0e1c34d415188d2114c29886450c1231fc4dd832f14d9051e4dd8097008a05440a382df031d065e2e384b2831f216c43941738cee12ca0aac0690bc505460228c15028f114c23485310c8a18244dd832f028e13041eb41478cf60914359410f85620a0c2cf40a789fe077a04bccb9021e0114228809713760cf41978b5b08a6142429782d702a211a40a38b3f1b5e12cc62f836f02aa05cc1ec83db046a029c212867d09820e2a0b9c045137611440878811028e2cfc14188710fe5057e1b0885282ab)) (q (ReplayFast.packedGroup 6 0x2bc06d8a8300ea0c321d6cacf0d9d0eae3ed830a873b2b3436742cb88920b2a1cbc4ad03f5059e0a0816680970acc02540a789f2029a024c2b300910e0e2288844814f13d4053437b85661cba1bcc4530ac507ee0fd8b5a86e31d143cc82bd0eed00160028c6106bf12b4378400598c200140cc86c3093e2a3a1a0c5a50d9d0c761738af886370c6c26a40ab96fa2dcc0e480ab01810c6e69c8cbc862f066408042e191f214f448440c7952a0fdc14480c709f60f8a16fc81d06ba205a137c42719121894137429d94aa1da212acced16b508560048011080632ea107c7931ad107ee2528b7c83a31ab40ce86c482af343437c414d8d761faa09ec10d085e2d945a884f702fe08ac6a182e10092135a095c793155e2bea052c0b50d4501e60208009005201d640c80fa8097012c0fd404f909a215a026c42f091d00860e882548037013c6af8750803300644cc813d00410066026899717e6266c010831b069e2a6c00c894701be00841d5899d009e210c56f899900f226841c68475014a23b400d8915029604ac03a898d04122a7a095c04f108601e44d0898b041e1f3c6094075934200841d5899d009e210c03c84750032251c03a814d132101d60338305165e07ac0f68c0707ae332439f40218032251c01080df1335013e00c831d128d008648a802107b62662010c3ad06bd00661a08019132a04ac1bd401980ea266401088b102ae264c00c8b4b0066013c159804d132e0c6c1bc8a93068504ae03a812b08f5055e026899700ea0b7a09ec019159101d609e80750032136209ec99b009a265c57188b101c60a72095c0e3133501d60b280a500ea15ec07b4075809a265c1a0839702860294476857b1086006c03a839d126a04ac1fd8157153e268410a820f027a2642095cadf132a15ec4218383133e04ac0268997062e15ec421807506820e5c0a1837082572684104812a87070d8c1c1439d90860294476804d132e0d041fe803c868326741a0839d06bf00841af847a873b267400c865c86bf2b8c4584341809a265c00c8b1913260b7c1d583b0809b0e744cc804d13260d641af431d81e2266a026c04d11620e74010404d806600640268b39063a2ccc1a04409882a314c0088d6c86bf29544ca402193320d7c0108019167900864cc802108f50a7614e891515be26546ab8cc487b70064564865d19c5059e03d816686f70fac48a437986f60d0401988b085bf0de44cc412b89a22632052c12b133603ac1ed80a509d60b7c51f8bf685bf04ac00c83db164a264c16f8998825710241ed89930996266409582de89971024265812b825604b452844cb87b6132c4c944d995922fda265c8b100320dfc68484290ba2265a204c99b014a0fe21edc99b014a036448a83f907b6265419f83eb133a12b43ad43db814a00dc55640a593360f6c4c980a51332006405f8b2505bd02960528993073a265c00c80bf164a0dfc458439d80320afa052c019006e342421485d101490e0e56f899486bf0e0c4c9402186f629544cb401993360084031801915ba264a00cc01913320d9c421807f05bf0e0c458402180322664036847b132a022403f808707220d641af898d1162251c4c9899f00422a9c4d082090b1e04fc0718914804300b41bd8997063a00841a083db11d900861a1802108da258a00cc01913410a761bf89928033022c00c8bf70032264c04288b114aa0dfc4cb413d853a262a00cc99b15be26541ce8091131a08240458085116201b409e884300322a7a09ec08f128e017c0308143028204f409f899d132224d448a832301a62e743e0840901b20b7c2d68737032911960ce8464899302a430e448f821a17c214dc50105460a6c25a4459895e077a220c46d067d0e3e1fd843e850b05845d641e98a9e28b429941058a4a0a140828a828147146c12f80a30abd05e60bc80b6831712b463041318552074c11a813108b2062c5af41a588ae2d0452a8c9282f30a2c0bc8aba819b0254066410789a60e841d8809109a903062b483a901822cac26984d5182e10f457f40c196fa0e3c0c3846d08a20c842b285210ad20ea429484fd020e135c060828b085219043ce8abb1771030626b85650a422df45f88529145215a468484410c82270406083f912662552083c18703d22eec2018a99034a05746b68b6f18a610f41fc8a6701aa0a2c083438f8aca148404b86f086430c84239857b167e135a190cb13162a135a040cabb055e0202128c17d0d4a367a029c01d00a62ccc295871480a702fc22f8b410a16115c4958d71064210c41f28d7315520a04029849d0a0a29242648250864313ec32841a9909e21541fe883682bb061c0ae84cb064229c43a481a9024a11ac5c082d1096610bc54c8a4112ce0dda0d4c187064229c45cc84cb02ba06a4006803500621324097838f14821c5a1c7cb2f09ad0c86265815d030e0e3c21781a7024a2e042b4832109ae123c32e438f82ba069c0928b73071e15a2267c16b14861b72265c15d030e129400e84cb1656069a265ca6b067e358c1c9812482bb069c25684a5003a2cac0ae8654894b2eec26a448f956601845dc8063091e043414e84530ad204940d4800d06ee1c5a247c06117720ab4042808f026a04bc217803503522dcc54c8a40835b0e4c26a84d301220e840d6848f096a13e43408564891f085c57d843d0cae) (ReplayFast.packedGroup 6 0x2954259845705b9012629781d9009207a42578178809313240418049015206ea024c6df0106129c32285d5009203fc5ed80b5018619fc07e868f062e2b32061c4a70c8a18243004083809209943a1804901030c5c4174049809202040f485650ac6020c3f8821f07fe020402480c303b207a40bc849f0aca020c3f8821f12561a5429886450baa2d842178a3d01a5020e0f485630aca058468a82ad021210bc086822b00d6020c26b8b47010a04d2041c42f058e020a084c049027a07a468a80c303b207a42b18179093e1a5c34a85310c8e1a4c30d81ac809307a4107804903421b7a024c56505ce0b94217822b021201ac024818a8343172c10781e90ac6159417382e5094e19142ea81a1074a0dec0cc839c8343172c04082e5048a06840f485630aca0adc25386450c1202a407f84d70316088c0f683a90aea16fc1be83ce8343172c0d086ce841f172c253864501fe083c302854b0d9d083e2e5820f0d2506862a584a70c8a03fc3024007889a112c0d08006807f03d401f420b9916188410588de83d31b7c0f4850d085614d20f9c4f916bd07a60f481f3041f030405581fa83e707a43a680c083d307a429086f683d3148437285210a4e09bc37d41df864612420eec1df0a4e1db4603886703e5010e45b804303ba22e20efc1df041e07a4257420f8a422d5c16b861518860b645db81f3968e135a0f4c0050181071e5718b151b190206040800501820202069cda70739020614c8c61038e0b5c60388670a4e1a5c04081e9020207cc0cc85130681020621782b1041e10ec0408c8f0ee61592040c20f010210bc67d84f50966034c2f58298841f02042978c0708b107a615482d106ea1592040c0810181076606080ab0e9a07ea083c4ad020e348c1cb41cf81ea0e220bcc4d50aca344c2b140ab9a4612b4002817908d6066424f86cf073a174c2ed85e50c9e02ac69282410ef21e6c4d68732834710f42b3418b982a0c7426b4179812e0d7a002c23509ae08d41678641186e001404085090c822aec1358263088e2dca05bcae307dd02065aa8d09016e30dc5aa844f0a120abc2ab8081045e07642288d2313822dcc17981e90816068c2c440b796aa023c15f8b72810302dc141844f01022aec11a818b02f205c42288d69039e01aa0f4c3ef084226ea0ecc2d7000906fe6528c7b073e0af411f85f90bb615e417c82fb198229bc03d8143184d059e0ce82870b6e1fb407f8166832702a40f4418f850e033a0c3c2ad031d059e0ce81be820f041c25c405d8282081c0b385af00b9057655784d4818311445be815d030e1e74060847315ce2ee45b78400818311440c3879d06420b5c0ae8bef16e62df4284833d018229c4007819310322efc0ec8d4718ca15842bb41d9860a0c0c6bb83dd01ed061e0ae8187071621cc5be8b7301822e6c10f842d18ca0a5c593418782ba2dcc1958b7d08a211cc1078ae716de0dda0aecb7d08a2061c0ae8472830f2dcc1958795030d05760ae8203030f0b145b98b7d08a208a43ce81d908e6061c53880c083b332fc16282290f3a07ec5be896106ca076426b845510d507662148cf503b10b1665f83f884530e2c65f828b16fa2584514801916e62e3c11482c50df508a65be8961071628a45b98b8f08a214bc2ac828b11f600644ef89f708fe084c263862d0b0208a469c8704845311444da83211586214a09bc2ad021a08a42178136899312a40838b40894f02a429b41e983d213742748ab6894b24f449d835d106d128652c86ce82130acc2178c29191e13d40848562891f1cfc00f447b87ee01d20dfc4bf037d0dfe25f819d17ca3302191c53d061501e6571807883c7197462141e18c2a310c0b08322835b1e3c0d6871c808722dc02181e112d100fe1bf803f01162b8c52a8d2c807f278c4fa837f007e022c4f78391010e255c04489b700da2b8c46380e301d6248447f813f03c628e42c3858d041227ea0f1c9b7118e076c0f189af15ce25da1bfc47b13f20dfc24789e286ff0104006837f069d11ee23d8d5713dd0dfe59e89d715c6231c23d89ef07420dfc4f4448f93ea038c1f5892088f72cf44eb8ae30ff9108e6d485b886eb219464742c788762ef20adc3a502b50a5e284855716fa2dcc14b80c0858b18ec4ef424f928624dc23f894084030e8432d413d856604f43924059916a234c23f88cc80a70994061850b086228f425e805904ca030c19a8c5900a61c82061c6df067203fc25e80c2837703fc10040c3894e0b1202cc2650ae20b1c02c81ad00a61e6202cc0590d9e06740dd405984ca06b41638059105a128416380530a8e12fc2118caa80b30ab41df8375021a0164061824e858f03fc25f8b5c835b06b426482c6835b076c3a781ac84a311fc12842d385a61efa20ac79f03ed100e05d80f8810308d404043db9366271417b895087371f442ab429587ce00b43c04257852a330a098c98112fe0d644c1409d94ca2a6c0b54075851201d203cc1ff00560e6a03ac545095a1bb42a28079013a01d45278a83095a04c424f86c3047e339435a825707af12fc6734131855e02dc61b813102a608bc17940db85622f3a063ca2514360d7443a409d8c1a1bba03ac0b100ea027436f4079950601e204ec0b5150619cc03cc2b102ea2f3c04e8313011201e203ac545095a150c27d83e31ae60f842aa8a83018e))) (q (q (ReplayFast.packedGroup 6 0x14a411582e500a504ae3678da70bad049e11b85290456121c0d18af88227134c3a6811305c6017c03284d502f215a427e815b054e299c09541138226345427c8dbe822713541c980910ba1014608980510efe064a089c19300ea0fdc02881930a42044c002814c8227064c083833f0216148403a8051159614f41bc83aa81e7077c05640518326148411585630aca10f407984b50966060c10f84070b8e117402880be81e7064c2908563087a15946c7822b09fe044c0c180f308ba08dc0ee80750a7a1992089c1930a42158c21e8565103e044c26b812703c6014422e411382262eba093c193020e069c290881f096e159426b81e30402117409380430d69042e2938bf1180e2d0422b85c714aa042a106c4291ab9082e19f81f5122625ac4b288410c62251205bc74b0d9d00161578005012e02da015c02b0ded06ee01581ba840700ac37d41fb80561aea0fbc02b0ebd07d6015833283db00ac2c841cf80561d5a0dac02b0e71064e01586f0826f00ac389410180561b9202ac055039d03361df86e88153091c024407b9ae2070c1648d9280bb01ec02e409795c62c542114053890e068c035402b80a6132404b802b094e19142ea810103320964129824309c613bc27686ef094e190c308864b0c5602a412d834d1512120424183f1042606d42dd80cc80a7014c376409783da1ad402986ed0056129c32285d5012e0664260839d04b2064c05881371a1d07b602986ed0056129c32285d5012e0664691839c83d318d4374416182c21ba20eac4170dd1054e63286e8811b054c04683c0837f01340d541bd98561ba20ddc585026906ce21481c0835b27544e783fd12750686083833e83072eb430a4025804a1cc20bfc025082905f60128a3c82e30094147416d804a0b520b5c025060d05860128cfa829b0094364414b804a05b209cc025090904d60128c28824f009417f4125804a09da08ec02506a1044e0128d76821f0094106410b804a365a079c0251af102fe0128bc681430094093409b804a0282040c0250c9101460128a5c809b009452b4049804a1412022c63f094100ae0268451008a025c015844117122dca015c025009a025c228852f008a01240928b2b19be02ac54c87ff010212d4219878d01362b9c604802b00a102060268cdf012e11440228049165602ac3ff82150a5e049410183f916561fec5b98ae706e600ac0568d090c82211a028c28b06150116026852f0102030409280450952114404b87ff00a2302c69e4051804a01442368a9908a212a40608635096a1e3457381d50056026c056830b051603cc604852d087e0f540de85ed023a11ba04dca4116e501160268469009a0204022845104aa181a040c04d0156348c0fd404d80a6044c3ba87430a2a044c040809b009a02fc29a86450bce0074430824d18ea0a0436782b915b630cc149409b809a1d0c040809b004a10c428a8135105e30f432286430c9e008c2f385dd0bf2082c5ba876681371d0c09a86430c9e28d42ee809a809b044c026808106121a1a026c0490236043c36a87350efa08fc09a8c3d0c8a190c05985d50bce18242ee804d07021d4c67786630aba2f4410981830296042a026c1350c8a182402686010e1d042e21c86010215043e024810f026a1914321864f0c1228d42ee81390e76180438141398c12012404d878b0c021c9a04dcc3d105e008c11f85f90a8e32b42d182bd0cc62f440df8d1914de0e7c104814308fa06c403d8abf01362d9a087c04903b60acc0878381026a1914321864f0baa179c51a85dd0bf21a1417c8199044607dc0e48b0b0e5a1d9c0df8cef0cc606cc24c410f83b6012409a86450c86193c51a85dd0bf2013439d878b047e1dac0df8d19194a32b463d8a6f029606cc2618144809b1824026810e826b2dac2da411382260a62087ccf70dd1007e00f8159083102d62a380b4821300945b240b5816a0422077c0250aad03b619f81911371009608780ed01162c4c08780250aa214242a98ae3008207fc014814d01ea03bc09a87f90f9604e43f2414d804a154c0ff810f0aa2142440487eb07361f1407887e1027304e46d14135821e03d407487d4821f142428581351422053419f810e829b284409a80ed0a1213cc285833f03422bf43288bfc826b28443dc40ed804a135a01dc08f1801009601d85090a0e009425783a71b8500960b0849f0076142427a84f30a0e142c268817f034e04d424e834914aa05343de87b70f4e1eac3da83990d76084c0be804902ae1ee43d6850f01ca03cc076836d0f461e943d08315004a025403e813f0ad5053628481a70a0e022459f8ae3008200341a7859d0f260a6435d41358a1205840bf84d1043212340a68089091208ec14c828302690536284803b0a161edc3d983591b3500ee0b8850909ea13cc01d84d1147e2ff41d1801302fe125410c8ad9197a0a640a6403b8a16141c0d6803b0a120cfc1fc816a835b05c452a85090a0e1c5a0b8c5090a1605c40d6833f188906b60b885090a160d843e3417189a21424285833f007605c416f41a1902a0da4411417182e2169c3d9417186b60d8c3d8416189ea07d4666414d8aa60a0c09a8233045a0b4c0b8830c826b142428381a70299043607580f115c61c1a084c6050a9e199c0df40c382ea30da05ac6050cce177c28b844914761dac1f48c7a8107) (ReplayFast.packedGroup 6 0x19e4351866f016a19c2060c1d706d502fe05f89e68037112400d82ca817f27b41fe893e817b11ec18f40b980ae0752055c0ab032502d666c84bd016902ae05484a30ddd02a608386ec813f033402b83e0812f0e84317409387f60f22042c3fb023101ce20686e880df10bc3744057885a1ba2029c10715510126015857c8037153466d4005811600ac2bd801f0092089400d8a4715c6002c006802900a601d40028a7507ce170418f8555076219746848503181e17bc39f82a50b660b0c2e240058af60014024822500361344589805315c6041c02b834d0322283202bc6f50d721b8c19b8a6880a714f41fb810700a31bbc1a68191139900fe21382ec8037007c02486ef003600fc002853f09f20c6a00dc225011603d402081510035012653c80f51a2100fe03a80f50a8213e404587f4800b0014630802781162ae40138ae302c5009e002801f0af6041c045802b008200340148a3f09aa122401384430091009e24b82eb007e03d401384770c990126244849705d6013c3c489fe804f00fc07a880d1389001600f8107005612ac2688a4716262b8c002800b00520fcc2b78109068e009c14a857b044a013c1758048809f0e143348a0b07010126571819101da28044bd89a313fa09444644027948e002429e83f7044a15ec024810d1aea0444032802680930bac16188010ce9009e175808b1a121744088841b021a11bc16189ca803f15ec083802b0a4a340425584d1148e009c5898ae3001616dc143800507e607e40ff856f01fe150c084834701c6029c6dd830f09be087c0aa8ca90786007c259810d0dd21a64237836f00de25d44ea84610d45009e0148027020e069c292825b005612ac2688225050e150c07180f1014e01240328221166a02a4027815700a223f413c8311179a334402186af057609d2028c0e3014e1662027c97112220fac4ba4049850e14942a180e3014e002c0e0827f061e091c05f84b48057013c024802b020e1a4a027c02b020e013c08582b31666354419f81e10fb603cc01580510c2a018c0278041017a060c07e8287023e03c452740518056013c1a382b3020e014404b8ae300f207f411b8615050a310a028c10b00561f6c0278b33020e0acc6a881e1067e03ca024c05700a21d34015852100a2345402782ad02161094083805305ea069c2388563053605cc10e814700920ffc22d8b9b00e6135c5728a7701720ca4097407383c200aa02bc2e500561484083804f02160214146807305662ccc6a8833f050e078452787db02da0c2c07880e300ae033c57180eb0f0901ce039802b020e024c2db86e0812700ac08381a700e6024c2db86b28127044c015849f02cd0216039802b0b9616dc36640738056013c03982b31aa21ba41db854904d101ce2e583cb01fe00ac083812a8057021406081ed022601cc04280c10216080c24f802b03f62e5431385db01a502160278b33020201cc027811b037607dc08980ab0056042c101849f070d01ce027801d055a042c1018113093e076401581350dbe1ba42a4838680a7013c089849f00a601cc042801d0daa024c09b85cb03b206d4015833904ad024e027813d010b014c039810b0406013c089849f039e152c04280ab166600ac1c386d4810b044c0298073039e042c101849f026e03040158449097e1192039c79d0109014e027805300e6139c042c2d700a101ce02780531666044c03983350daa0d1c20f849f021629b4305862302521b6a039c1070ee9014e29081070216069c02982e50b960b5c66880730c2a0adc2b181950b3602143a98acd0ba6179458581c902ee05c41438602810b014c2e582d700e6041c0898cd1093e1b2c35883d7159901ce02985cb0226041c24f810b19a21dec3888755097e0cd40db4053820e044c0d38521009e042c028807b055a1e7400e8d15054633442b1833f0fb601cc36d404f83260214029804f0226041c361849f0dda11241bf86b4810b014c0278113093e042c10181070d721b1c37a833504ad01ce301853d00e63574098407383ce14f406387d908fe260202bc2e50226042c29e80c880a7013c17285290b960b5c2b18195056a03bc203814c809f042c0c1805301de04545fe81790ac6013c27f8196809f060c2e581790ac6015c631805301de013c08a81130aca114c172868d010a0e94320820d09a216a405581db013e3384258809b0092032c1318017094a2fe41e284130fba0824039405780a603bc0bc8565030604542b183a50c82083402b84b30b8e0124092826301ed015e02980ef009e07bc0c18115022605e42b1856508a60e9432082e50d1a08342e580ab021613fc2588117083a00242d6838302e235cc04980850226134412d818f03ea0fe410589a710be232c02b8924809f060c02980ef022a044c0bc85630aca114c1fd82e50d1a02141d28641041a13442e580ab093e042c25a81f9096e12ec27f819917862bdc204826707ca000402784ae822b05e42b184d7031607ac40340538306172c0bc8563022a155417281130156127c08581a307f608ac6c8812700a610140c585a10c8202145fe833f03fe06645e184af18de05ac000804f809e1a4435488030889013e19f8287094a013c1e2803d081d068e08980ab021612bc0c185b70865060e3a6805082f314a40f9805082b7254429e895c8227044c341805080a7)) (q (ReplayFast.packedGroup 6 0x10a40148d090c7a009413680b50c2e1b1a002c00509ad01764e189b105ee253a029c05302be2a6c4ef405393a60d9c429404f94aa2c6c0ea4033940a21641b08a02801f004c030806300da021c019808b011201fc0158113005a136c1ab80bb020a071400780e901c2013c1a2813700ba0264041404f8066003c074802500a60f9a007c113012213ec007802515520f7a007c033005a018c0458087001e017c05d80d501f600ac082801306ae044c1a2804f001e00cc00580c501820414009800b030d026604c88d51132249c0a68916813302644c788ef116605344d440998282084412e8099120e0ebc3e1409984ba08440a083590722053c19387c308822a941a688eb1b4223c2041c139129623a448789490722081c0a4809501310176019808b010e257c019807f01162344019808b0106002c0438123143a160c1a5805c809f013c09b414f9426241450689bd12b6232c0a6c3910246017209bca03140a0d644ff40c181d2043a019c033001e002c0604033806602ee07580f3012100ce02f802b005a018405d806300260d5c0298032815b127c09b8361027100ce0938032810f004c031834f0226023c0438aa90159051e21c86f28007000c30f413d80061b5a00fc01f032504e60ad819280a7014c0c9404f8006013a09bc747032504d66808192826306940c9412b80060552094c0031a35049e001863e819303240c9412580061cfa090c0030ee1047e2e681928233000c3384117800610da024c003009104560018cd0822336ec0c9410f949e064a083c0031a6d04160018d1c820333540c940f980062a1a07ac545032503ce143819281df14fc0c940eb8a4a064a06ec5230325036e00186c0819f000c36c40c780061b52061c00305dd02f600182ea8177000c17440b580060bc2052c0030475027600186da813714f40c940918a86064a046c0030e1900d600186ca802b064c0c2803518da0054292809a8107064c04182e11215020e038808302262424042c079067d020e4818369106603d448440818006123a038c193020e01c203dc02b0de501c60c989eb07ee01c203cc3f7032501d60128a9b064901660c981070dc1000e0c9828900f2016407f800300e901e60c9805901fe000c36f86c3076a0414079407599321b7a004c0a50dbd000e00180590fad0016002819280030024006811114860002038c33f03222742022c3570615000e061819300f2041c02c833f1a2200ac15880db02ea0c4c11c84d100060414166807b02c2020c1c6819300ea0bd400c830b007202bc57180e30426011445f891d02b604fc0384003832601e415881750626134406d810700ea14e402c833f1a22000c0b78a5102c2020404e80cf010a0234185814b04e60242057c1a70153369c4b7409d84e22e840a5830a8123033c042808d01ee0c2c096829c811b2b8c451408183260ac40ba831304720b4c06d4003832601e415881750626134406d821b020e016419f8d11005601d4179879106aa0c2c57180eb000501e60c982b102ea0c4c2a084f904721fd202dcd110325016623d8192808b0e3c1ac847f01da27b201cc9d913e20d644f24027804e06b201bca9b17fa270c1b389c6806727fc501835d10b100a60d08192804f06a41ae80ee804b064c019853f09f601140148027020e1514291843100ea203c5548039035600dc18f8024808b064c019853f0a4a148c27e8c3f00ae10c42aa8075008a203c0ae8039054a00dc5ce8d7d063e100a022c193006614fc2928075187e0bac08381a700ae369c291838f130a03b431f897d09461bb201cc193000a36e41e34033893e015c20f819314f2041c37786ed0a920402017c0a9032500b653c8192804b064c0838027005216dc01684211b5e136c0d7853b004900b60c985b70052009c2aa8729020e0f7403a802d0a760d0c0128081053e02d2016c1930aaa07fc2db8107004e0f746b98b3f01f200dc68480d4804f0f7c1f18c1d005200b40c98113031a155403a802714f206e404884d10a7e133c5fe82bf065900b61ef83e3183a00b401981930a86149429184fd00ae293c0cc8075005e2ae40e3805f1a3a02ec0e48d7d184a0112019c02d07c60f7c02b80e9015a0b0401b8267096500b60c983e3005a151429f852301d20272016c19307be155460e8029005a13e429185250a7611cc0178a4b00f100be0c98075015a194c1aa402d83260f8c2a180e9015a00b409c814a805b064c1f1854301d2126c05640298326092c006802d07c600a40178a7906a500b60c9824b086200241ee8033007200b41f98059017a3424268853f0a4a211a02cc19314f2064c01c824b00660fcc01680370012107c2188057067a0f7411180af0a8615540fe821700ea2a6c087802b0b6e037402d816502f6023406381150de60e3c0c980750b8a10e41b8824f00b204844864115832601d41c785490ce21a9c17e85f50b8a181415e857e81bb064c03a80dd173a02d62d980b4815f064c292853b015d00de0c9853f0a460272017c193001a00dc01a802f015a0fcc2688a79099d044e0838192820312f4080410b90a6274c1ae89de82030cd45ea40b9819a02e2032c065150903f6037817c81e70f445eb83ac817f02fc0d4836101df278449e83fd13b503b621c879881a708fc28d81cc8197270c1ae89c4818f053c6be40b58056) (q (ReplayFast.packedGroup 6 0x1b12002c00500160374004400b800a003c089800b021201e40558da7034e261a005c0790049002603c80ee800b003400580250226000c24f800f005600b40848075034e00440048013019a0f7c00a80811b7a1f040328005006602946d3811f0f520bdc05886ed011a006c04e401599c202e2009c1a7001600ac1c78da7028e2612008c00f001600940898109034e00b4015809f071e369c4c280ed001600ac4c480010de5003e0158010801b01e4012800d052a0f9c0078b3c8023000c09380bd002201e400986f30872281a009c153013e040c05880b680230e3c21a86f30a3229fc33385d5075a02c400c400180061b0c26184c50a2e151c11f802f0892007c00a823f0a2e151c0178449000218e42ef848b0bd208c42e985fd003e117c12d84c50ab2023400e8117006a097c1308291159a2b3c0d8847f012a07240e5819f096e170c1b7856d06620c62000c0010016007c017823f07660ed4063802507c20f7c1dd83bd01620cbc60280b1093e112422f825b0a2e1564233819f03360d345f085d90ba615b431585e50b86120c0c08291022a007401a4001805e004c23c847f002e00042a6841f004e00841d9847500220cbc45486270bb62f84058807907c100461dc83b317d20f942e98011146a013c494825d07d2157a013c54d089208fc28b8547046218e423185d30c260cbc5f080b1079a031c1f681e88003005c009847f08f200bc224823f0a2e11d42a380270ab6097400086390c260fd2000c02107660ee402b804f12520044000809e804f08fc28b80270bbe199c130802907d229fa014c017005e009c3338517047e11242a382310916174c5f08253016200a423086368053151c2af843909e200640634027805e005c28b823f0a8e112431c85d517c202c401083b9003301e404f4017803e00bc224823f0986131428b8547002b0af400a876b0032005c2fa83e90c71004e00f84c3098a004c017823f0a2e151c01380c7066e128c22483b5067615342314027805e128c224823f0a2e11d42a3834d090618a431c83b30772015c0278079144500861da80c6803f00bc66184bf033a176431184a3172900760238b5f0556074c00e812509fe140427c866102fd00765a2804716be074c09485010541005e17d801705f100664538c31002f04fc0a240158af2178433585f714fe0bec24982f8802708fc15e851701a6097c05181430bc217dc0a282f880030394000401181ae0002006c0e90001002e04d80008013039c0004005815a257a001c0f3000300ac02d8113000a01e4000802917fa0142000c00d01d6000c0008a9b02962c6c1398113000a01e40c88d4d0de500060028001061601e40144003800a000403c800300120d54014830a80130034034812b0191000e0068005000201e40758247029609fc13e830b19ea07c2000c001000a003407580e315c6029c0018247026604040a5827f04fa08845d08bcd03e201ac045808903f201c4002807919ea044c0578da706b225c2001c00d000a038c57180f1000203ac001811104fa2e845e6824906aa032462e856f00c2010c59e801f00e2004c0464003820e001409583b100e22b8c59e8041001607c400c835501f203c4024813b02b2043434f807d0072104410985aa8003044c000800d000a0c04075805500f22e341a9830b026a000c06c840f01be0054268801100110056002800d060203ac6378079037e2c1c04980168003001403c800d01d6117c5c6830118de0d4c02a830b0002024c00a8b07002f09ec00b81a702120aac0398188802b117c00084ff034e2d7c00084ff000a117c006830101d6015403c8b8d06a60c2c00180d1002a09ec2cc80c2802b002c0d9830a8003003422f81a7060200140758055026a01e45c68353061613440df8031099a000c06f80d901a200440008119002a005e083812b076100561ed805d066e1a72008c031034e0acc02581d30b29000e0068005060203ac02a813509a231bc0d380a7002203dc0478015020201340df801704f204ac01d804b0005005e0e08bcd0096048200ac00d04422f0c1874011801a029c075811d002a0c3a006c021002200340028b9d01be0364071802b037a02f40938849127223cc01e894c80230014015838f001a2e7406f80d901c601e402d8011022604bc00e8017061500761008029004d005e14080be80230d4c1aa801100ce0352009c3db06b20172006c05b002e00840898013008a014c006819101510036015801d017a049c01b800c80a7044c0428004808b044c08d81db166605f419f8191109601140968052808b212c08d858b01ee028445e40138042005c08980130032046c0d3830103b62ccc0be8af7032201bc425891b008a2c84029c58b11790116425802b1362081403b82270ae6135c2148d091486025c05a800d139a273c1ca8326802707140e180690852004c5548044802f001403c80f102260cfc01586df002e022408286ed0672017409e4017800a01e401080f115c6044c19f86df02362ae402080170dda0ce448d894f117a25bc09f819d02d10086002807902261f5c07f86df0dda0cdc1e9860f0bf2176c5ec8c8300422f8411e819903a20b6c06d4037806e2122006c0cb10910016016800501ea1344038805301122cfc02089d3001a0d641ec4005800a014c0388bfd02160244075810f0cb2) (ReplayFast.packedGroup 2 0x1310dde0024006800500f6044c00080030d89000608980cf0002076c6528a7d0cce17546978be10cea008c05980fd000e0edc005400980f6003428b8001000a044c06786b700061b140048c2f14fa079401f4005800a0164006c00504de1b7a005c0010916345a004c0cf057a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18559 : (runProg 6 (evenMask 217) (s18559,get4 s18559 0) p18559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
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
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h44 h48 h64 h76 h84 h90 h100 h102 h107 h112 h117 h119 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4161 u20 20) u48 48) u84 84) u112 112)
  have u67 := (R (R (R (R Z4162 u20 20) u48 48) u84 84) u112 112)
  have u5 := (R (R (R (R Z4163 u20 20) u48 48) u84 84) u112 112)
  have u69 := (R (R (R (R Z4164 u20 20) u48 48) u84 84) u112 112)
  have u26 := (R (R (R (R (R Z5081 u20 20) u48 48) u84 84) u90 90) u112 112)
  have u36 := (R (R (R (R (R Z5131 u20 20) u48 48) u84 84) u100 100) u112 112)
  have u43 := (R (R (R (R (R Z5158 u20 20) u48 48) u84 84) u107 107) u112 112)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s18559 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6478 u44 44),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1129,(R Z7775 u119 119),Z1129,Z1129⟩,Z2318,Z3663⟩,⟨⟨(R u71 Z362 71),Z6889,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1392,Z2634,Z4952⟩,⟨⟨(R u76 Z598 76),(R (R Z7136 u28 28) u119 119),(R u76 Z598 76),(R u76 Z598 76)⟩,Z1634,(R u121 Z2962 121),Z5209⟩,⟨⟨(R u1 Z823 1),(R Z7548 u44 44),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u38 Z1936 38),Z3353,Z5652⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6686 u119 119),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1172 71),Z7825,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u62 Z2354 62),Z3778⟩,⟨⟨(R u65 Z421 65),Z6927,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1495 u125 125),Z2668,(R (R Z5029 u48 48) u112 112)⟩,⟨⟨Z657,(R Z7255 u28 28),Z657,Z657⟩,(R u65 Z1695 65),(R u121 Z3045 121),(R (R Z5293 u48 48) u112 112)⟩,⟨⟨(R Z887 u20 20),(R (R Z7596 u28 28) u119 119),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u71 Z2007 71),Z3427,Z5958⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),Z6798,(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,(R u57 (R u26 Z1242 26) 57),(R (R Z2449 u107 107) u112 112),Z3854⟩,⟨⟨(R u76 Z481 76),(R Z6995 u28 28),(R u76 Z481 76),(R u76 Z481 76)⟩,Z1563,(R u62 (R u38 Z2792 38) 62),(R (R Z5089 u20 20) u84 84)⟩,⟨⟨(R u7 Z713 7),Z7380,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1760 u100 100) u102 102),(R Z3119 u128 128),Z5487⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z7727 u44 44),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u121 Z2117 121),Z3519,Z6046⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6860,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1364 u28 28),Z2579,Z3879⟩,⟨⟨(R u76 Z580 76),(R Z7072 u28 28),(R u76 Z580 76),(R u76 Z580 76)⟩,Z1594,(R u57 Z2940 57),(R (R Z5151 u20 20) u84 84)⟩,⟨⟨(R u71 Z751 71),(R Z7483 u44 44),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u36 Z1825 36),Z3256,Z5565⟩,⟨⟨Z1082,(R Z7751 u28 28),Z1082,Z1082⟩,Z2185,Z3575,(R Z6310 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6554 u28 28) u44 44),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1139 7),(R Z7792 u44 44),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2325,Z3708⟩,⟨⟨(R u71 Z366 71),Z6893,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u76 Z1439 76),Z2647,Z4961⟩,⟨⟨Z631,(R Z7163 u44 44),Z631,Z631⟩,Z1646,(R u126 (R u121 Z2996 121) 126),(R (R Z5228 u48 48) u112 112)⟩,⟨⟨(R u65 Z845 65),(R (R Z7563 u44 44) u119 119),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u38 Z1945 38),Z3373,Z5777⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6716,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1206 u56 56),(R u62 Z2367 62),Z3786⟩,⟨⟨(R u65 Z428 65),Z6939,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u126 Z1530 126),(R u120 Z2693 120),Z5042⟩,⟨⟨Z693,Z7276,Z693,Z693⟩,(R u65 Z1703 65),(R u121 Z3057 121),Z5421⟩,⟨⟨(R Z913 u84 84),(R Z7614 u44 44),(R Z913 u84 84),(R Z913 u84 84)⟩,(R u71 Z2018 71),Z3446,Z5975⟩⟩,⟨⟨⟨Z287,(R Z6839 u28 28),Z287,Z287⟩,(R u121 Z1276 121),(R u57 Z2509 57),Z3861⟩,⟨⟨(R u43 Z509 43),Z7001,(R u43 Z509 43),(R u43 Z509 43)⟩,Z1579,(R (R Z2848 u53 53) u56 56),(R (R Z5101 u20 20) u84 84)⟩,⟨⟨(R u7 Z722 7),(R Z7419 u44 44),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1765,(R u62 (R u57 Z3130 57) 62),Z5498⟩,⟨⟨Z1023,(R (R Z7737 u28 28) u44 44),Z1023,Z1023⟩,(R Z2131 u107 107),Z3531,Z6082⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6866,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1373,(R Z2586 u58 58),Z3883⟩,⟨⟨(R u76 Z586 76),(R Z7078 u44 44),(R u76 Z586 76),(R u76 Z586 76)⟩,Z1600,(R u57 Z2944 57),(R (R (R (R Z5165 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z7512 u28 28),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,(R u36 Z1834 36),(R (R (R Z3261 u119 119) u125 125) u128 128),Z5580⟩,⟨⟨Z1103,(R Z7757 u28 28),Z1103,Z1103⟩,(R u43 Z2202 43),Z3593,Z6350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6606,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1146 7),Z7801,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2332,Z3716⟩,⟨⟨(R u71 Z370 71),(R Z6897 u44 44),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1469 u30 30),Z2659,Z4974⟩,⟨⟨(R Z646 u69 69),(R Z7205 u28 28),(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1657 u128 128),(R u57 Z3020 57),Z5242⟩,⟨⟨(R u65 Z853 65),(R Z7588 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1984 7),Z3385,(R (R Z5818 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6738 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u120 Z1217 120),(R u126 Z2393 126),Z3824⟩,⟨⟨Z440,(R Z6961 u28 28),Z440,Z440⟩,(R u126 Z1542 126),(R u117 Z2764 117),(R (R Z5060 u20 20) u84 84)⟩,⟨⟨Z700,Z7302,Z700,Z700⟩,(R u36 Z1715 36),(R (R (R Z3092 u44 44) u58 58) u64 64),Z5429⟩,⟨⟨Z932,(R Z7689 u28 28),Z932,Z932⟩,(R (R (R Z2078 u100 100) u102 102) u112 112),Z3491,Z5998⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z6843 u28 28),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R Z1282 u90 90),(R u121 (R u117 Z2538 117) 121),Z3866⟩,⟨⟨(R u76 Z525 76),(R Z7027 u44 44),(R u76 Z525 76),(R u76 Z525 76)⟩,Z1583,(R u120 Z2923 120),(R (R Z5109 u20 20) u84 84)⟩,⟨⟨(R u71 Z736 71),(R Z7446 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z1814 u67 67) u100 100),(R u126 Z3205 126),(R (R Z5514 u48 48) u112 112)⟩,⟨⟨(R u117 Z1056 117),(R Z7743 u28 28),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R (R Z2159 u44 44) u58 58),Z3550,(R Z6130 u28 28)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6876,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1378,(R Z2608 u118 118),(R (R Z4908 u20 20) u84 84)⟩,⟨⟨(R u76 Z590 76),(R Z7124 u44 44),(R u76 Z590 76),(R u76 Z590 76)⟩,Z1604,(R (R u57 Z2948 57) u58 58),(R (R (R (R Z5176 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R u76 Z790 76),(R Z7524 u28 28),(R u76 Z790 76),(R u76 Z790 76)⟩,(R (R Z1897 u5 5) u53 53),Z3325,Z5616⟩,⟨⟨Z1108,(R (R Z7762 u28 28) u119 119),Z1108,Z1108⟩,(R (R u43 Z2213 43) u44 44),Z3613,Z6375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6634,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1161 71),(R Z7813 u44 44),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2344 u125 125),Z3756⟩,⟨⟨(R u1 Z398 1),(R Z6913 u44 44),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1481,Z2663,Z5013⟩,⟨⟨(R Z651 u69 69),(R Z7248 u28 28),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1680,(R u57 (R u43 Z3030 43) 57),Z5271⟩,⟨⟨Z864,(R Z7592 u28 28),Z864,Z864⟩,(R u7 Z1993 7),Z3415,(R (R Z5846 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6783 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u120 Z1228 120),(R u43 Z2413 43),Z3835⟩,⟨⟨(R u76 Z467 76),(R Z6982 u28 28),(R u76 Z467 76),(R u76 Z467 76)⟩,Z1554,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z5068 u20 20) u84 84)⟩,⟨⟨Z704,(R Z7353 u28 28),Z704,Z704⟩,(R u38 Z1729 38),Z3105,Z5441⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z7697,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,(R u57 (R u43 Z2095 43) 57),Z3501,(R Z6014 u44 44)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z6852 u44 44),(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u121 Z2547 121),Z3875⟩,⟨⟨(R u76 Z576 76),Z7060,(R u76 Z576 76),(R u76 Z576 76)⟩,Z1588,(R (R u120 (R Z2929 u119 119) 120) u128 128),(R (R Z5121 u20 20) u84 84)⟩,⟨⟨(R u71 Z745 71),(R Z7457 u44 44),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u36 Z1819 36),Z3211,(R (R Z5544 u48 48) u112 112)⟩,⟨⟨(R Z1070 u69 69),(R (R Z7747 u28 28) u119 119),(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2173,Z3568,(R Z6194 u28 28)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z6885,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1388,Z2620,(R (R Z4920 u20 20) u84 84)⟩,⟨⟨(R u76 Z594 76),(R Z7132 u28 28),(R u76 Z594 76),(R u76 Z594 76)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z2955 121),(R (R Z5182 u20 20) u84 84)⟩,⟨⟨(R u76 Z801 76),(R (R Z7530 u28 28) u119 119),(R u76 Z801 76),(R u76 Z801 76)⟩,(R u38 Z1925 38),Z3339,(R (R Z5636 u48 48) u112 112)⟩,⟨⟨(R Z1125 u118 118),(R Z7766 u28 28),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R (R (R Z2289 u100 100) u107 107) u112 112),Z3619,(R Z6386 u44 44)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6538 u28 28),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1132 7),(R Z7778 u44 44),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2320,Z3670⟩,⟨⟨(R u71 Z363 71),Z6890,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u76 Z1426 76),Z2637,Z4953⟩,⟨⟨Z599,Z7147,Z599,Z599⟩,Z1637,(R u121 Z2963 121),Z5216⟩,⟨⟨(R u1 Z825 1),(R Z7557 u44 44),(R u1 Z825 1),(R u1 Z825 1)⟩,(R u38 Z1937 38),Z3355,(R (R Z5768 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6694 u44 44),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1182,(R Z7828 u44 44),Z1182,Z1182⟩,(R u62 (R u38 Z2356 38) 62),Z3780⟩,⟨⟨(R u65 Z422 65),(R Z6928 u44 44),(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1496 u125 125),(R u36 Z2669 36),(R (R Z5036 u48 48) u112 112)⟩,⟨⟨Z663,(R Z7261 u44 44),Z663,Z663⟩,(R u65 Z1698 65),(R u121 Z3046 121),(R (R Z5297 u48 48) u112 112)⟩,⟨⟨Z909,Z7597,Z909,Z909⟩,(R u71 Z2010 71),Z3428,Z5962⟩⟩,⟨⟨⟨Z247,(R Z6808 u28 28),Z247,Z247⟩,(R u57 (R u26 Z1244 26) 57),(R (R Z2450 u107 107) u112 112),Z3858⟩,⟨⟨Z484,(R Z6996 u28 28),Z484,Z484⟩,Z1566,Z2842,(R (R (R (R Z5095 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R u7 Z714 7),(R Z7396 u119 119),(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1761 u100 100) u102 102),(R Z3120 u128 128),(R (R Z5488 u48 48) u112 112)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z7733 u28 28),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u121 Z2119 121),Z3521,Z6050⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6861,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1368,(R Z2581 u58 58),Z3880⟩,⟨⟨(R u76 Z581 76),Z7074,(R u76 Z581 76),(R u76 Z581 76)⟩,Z1595,(R u57 Z2941 57),(R (R Z5152 u20 20) u84 84)⟩,⟨⟨Z754,(R Z7491 u28 28),Z754,Z754⟩,(R u36 Z1828 36),(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R Z5566 u48 48) u112 112)⟩,⟨⟨Z1088,(R Z7752 u28 28),Z1088,Z1088⟩,Z2186,Z3579,(R Z6311 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6562 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1141 7),Z7798,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2326,Z3712⟩,⟨⟨(R u71 Z367 71),Z6894,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1442 u84 84) u90 90),Z2648,Z4965⟩,⟨⟨Z632,Z7165,Z632,Z632⟩,(R Z1654 u128 128),(R u126 (R u121 Z2997 121) 126),Z5234⟩,⟨⟨(R u65 Z847 65),(R Z7568 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u38 Z1949 38),Z3375,Z5778⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6721 u28 28),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1207 u20 20) u56 56),(R u62 (R u38 Z2368 38) 62),Z3789⟩,⟨⟨(R u65 Z430 65),Z6941,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u126 Z1535 126),(R u120 Z2697 120),Z5046⟩,⟨⟨Z695,(R Z7297 u28 28),Z695,Z695⟩,(R u65 Z1704 65),(R u121 Z3059 121),(R (R Z5424 u48 48) u112 112)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7627 u44 44),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u71 Z2021 71),Z3469,Z5978⟩⟩,⟨⟨⟨Z290,(R Z6840 u28 28),Z290,Z290⟩,(R u121 Z1277 121),(R u57 Z2521 57),Z3862⟩,⟨⟨(R u43 Z512 43),(R Z7012 u44 44),(R u43 Z512 43),(R u43 Z512 43)⟩,Z1580,(R (R Z2849 u53 53) u56 56),(R (R Z5102 u20 20) u84 84)⟩,⟨⟨(R u7 Z723 7),(R Z7440 u44 44),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u43 (R u36 Z1770 36) 43),(R u62 (R u57 Z3131 57) 62),Z5502⟩,⟨⟨(R (R Z1046 u5 5) u53 53),(R Z7738 u28 28),(R (R Z1046 u5 5) u53 53),(R (R Z1046 u5 5) u53 53)⟩,Z2136,Z3545,(R Z6086 u44 44)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6867,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1374,Z2590,Z3886⟩,⟨⟨(R u76 Z587 76),(R Z7091 u44 44),(R u76 Z587 76),(R u76 Z587 76)⟩,Z1601,(R u57 Z2945 57),(R (R Z5171 u20 20) u84 84)⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z7514,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,(R u36 Z1837 36),Z3319,Z5586⟩,⟨⟨Z1104,(R (R Z7759 u28 28) u44 44),Z1104,Z1104⟩,(R u43 Z2207 43),Z3609,(R Z6362 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6610,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1148 7),(R Z7808 u44 44),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2334,Z3718⟩,⟨⟨Z387,Z6898,Z387,Z387⟩,(R Z1470 u30 30),(R Z2660 u119 119),Z4978⟩,⟨⟨(R Z647 u69 69),Z7207,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1658 u128 128),(R u57 (R u43 Z3021 43) 57),Z5245⟩,⟨⟨(R u65 Z854 65),(R Z7589 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1987 7),Z3386,(R (R Z5821 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6743,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1222,(R (R Z2396 u102 102) u112 112),Z3825⟩,⟨⟨(R u26 Z450 26),(R Z6967 u44 44),(R u26 Z450 26),(R u26 Z450 26)⟩,(R u126 Z1546 126),(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),(R (R Z5063 u20 20) u84 84)⟩,⟨⟨Z701,(R Z7303 u44 44),Z701,Z701⟩,(R u38 (R u36 Z1723 36) 38),(R (R (R Z3093 u28 28) u58 58) u64 64),Z5433⟩,⟨⟨Z935,(R Z7690 u28 28),Z935,Z935⟩,Z2083,Z3495,Z6002⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z6844 u28 28) u44 44),(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R u121 Z2541 121),Z3868⟩,⟨⟨Z531,(R Z7035 u119 119),Z531,Z531⟩,Z1584,(R (R u120 (R (R Z2925 u118 118) u119 119) 120) u128 128),(R (R Z5114 u20 20) u84 84)⟩,⟨⟨(R u71 Z739 71),(R Z7448 u28 28),(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R (R Z1815 u67 67) u100 100) u107 107),(R u126 Z3206 126),Z5515⟩,⟨⟨(R u117 Z1058 117),(R (R Z7744 u28 28) u44 44),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R (R Z2162 u44 44) u58 58),Z3563,(R Z6131 u28 28)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z6879 u44 44),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1379,(R Z2611 u118 118),(R (R (R (R Z4914 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R u76 Z591 76),(R Z7128 u28 28),(R u76 Z591 76),(R u76 Z591 76)⟩,Z1605,(R u121 Z2949 121),(R (R (R (R Z5177 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R u76 Z795 76),(R (R Z7527 u28 28) u44 44),(R u76 Z795 76),(R u76 Z795 76)⟩,(R u117 Z1911 117),Z3326,Z5631⟩,⟨⟨Z1110,(R (R Z7763 u28 28) u44 44),Z1110,Z1110⟩,(R (R u43 Z2214 43) u44 44),Z3614,Z6378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6638 u44 44),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1163 71),(R (R Z7814 u44 44) u119 119),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2345 u125 125),Z3763⟩,⟨⟨(R u1 Z402 1),(R Z6922 u28 28),(R u1 Z402 1),(R u1 Z402 1)⟩,Z1484,(R Z2664 u119 119),(R (R Z5014 u48 48) u112 112)⟩,⟨⟨Z652,(R Z7249 u28 28),Z652,Z652⟩,(R u65 Z1689 65),(R u57 Z3031 57),Z5276⟩,⟨⟨(R u26 Z873 26),(R (R Z7593 u28 28) u44 44),(R u26 Z873 26),(R u26 Z873 26)⟩,(R u7 Z1995 7),Z3422,(R (R Z5852 u48 48) u112 112)⟩⟩,⟨⟨⟨Z141,(R Z6789 u44 44),Z141,Z141⟩,(R Z1229 u84 84),Z2441,Z3837⟩,⟨⟨(R u76 Z470 76),(R Z6992 u28 28),(R u76 Z470 76),(R u76 Z470 76)⟩,Z1557,(R (R (R u117 Z2771 117) u119 119) u125 125),(R (R Z5071 u20 20) u84 84)⟩,⟨⟨Z705,(R Z7354 u28 28),Z705,Z705⟩,Z1746,Z3106,Z5467⟩,⟨⟨(R Z943 u3 3),(R Z7701 u44 44),(R Z943 u3 3),(R Z943 u3 3)⟩,(R u57 (R u43 Z2097 43) 57),Z3503,Z6022⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6856,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1341,(R u121 (R u117 Z2550 117) 121),Z3876⟩,⟨⟨(R u76 Z577 76),Z7061,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1589,(R (R u120 (R Z2930 u118 118) 120) u128 128),(R (R Z5122 u20 20) u84 84)⟩,⟨⟨(R u71 Z746 71),(R Z7464 u44 44),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u36 Z1821 36),Z3231,Z5550⟩,⟨⟨Z1076,(R Z7748 u28 28),Z1076,Z1076⟩,Z2177,Z3570,(R Z6218 u44 44)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z6886,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1389,Z2623,Z4927⟩,⟨⟨(R u76 Z595 76),(R (R Z7133 u28 28) u44 44),(R u76 Z595 76),(R u76 Z595 76)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z2956 121),(R (R Z5185 u20 20) u84 84)⟩,⟨⟨(R Z808 u112 112),Z7531,(R Z808 u112 112),(R Z808 u112 112)⟩,(R u38 Z1928 38),Z3341,Z5638⟩,⟨⟨(R Z1126 u118 118),(R (R Z7768 u28 28) u119 119),(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2295,Z3620,Z6394⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6542 u28 28),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1135 7),(R Z7787 u44 44),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2322,Z3672⟩,⟨⟨(R u71 Z364 71),(R Z6891 u28 28),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1427,Z2642,Z4956⟩,⟨⟨(R Z621 u5 5),(R Z7148 u44 44),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1640,(R (R u121 Z2964 121) u125 125),Z5221⟩,⟨⟨(R u65 Z840 65),(R Z7561 u44 44),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u38 Z1940 38),Z3357,(R (R Z5772 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6713,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1203 u20 20),(R (R Z7829 u44 44) u119 119),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u62 Z2358 62),Z3782⟩,⟨⟨(R u65 Z424 65),(R Z6936 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1498 u125 125),(R u36 Z2674 36),(R (R Z5037 u48 48) u112 112)⟩,⟨⟨Z686,(R Z7268 u44 44),Z686,Z686⟩,(R u65 Z1700 65),(R u121 Z3048 121),Z5301⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7601 u44 44),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u71 Z2012 71),Z3443,Z5970⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z6814 u44 44),(R u38 Z267 38),(R u38 Z267 38)⟩,(R u57 Z1248 57),(R Z2451 u112 112),Z3859⟩,⟨⟨(R Z491 u90 90),(R (R Z6997 u28 28) u44 44),(R Z491 u90 90),(R Z491 u90 90)⟩,Z1574,Z2843,(R (R Z5096 u20 20) u84 84)⟩,⟨⟨(R u7 Z716 7),Z7403,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1763 u102 102),(R Z3123 u128 128),(R (R Z5489 u48 48) u112 112)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z7734 u28 28),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R u121 Z2126 121),Z3522,(R Z6062 u28 28)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6864,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1369,(R Z2582 u58 58),Z3881⟩,⟨⟨(R u76 Z582 76),Z7075,(R u76 Z582 76),(R u76 Z582 76)⟩,Z1597,(R u57 Z2942 57),(R (R Z5155 u20 20) u84 84)⟩,⟨⟨Z758,Z7493,Z758,Z758⟩,(R u36 Z1830 36),(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R Z5570 u48 48) u112 112)⟩,⟨⟨Z1089,(R (R Z7753 u28 28) u119 119),Z1089,Z1089⟩,Z2187,Z3589,(R Z6334 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6586 u44 44),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1143 7),(R Z7799 u44 44),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2328,Z3713⟩,⟨⟨(R u71 Z368 71),Z6895,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1447,Z2649,Z4966⟩,⟨⟨Z635,(R Z7167 u44 44),Z635,Z635⟩,(R Z1655 u128 128),Z3018,(R (R Z5240 u48 48) u112 112)⟩,⟨⟨(R u65 Z849 65),(R Z7578 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1977,Z3382,Z5788⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6732,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1210,(R u126 Z2380 126),Z3821⟩,⟨⟨(R u65 Z431 65),(R Z6942 u44 44),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u126 Z1536 126),(R u120 Z2703 120),(R (R Z5058 u20 20) u84 84)⟩,⟨⟨Z696,Z7299,Z696,Z696⟩,Z1706,(R Z3069 u107 107),Z5425⟩,⟨⟨(R Z915 u90 90),(R Z7633 u28 28),(R Z915 u90 90),(R Z915 u90 90)⟩,Z2030,Z3470,(R Z5990 u28 28)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z6841 u28 28),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R u121 Z1279 121),(R u57 Z2522 57),Z3863⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z7019,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,Z1581,(R Z2850 u56 56),(R (R Z5105 u20 20) u84 84)⟩,⟨⟨(R u7 Z725 7),(R Z7444 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u43 (R u36 Z1773 36) 43),(R u62 Z3191 62),Z5508⟩,⟨⟨(R (R Z1049 u5 5) u53 53),(R Z7741 u28 28),(R (R Z1049 u5 5) u53 53),(R (R Z1049 u5 5) u53 53)⟩,Z2154,Z3546,Z6094⟩⟩,⟨⟨⟨Z334,(R Z6874 u44 44),Z334,Z334⟩,Z1375,Z2602,(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R u76 Z588 76),(R Z7097 u28 28),(R u76 Z588 76),(R u76 Z588 76)⟩,Z1602,(R u57 Z2946 57),(R (R (R (R Z5172 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R u76 Z785 76),(R Z7518 u44 44),(R u76 Z785 76),(R u76 Z785 76)⟩,(R (R u36 Z1842 36) u44 44),Z3321,Z5609⟩,⟨⟨Z1105,(R Z7760 u28 28),Z1105,Z1105⟩,(R (R u43 Z2210 43) u44 44),Z3610,(R Z6363 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6614 u44 44),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1149 7),Z7809,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2336,Z3733⟩,⟨⟨(R u1 Z389 1),Z6899,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1472 u30 30),(R Z2661 u119 119),Z4981⟩,⟨⟨(R Z649 u69 69),(R Z7217 u28 28),(R Z649 u69 69),(R Z649 u69 69)⟩,(R u1 Z1666 1),(R u57 Z3022 57),Z5246⟩,⟨⟨(R u65 Z856 65),(R Z7590 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1990 7),Z3388,Z5837⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6764,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u120 Z1223 120),Z2401,Z3830⟩,⟨⟨(R u26 Z459 26),Z6968,(R u26 Z459 26),(R u26 Z459 26)⟩,(R Z1547 u90 90),(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),(R (R (R (R Z5066 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨Z702,(R Z7322 u28 28),Z702,Z702⟩,(R u38 (R u36 Z1724 36) 38),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z5437⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R (R Z7693 u28 28) u44 44),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R u57 (R u43 Z2086 43) 57),Z3498,Z6006⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z6845 u28 28),(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R u121 Z2542 121),Z3873⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z7049 u44 44),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,Z1585,(R (R u120 (R (R Z2926 u118 118) u119 119) 120) u128 128),(R (R Z5117 u20 20) u84 84)⟩,⟨⟨(R u71 Z740 71),(R (R Z7449 u28 28) u44 44),(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R (R Z1816 u67 67) u100 100) u107 107),(R u126 Z3209 126),Z5516⟩,⟨⟨(R u117 Z1064 117),(R Z7745 u28 28),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2163,Z3564,(R Z6154 u44 44)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z6880 u44 44) u119 119),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1381,Z2613,(R (R Z4915 u20 20) u84 84)⟩,⟨⟨(R u76 Z592 76),(R Z7129 u28 28),(R u76 Z592 76),(R u76 Z592 76)⟩,Z1606,(R u121 Z2951 121),(R (R Z5178 u20 20) u84 84)⟩,⟨⟨(R u76 Z796 76),(R Z7528 u28 28),(R u76 Z796 76),(R u76 Z796 76)⟩,(R u117 Z1914 117),Z3333,(R (R Z5632 u48 48) u112 112)⟩,⟨⟨Z1114,(R (R Z7764 u28 28) u44 44),Z1114,Z1114⟩,(R u43 Z2215 43),Z3615,Z6382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6646,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1167 71),(R Z7823 u44 44),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2346 u125 125),Z3775⟩,⟨⟨(R u65 Z415 65),Z6924,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1487,(R Z2665 u119 119),Z5016⟩,⟨⟨Z653,(R Z7250 u28 28),Z653,Z653⟩,(R u65 Z1692 65),(R u57 (R u43 Z3032 43) 57),(R (R Z5285 u48 48) u112 112)⟩,⟨⟨(R u26 Z882 26),(R Z7594 u28 28),(R u26 Z882 26),(R u26 Z882 26)⟩,(R u7 Z1996 7),Z3424,Z5868⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),Z6791,(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,Z1235,Z2443,Z3839⟩,⟨⟨(R u76 Z477 76),(R Z6993 u28 28),(R u76 Z477 76),(R u76 Z477 76)⟩,Z1560,(R u62 (R u38 Z2789 38) 62),(R (R Z5072 u20 20) u84 84)⟩,⟨⟨(R u7 Z707 7),(R Z7355 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1758,Z3117,Z5468⟩,⟨⟨Z958,(R Z7708 u44 44),Z958,Z958⟩,(R u57 (R u43 Z2099 43) 57),Z3505,(R Z6026 u119 119)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6858,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1358,(R u121 (R u117 Z2551 117) 121),Z3877⟩,⟨⟨(R u76 Z578 76),Z7063,(R u76 Z578 76),(R u76 Z578 76)⟩,Z1591,(R u57 Z2938 57),(R (R Z5126 u20 20) u84 84)⟩,⟨⟨(R u71 Z748 71),(R Z7470 u44 44),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u36 Z1822 36),(R Z3233 u64 64),(R (R Z5559 u48 48) u112 112)⟩,⟨⟨Z1077,(R Z7749 u28 28),Z1077,Z1077⟩,Z2180,Z3572,Z6226⟩⟩,⟨⟨⟨(R u7 Z343 7),Z6887,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1390,Z2626,(R (R Z4930 u48 48) u112 112)⟩,⟨⟨(R u76 Z596 76),(R Z7134 u28 28),(R u76 Z596 76),(R u76 Z596 76)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 Z2957 121),(R (R Z5192 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),Z7537,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u38 Z1930 38),Z3351,Z5642⟩,⟨⟨(R Z1127 u118 118),Z7769,(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2310,Z3627,(R Z6398 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z6550 u28 28),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u7 Z1137 7),(R Z7791 u44 44),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2323,Z3707⟩,⟨⟨(R u71 Z365 71),Z6892,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u76 Z1430 76),Z2643,Z4960⟩,⟨⟨(R Z625 u5 5),(R Z7154 u44 44),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1643,(R u126 (R u121 Z2992 121) 126),Z5222⟩,⟨⟨(R u65 Z843 65),(R Z7562 u44 44),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u38 Z1943 38),Z3372,(R (R Z5773 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6715,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z7844 u44 44),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,(R u62 (R u38 Z2365 38) 62),Z3783⟩,⟨⟨(R u65 Z427 65),Z6938,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1499 u125 125),(R u36 Z2680 36),(R (R Z5041 u48 48) u112 112)⟩,⟨⟨Z692,(R Z7274 u44 44),Z692,Z692⟩,(R u65 Z1701 65),(R u121 Z3055 121),Z5302⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7608 u44 44),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u71 Z2016 71),Z3445,Z5974⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6829 u28 28),(R Z268 u5 5),(R Z268 u5 5)⟩,(R u121 Z1274 121),(R (R Z2452 u107 107) u112 112),Z3860⟩,⟨⟨Z493,(R Z6999 u28 28),Z493,Z493⟩,Z1578,(R (R Z2847 u53 53) u56 56),(R (R Z5097 u20 20) u84 84)⟩,⟨⟨(R u7 Z719 7),(R Z7413 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1764 u100 100) u102 102),(R u62 (R u57 Z3125 57) 62),Z5494⟩,⟨⟨(R Z969 u67 67),(R Z7736 u28 28),(R Z969 u67 67),(R Z969 u67 67)⟩,(R u121 Z2128 121),Z3525,Z6074⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z6865 u44 44),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1372,(R Z2584 u58 58),Z3882⟩,⟨⟨(R u76 Z584 76),Z7077,(R u76 Z584 76),(R u76 Z584 76)⟩,Z1598,(R u57 Z2943 57),(R (R Z5156 u20 20) u84 84)⟩,⟨⟨(R Z779 u12 12),(R Z7502 u28 28),(R Z779 u12 12),(R Z779 u12 12)⟩,(R u36 Z1831 36),(R (R Z3260 u125 125) u128 128),Z5576⟩,⟨⟨(R Z1098 u30 30),(R Z7754 u28 28),(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2188,Z3591,Z6342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6602,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1145 7),Z7800,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2330,Z3715⟩,⟨⟨(R u71 Z369 71),Z6896,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1461,Z2655,Z4973⟩,⟨⟨Z644,(R Z7198 u44 44),Z644,Z644⟩,(R Z1656 u128 128),(R u57 Z3019 57),Z5241⟩,⟨⟨(R u65 Z851 65),(R Z7584 u44 44),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1981 7),Z3384,(R (R Z5817 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6733,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u120 Z1212 120),(R u126 Z2384 126),Z3823⟩,⟨⟨Z436,(R Z6949 u28 28),Z436,Z436⟩,(R u126 Z1541 126),(R (R Z2716 u84 84) u100 100),(R (R Z5059 u20 20) u84 84)⟩,⟨⟨Z699,Z7300,Z699,Z699⟩,Z1712,Z3071,Z5426⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7650 u28 28),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u38 (R u36 Z2031 36) 38),Z3472,(R Z5991 u28 28)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R Z6842 u28 28),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R u121 Z1280 121),(R u121 Z2535 121),Z3864⟩,⟨⟨(R u76 Z522 76),Z7022,(R u76 Z522 76),(R u76 Z522 76)⟩,Z1582,(R Z2851 u53 53),(R (R (R (R Z5108 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R u71 Z733 71),(R Z7445 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z5511⟩,⟨⟨(R u117 Z1053 117),(R Z7742 u28 28),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R (R Z2157 u44 44) u58 58),Z3547,(R Z6098 u119 119)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6875,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1376,(R Z2607 u118 118),(R (R Z4906 u20 20) u84 84)⟩,⟨⟨(R u76 Z589 76),(R Z7103 u44 44),(R u76 Z589 76),(R u76 Z589 76)⟩,Z1603,(R u57 Z2947 57),(R (R (R (R Z5173 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨Z787,(R Z7523 u28 28),Z787,Z787⟩,Z1871,Z3324,(R (R Z5610 u48 48) u112 112)⟩,⟨⟨Z1107,(R Z7761 u28 28),Z1107,Z1107⟩,(R (R u43 Z2212 43) u44 44),Z3611,Z6370⟩⟩⟩,⟨⟨⟨⟨Z35,Z6622,Z35,Z35⟩,⟨(R u71 Z1158 71),Z7810,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2342 u125 125),Z3735⟩,⟨⟨(R u1 Z392 1),(R Z6900 u119 119),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1475,(R Z2662 u119 119),Z4990⟩,⟨⟨(R Z650 u69 69),(R Z7244 u44 44),(R Z650 u69 69),(R Z650 u69 69)⟩,(R u1 Z1672 1),(R u57 Z3029 57),(R (R Z5270 u48 48) u112 112)⟩,⟨⟨Z859,(R Z7591 u28 28),Z859,Z859⟩,(R u7 Z1992 7),Z3390,(R (R Z5842 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6769 u28 28),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u120 Z1224 120),(R u43 Z2412 43),Z3833⟩,⟨⟨(R Z462 u12 12),(R Z6972 u28 28),(R Z462 u12 12),(R Z462 u12 12)⟩,Z1553,(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),(R (R Z5067 u20 20) u84 84)⟩,⟨⟨Z703,Z7329,Z703,Z703⟩,(R u36 Z1726 36),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z5438⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R Z7695 u28 28),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u57 Z2089 57),Z3500,Z6010⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z6847 u28 28) u119 119),(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),(R u121 (R u117 Z2544 117) 121),Z3874⟩,⟨⟨(R u76 Z575 76),(R Z7058 u28 28),(R u76 Z575 76),(R u76 Z575 76)⟩,Z1586,(R (R u120 (R (R Z2928 u118 118) u119 119) 120) u128 128),(R (R (R (R Z5120 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R u71 Z742 71),(R Z7451 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1817 u67 67) u107 107),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z5519⟩,⟨⟨(R u117 Z1067 117),(R Z7746 u28 28),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2164,Z3566,Z6162⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6884,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1386,Z2619,(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R u76 Z593 76),(R Z7130 u28 28),(R u76 Z593 76),(R u76 Z593 76)⟩,Z1614,(R u121 Z2953 121),(R (R Z5181 u20 20) u84 84)⟩,⟨⟨Z798,(R Z7529 u28 28),Z798,Z798⟩,(R (R Z1919 u69 69) u102 102),Z3337,(R (R Z5633 u48 48) u112 112)⟩,⟨⟨(R Z1124 u118 118),(R (R (R Z7765 u28 28) u44 44) u119 119),(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u76 Z2284 76),Z3616,Z6383⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6674 u44 44),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1169 71),Z7824,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2348,Z3776⟩,⟨⟨(R u65 Z418 65),Z6925,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1490,Z2666,Z5020⟩,⟨⟨Z654,(R (R Z7253 u28 28) u44 44),Z654,Z654⟩,(R u65 Z1694 65),(R u57 Z3033 57),(R (R Z5292 u48 48) u112 112)⟩,⟨⟨(R u26 Z884 26),(R Z7595 u28 28),(R u26 Z884 26),(R u26 Z884 26)⟩,(R u7 Z1997 7),Z3425,Z5954⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z6796 u28 28),(R u76 Z178 76),(R u76 Z178 76)⟩,(R u57 (R u26 Z1239 26) 57),(R (R Z2448 u107 107) u112 112),Z3840⟩,⟨⟨(R u76 Z479 76),(R Z6994 u28 28),(R u76 Z479 76),(R u76 Z479 76)⟩,Z1562,(R u62 Z2790 62),(R (R Z5088 u20 20) u84 84)⟩,⟨⟨(R u7 Z710 7),(R Z7357 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1759 u100 100) u102 102),(R Z3118 u128 128),Z5472⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z7723 u44 44),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u121 Z2115 121),Z3506,Z6030⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6859 u44 44),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1363 u28 28),Z2560,Z3878⟩,⟨⟨(R u76 Z579 76),(R Z7064 u44 44),(R u76 Z579 76),(R u76 Z579 76)⟩,Z1592,(R u57 Z2939 57),(R (R (R (R Z5150 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R u71 Z749 71),(R Z7479 u44 44),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u36 Z1824 36),(R Z3234 u64 64),Z5564⟩,⟨⟨Z1079,(R (R Z7750 u28 28) u44 44),Z1079,Z1079⟩,Z2183,Z3574,(R Z6255 u28 28)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z6888,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1391,Z2632,Z4931⟩,⟨⟨(R u76 Z597 76),(R Z7135 u28 28),(R u76 Z597 76),(R u76 Z597 76)⟩,Z1633,(R u121 Z2961 121),Z5208⟩,⟨⟨(R u1 Z817 1),(R Z7542 u44 44),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u38 Z1931 38),Z3352,Z5646⟩,⟨⟨(R Z1128 u118 118),(R Z7772 u44 44),(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2316,Z3658,Z6430⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18559 ok18559)
