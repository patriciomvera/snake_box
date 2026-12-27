import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s32742 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14630469639) (lf 90117) (lf 90117)) (node (lf 57727112241161) (lf 8265096210403906191418) (lf 57727112241161) (lf 57727112241161)) (node (lf 14295916739) (lf 137999044771866) (lf 14295916739) (lf 14295916739)) (node (lf 2056413) (lf 1044916484390289428) (lf 2056413) (lf 2056413))) (node (node (lf 614411) (lf 1008889886529028120) (lf 614411) (lf 614411)) (node (lf 3959857203) (lf 1117002667207360584) (lf 3959857203) (lf 3959857203)) (node (lf 14832853205) (lf 1103512762401538096) (lf 14832853205) (lf 14832853205)) (node (lf 3244321) (lf 747687704002871332) (lf 3244321) (lf 3244321))) (node (node (lf 46732801155093) (lf 14630469672) (lf 46732801155093) (lf 46732801155093)) (node (lf 140750441922736) (lf 8486529214475047567450) (lf 140750441922736) (lf 140750441922736)) (node (lf 130307766132901) (lf 666607517547266056) (lf 130307766132901) (lf 130307766132901)) (node (lf 3539285) (lf 104465953243198) (lf 3539285) (lf 3539285))) (node (node (lf 1302559) (lf 9150620983040286703660) (lf 1302559) (lf 1302559)) (node (lf 119860459299010) (lf 134699301928968) (lf 119860459299010) (lf 119860459299010)) (node (lf 16040902862) (lf 666609715362562060) (lf 16040902862) (lf 16040902862)) (lf 83571943604235))) (node (node (node (lf 1335431) (lf 16643981323) (lf 1335431) (lf 1335431)) (node (lf 12483674274) (lf 12483280954) (lf 12483674274) (lf 12483674274)) (node (lf 102762974726248130400632900) (lf 138003608223776) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303889002688) (lf 738672808166719510) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 385055) (lf 864785690750451752) (lf 385055) (lf 385055)) (node (lf 12819308711) (lf 1008918473831350348) (lf 12819308711) (lf 12819308711)) (node (lf 105785658228184424664121374) (lf 1130517868430622782) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211569) (lf 855774093852000292) (lf 3211569) (lf 3211569))) (node (node (lf 10268893331) (lf 16643981352) (lf 10268893331) (lf 10268893331)) (node (lf 55531042021381) (lf 9150621011627589025888) (lf 55531042021381) (lf 55531042021381)) (node (lf 1071984270166999206) (lf 828752500516749320) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3514795) (lf 104458302816318) (lf 3514795) (lf 3514795))) (node (node (lf 14966841503) (lf 1117002666804314164) (lf 14966841503) (lf 14966841503)) (node (lf 121510062301325) (lf 1130500272888872972) (lf 121510062301325) (lf 121510062301325)) (node (lf 811091) (lf 7453232280287582666764) (lf 811091) (lf 811091)) (lf 1116976279532273688))) (node (node (node (lf 9463472261) (lf 8264979098121896673304) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 126456722931776) (lf 1433647) (lf 1433647)) (node (lf 66526963769429) (lf 1130517866685792292) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293449) (lf 936831191771381782) (lf 3293449) (lf 3293449))) (node (node (lf 1140957193) (lf 8456142888) (lf 1140957193) (lf 1140957193)) (node (lf 1414197357364863026) (lf 1117004866230616140) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 12986944728738600517664) (lf 16442392646) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3350935) (lf 909828290939273254) (lf 3350935) (lf 3350935))) (node (node (lf 48930482233353) (lf 8043681230626878980140) (lf 48930482233353) (lf 48930482233353)) (node (lf 57730333745223) (lf 126452293779558) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282196222757367775272) (lf 8560081958509419560968) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3457387) (lf 1071971067906097220) (lf 3457387) (lf 3457387))) (node (node (lf 1368227) (lf 116556688949300) (lf 1368227) (lf 1368227)) (node (lf 7449862223) (lf 138001058529300) (lf 7449862223) (lf 7449862223)) (node (lf 958565) (lf 6124994653782087483412) (lf 958565) (lf 958565)) (lf 1026915282100977708))) (node (node (node (lf 40134926016521) (lf 918817895323631640) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040583343) (lf 8265123239698251857992) (lf 16040583343) (lf 16040583343)) (node (lf 122610245066955) (lf 1130517866820010022) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162391) (lf 12348604448) (lf 3162391) (lf 3162391))) (node (node (lf 1204243) (lf 981896874993221672) (lf 1204243) (lf 1204243)) (node (lf 106115691405471) (lf 1026937271729553492) (lf 106115691405471) (lf 106115691405471)) (node (lf 7181492323) (lf 138004682096728) (lf 7181492323) (lf 7181492323)) (node (lf 3293511) (lf 101166881488944) (lf 3293511) (lf 3293511))) (node (node (lf 10404368998033136959498) (lf 954857687458938924) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13960290440) (lf 137997836353544) (lf 13960290440) (lf 13960290440)) (node (lf 7315742821) (lf 1044909887320539144) (lf 7315742821) (lf 7315742821)) (lf 3539321)) (node (node (lf 125355869642884) (lf 15435874356) (lf 125355869642884) (lf 125355869642884)) (node (lf 123709085573321) (lf 134700241305622) (lf 123709085573321) (lf 123709085573321)) (node (lf 1153058410180968632) (lf 828753600833699860) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 13422362631)))) (node (node (node (node (lf 155659) (lf 15033491552) (lf 155659) (lf 155659)) (node (lf 57727649128457) (lf 954865384040333370) (lf 57727649128457) (lf 57727649128457)) (node (lf 1728659) (lf 134701314785312) (lf 1728659) (lf 1728659)) (node (lf 2007277) (lf 936830092259754004) (lf 2007277) (lf 2007277))) (node (node (lf 81000834017446539126980612) (lf 1026904285038542872) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1532083) (lf 954875278302806092) (lf 1532083) (lf 1532083)) (node (lf 15101305037) (lf 16845832262) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 792723698934480932) (lf 3211559) (lf 3211559))) (node (node (lf 14295408787) (lf 15033172008) (lf 14295408787) (lf 14295408787)) (node (lf 5033730115) (lf 126458467762266) (lf 5033730115) (lf 5033730115)) (node (lf 1099008066820260004) (lf 6124994647185017716744) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3391835) (lf 114361557975108) (lf 3391835) (lf 3391835))) (node (node (lf 6375612447) (lf 136350985551916) (lf 6375612447) (lf 6375612447)) (node (lf 59928820162635) (lf 1130531058946473992) (lf 59928820162635) (lf 59928820162635)) (node (lf 131407076245678) (lf 8191020978444014092300) (lf 131407076245678) (lf 131407076245678)) (lf 83565568262155))) (node (node (node (lf 1597603) (lf 774702702281457688) (lf 1597603) (lf 1597603)) (node (lf 1351139264859242508) (lf 116561118134336) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 102762974726248130400518164) (lf 1130494776941264932) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3227907) (lf 747680007421476886) (lf 3227907) (lf 3227907))) (node (node (lf 1187975) (lf 1008900880973791272) (lf 1187975) (lf 1187975)) (node (lf 12819161239) (lf 1026932872340865100) (lf 12819161239) (lf 12819161239)) (node (lf 123710025195679) (lf 1103509464806129726) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391797) (lf 90164651655204) (lf 3391797) (lf 3391797))) (node (node (lf 1237139) (lf 954857684640104492) (lf 1237139) (lf 1237139)) (node (lf 98531217785703672605851654) (lf 123153758896224) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 8560027915313891016712) (lf 1908841) (lf 1908841)) (node (lf 3424613) (lf 936853181466984510) (lf 3424613) (lf 3424613))) (node (node (lf 10625756950164884619280) (lf 1008918473160097844) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1062970472097464460) (lf 137998105100300) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056437) (lf 101164465717260) (lf 2056437) (lf 2056437)) (lf 123154362794024))) (node (node (node (lf 11074117765) (lf 864774698452910104) (lf 11074117765) (lf 11074117765)) (node (lf 4228243495) (lf 12885934144) (lf 4228243495) (lf 4228243495)) (node (lf 66526426865689) (lf 1130534359360454692) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244301) (lf 8560145018799807512602) (lf 3244301) (lf 3244301))) (node (node (lf 2214731785) (lf 1008908577555300392) (lf 2214731785) (lf 2214731785)) (node (lf 105015911276699) (lf 119860995244116) (lf 105015911276699) (lf 105015911276699)) (node (lf 141302345490641) (lf 138004682096710) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473729) (lf 1044936279760633894) (lf 3473729) (lf 3473729))) (node (node (lf 84122774184073) (lf 7822338316140471222316) (lf 84122774184073) (lf 84122774184073)) (node (lf 57729796874309) (lf 16643981418) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899593) (lf 101164197281800) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309935) (lf 114355115524166) (lf 3309935) (lf 3309935))) (node (node (lf 1859747) (lf 119853881704500) (lf 1859747) (lf 1859747)) (node (lf 14966972619) (lf 137998641971220) (lf 14966972619) (lf 14966972619)) (node (lf 2007269) (lf 738671705165398036) (lf 2007269) (lf 2007269)) (lf 105557411659787))) (node (node (node (lf 79791760605864921497911300) (lf 954846691000483864) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 91880723694654925561987088) (lf 1008916274808094792) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9224371956933029675210) (lf 1130534359494672422) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293463) (lf 104459510726688) (lf 3293463) (lf 3293463))) (node (node (lf 1812127763) (lf 13690830888) (lf 1812127763) (lf 1812127763)) (node (lf 12819325087) (lf 14227947604) (lf 12819325087) (lf 12819325087)) (node (lf 15369789603) (lf 630578719186059272) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 855780690921766960) (lf 3195211) (lf 3195211))) (node (node (lf 12550627475) (lf 9150566939844758159404) (lf 12550627475) (lf 12550627475)) (node (lf 1663051) (lf 1130494775062216712) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 1044909887320686600) (lf 7315693613) (lf 7315693613)) (lf 3391869)) (node (node (lf 88859811084653856798556166) (lf 136347495776308) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 123709085524113) (lf 137998776336406) (lf 123709085524113) (lf 123709085524113)) (node (lf 1040507) (lf 7674638249566820237332) (lf 1040507) (lf 1040507)) (lf 112157300195335)))) (node (node (node (node (lf 548883) (lf 15301640203) (lf 548883) (lf 548883)) (node (lf 11745468579) (lf 8412724206189379584058) (lf 11745468579) (lf 11745468579)) (node (lf 48933972369477) (lf 16443179040) (lf 48933972369477) (lf 48933972369477)) (node (lf 69826438225983) (lf 1071938082557329428) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 13758472325) (lf 1035911485635477528) (lf 13758472325) (lf 13758472325)) (node (lf 12550824083) (lf 8265123241897275113548) (lf 12550824083) (lf 12550824083)) (node (lf 1810637) (lf 16443179096) (lf 1810637) (lf 1810637)) (node (lf 3326247) (lf 8560081973902582349860) (lf 3326247) (lf 3326247))) (node (node (lf 14295408773) (lf 15301640232) (lf 14295408773) (lf 14295408773)) (node (lf 124258908455107) (lf 1117012562409242714) (lf 124258908455107) (lf 124258908455107)) (node (lf 61029942616103) (lf 675614716802023432) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539291) (lf 114361557975110) (lf 3539291) (lf 3539291))) (node (node (lf 4228112407) (lf 1026926274868150324) (lf 4228112407) (lf 4228112407)) (node (lf 44535388872717) (lf 1103463281961631756) (lf 44535388872717) (lf 44535388872717)) (node (lf 958547) (lf 7453178237092054122508) (lf 958547) (lf 958547)) (lf 954846692946640920))) (node (node (node (lf 1409359877) (lf 774702705905336344) (lf 1409359877) (lf 1409359877)) (node (lf 15906250925) (lf 119859653066816) (lf 15906250925) (lf 15906250925)) (node (lf 1098999269653364884) (lf 134702523777060) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3416479) (lf 855766398478565398) (lf 3416479) (lf 3416479))) (node (node (lf 1302663) (lf 1116987273641295912) (lf 1302663) (lf 1302663)) (node (lf 104465954029718) (lf 126457528238156) (lf 104465954029718) (lf 104465954029718)) (node (lf 14967070879) (lf 16844898372) (lf 14967070879) (lf 14967070879)) (node (lf 3522869) (lf 1044925280483475492) (lf 3522869) (lf 3522869))) (node (node (lf 13745439023113) (lf 11543150636) (lf 13745439023113) (lf 13745439023113)) (node (lf 1646665) (lf 126459138850916) (lf 1646665) (lf 1646665)) (node (lf 66527500755017) (lf 747672309497905160) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359079) (lf 8560226103384309628990) (lf 3359079) (lf 3359079))) (node (node (lf 2617548835) (lf 1117004865827602484) (lf 2617548835) (lf 2617548835)) (node (lf 5436465223) (lf 1130485979774369812) (lf 5436465223) (lf 5436465223)) (node (lf 2056419) (lf 76971720081420) (lf 2056419) (lf 2056419)) (lf 136348502523944))) (node (node (node (lf 73735) (lf 900803495471939608) (lf 73735) (lf 73735)) (node (lf 11879702695) (lf 9150503904843137646664) (lf 11879702695) (lf 11879702695)) (node (lf 66526426767385) (lf 138001058676774) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244303) (lf 90164517175328) (lf 3244303) (lf 3244303))) (node (node (lf 5436088337) (lf 981890277923356712) (lf 5436088337) (lf 5436088337)) (node (lf 1564735) (lf 8486511196778003169364) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 1071967769841221706) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178821) (lf 91264163282982) (lf 3178821) (lf 3178821))) (node (node (lf 828746454143238280) (lf 112161729380396) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 57729259970569) (lf 137999045009434) (lf 57729259970569) (lf 57729259970569)) (node (lf 136355080077512) (lf 74771488866312) (lf 136355080077512) (lf 136355080077512)) (node (lf 3424627) (lf 999913472794493008) (lf 3424627) (lf 3424627))) (node (node (lf 55528894308389) (lf 1026943867054456884) (lf 55528894308389) (lf 55528894308389)) (node (lf 53331750395977) (lf 1130531059751780372) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800679) (lf 81369766297620) (lf 8523800679) (lf 8523800679)) (lf 864793387331960843))) (node (node (node (lf 110511187435657) (lf 8265123213309972791320) (lf 110511187435657) (lf 110511187435657)) (node (lf 106114751783085) (lf 8486529204579442917448) (lf 106114751783085) (lf 106114751783085)) (node (lf 1810525) (lf 134701986119728) (lf 1810525) (lf 1810525)) (node (lf 3490073) (lf 130849266237472) (lf 3490073) (lf 3490073))) (node (node (lf 10403111059) (lf 1035944469373550632) (lf 10403111059) (lf 10403111059)) (node (lf 175926223028272) (lf 14228111444) (lf 175926223028272) (lf 175926223028272)) (node (lf 59930430971973) (lf 5534689829625983565832) (lf 59930430971973) (lf 59930430971973)) (node (lf 3178833) (lf 96762929381424) (lf 3178833) (lf 3178833))) (node (node (lf 10403094669) (lf 123156845821996) (lf 10403094669) (lf 10403094669)) (node (lf 113813212455107) (lf 138001058430984) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906480301) (lf 5682263784414951669772) (lf 15906480301) (lf 15906480301)) (lf 3506557)) (node (node (lf 15503515811) (lf 136347898544180) (lf 15503515811) (lf 15503515811)) (node (lf 1008921229322190992) (lf 1130494776270176282) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056411) (lf 855765297758978068) (lf 2056411) (lf 2056411)) (lf 112158642372619)))) (node (node (node (node (lf 1204357) (lf 868363) (lf 1204357) (lf 1204357)) (node (lf 102266259734690) (lf 126456320278586) (lf 102266259734690) (lf 102266259734690)) (node (lf 51133264076869) (lf 16844898336) (lf 51133264076869) (lf 51133264076869)) (node (lf 14093884496544365527102) (lf 82469277925398) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 253969) (lf 136349643374616) (lf 253969) (lf 253969)) (node (lf 11363716796102272647188) (lf 9150566957436944203852) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 69825498701855) (lf 138004682702958) (lf 69825498701855) (lf 69825498701855)) (node (lf 3391789) (lf 936849888569327652) (lf 3391789) (lf 3391789))) (node (node (lf 10256524826167014998022) (lf 15435874344) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 46734412161093) (lf 1117012562812010586) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798886) (lf 74771354353672) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375457) (lf 1044949475108126800) (lf 3375457) (lf 3375457))) (node (node (lf 12819095707) (lf 954873077803057204) (lf 12819095707) (lf 12819095707)) (node (lf 100344827939107644646129676) (lf 137998104789004) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 974899) (lf 909804095509102604) (lf 974899) (lf 974899)) (lf 1035911486239457304))) (node (node (node (lf 2483134469) (lf 1008889885857579032) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577765) (lf 123158187999296) (lf 130304007577765) (lf 130304007577765)) (node (lf 1720470) (lf 137999715696676) (lf 1720470) (lf 1720470)) (node (lf 3178761) (lf 1044917583901917206) (lf 3178761) (lf 3178761))) (node (node (lf 1695903) (lf 119852807651368) (lf 1695903) (lf 1695903)) (node (lf 16711622809) (lf 1117004865827848268) (lf 16711622809) (lf 16711622809)) (node (lf 53332690018337) (lf 134706147213380) (lf 53332690018337) (lf 53332690018337)) (node (lf 3506491) (lf 8560081975002093977638) (lf 3506491) (lf 3506491))) (node (node (lf 48929945346057) (lf 7822257251347178405932) (lf 48929945346057) (lf 48929945346057)) (node (lf 40136939708425) (lf 136354743648356) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500738601) (lf 8781397851398063046664) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309929) (lf 122052099489860) (lf 3309929) (lf 3309929))) (node (node (lf 11208532131) (lf 1026937269984591924) (lf 11208532131) (lf 11208532131)) (node (lf 6375989323) (lf 1130494775867523092) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 8191264172823892541452) (lf 1859763) (lf 1859763)) (lf 837764092583575563))) (node (node (node (lf 1122439) (lf 8265060162915189489688) (lf 1122439) (lf 1122439)) (node (lf 1564847) (lf 954873079279550536) (lf 1564847) (lf 1564847)) (node (lf 104576584825608357357961290) (lf 137999849914406) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178773) (lf 101166210138144) (lf 3178773) (lf 3178773))) (node (node (lf 14026940557) (lf 954873077803057192) (lf 14026940557) (lf 14026940557)) (node (lf 69823216705567) (lf 1008922873220038740) (lf 69823216705567) (lf 69823216705567)) (node (lf 6913040483) (lf 1103509466014089296) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 936839987864404006) (lf 3162439) (lf 3162439))) (node (node (lf 101165338640520) (lf 8265096202707324796972) (lf 101165338640520) (lf 101165338640520)) (node (lf 57730333745161) (lf 1130485978969063432) (lf 57730333745161) (lf 57730333745161)) (node (lf 13355992209000642732106) (lf 1044909887320522760) (lf 13355992209000642732106) (lf 13355992209000642732106)) (lf 3424633)) (node (node (lf 94569074278532) (lf 125351439925300) (lf 94569074278532) (lf 94569074278532)) (node (lf 12396576851988690042896) (lf 1103473178237517846) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1693419988264583256) (lf 738671707312914452) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 12885426187))) (node (node (node (lf 900803497552822404) (lf 9150566928849641881624) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318457409680) (lf 1035937873914544200) (lf 97318457409680) (lf 97318457409680)) (node (lf 6510321749) (lf 1130517867491098672) (lf 6510321749) (lf 6510321749)) (node (lf 3244315) (lf 114355115524128) (lf 3244315) (lf 3244315))) (node (node (lf 7748434236364146507923) (lf 1008926169741606952) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 141300197695665) (lf 1008926170412744794) (lf 141300197695665) (lf 141300197695665)) (node (lf 107598678058756990325784612) (lf 6493920521460625080328) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3391829) (lf 936845485422542896) (lf 3391829) (lf 3391829))) (node (node (lf 14765211796) (lf 125355869110316) (lf 14765211796) (lf 14765211796)) (node (lf 981897982156300482) (lf 134699301781512) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 69826438324303) (lf 6493920523659648335884) (lf 69826438324303) (lf 69826438324303)) (lf 3408255)) (node (node (lf 22542605918217) (lf 8486421110491804434490) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107603027) (lf 137999044608026) (lf 6107603027) (lf 6107603027)) (node (lf 893021) (lf 8781505944386189901844) (lf 893021) (lf 893021)) (lf 14227767307))))) (node (node (node (node (node (lf 155653) (lf 14630469643) (lf 155653) (lf 155653)) (node (lf 26940786647049) (lf 8412670162993851039802) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295916691) (lf 1130525562596212762) (lf 14295916691) (lf 14295916691)) (node (lf 2105589) (lf 936830091722801172) (lf 2105589) (lf 2105589))) (node (node (lf 1155085) (lf 123155503644696) (lf 1155085) (lf 1155085)) (node (lf 3557187603) (lf 8043735291414593568844) (lf 3557187603) (lf 3557187603)) (node (lf 14832853197) (lf 1130534360165761072) (lf 14832853197) (lf 14832853197)) (node (lf 3277089) (lf 8560036937906308562980) (lf 3277089) (lf 3277089))) (node (node (lf 46732801122309) (lf 119855223881768) (lf 46732801122309) (lf 46732801122309)) (node (lf 140750441873584) (lf 1026940568922259546) (lf 140750441873584) (lf 140750441873584)) (node (lf 1099008067021611234) (lf 8559955857719852957704) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3178841) (lf 936853188446388286) (lf 3178841) (lf 3178841))) (node (node (lf 2214846491) (lf 11543593004) (lf 2214846491) (lf 2214846491)) (node (lf 119860593516738) (lf 137997836812296) (lf 119860593516738) (lf 119860593516738)) (node (lf 16040902830) (lf 7453151215494289850380) (lf 16040902830) (lf 16040902830)) (lf 9060024331))) (node (node (node (lf 1597575) (lf 1032203) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 109964048269376) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400632852) (lf 134705744511008) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3162371) (lf 6494001593950499291158) (lf 3162371) (lf 3162371))) (node (node (lf 647199) (lf 918828887084204072) (lf 647199) (lf 647199)) (node (lf 12819308695) (lf 123158993305676) (lf 12819308695) (lf 12819308695)) (node (lf 12913288357382577569822) (lf 134702925807678) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244337) (lf 7674701308757696561188) (lf 3244337) (lf 3244337))) (node (node (lf 10671562903) (lf 1032232) (lf 10671562903) (lf 10671562903)) (node (lf 97926090784102505085681668) (lf 1035951068054077536) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 127558852821158) (lf 738665110243147784) (lf 127558852821158) (lf 127558852821158)) (node (lf 3539297) (lf 936853181466968126) (lf 3539297) (lf 3539297))) (node (node (lf 35736342700049) (lf 109959619084340) (lf 35736342700049) (lf 35736342700049)) (node (lf 130306155323533) (lf 134702523580428) (lf 130306155323533) (lf 130306155323533)) (node (lf 811059) (lf 7010555458514021908492) (lf 811059) (lf 811059)) (lf 83571944439832))) (node (node (node (lf 10000343173) (lf 837753100688637976) (lf 10000343173) (lf 10000343173)) (node (lf 3288719399) (lf 12885770304) (lf 3288719399) (lf 3288719399)) (node (lf 53332287332377) (lf 134701180977188) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326217) (lf 828753601236353050) (lf 3326217) (lf 3326217))) (node (node (lf 2214731789) (lf 918836583665713192) (lf 2214731789) (lf 2214731789)) (node (lf 11585104751532957909018) (lf 8265123246295321624660) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12986944728738600452128) (lf 16845045830) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3375425) (lf 936849888703545382) (lf 3375425) (lf 3375425))) (node (node (lf 10330573015638421454868) (lf 900814490588217388) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 48933166964745) (lf 136354877866086) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835916005) (lf 101164197117960) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506539) (lf 122052099637316) (lf 3506539) (lf 3506539))) (node (node (lf 12013854883) (lf 1008926169741606964) (lf 12013854883) (lf 12013854883)) (node (lf 14027448523) (lf 1103486372243030036) (lf 14027448523) (lf 14027448523)) (node (lf 958549) (lf 6493929535256949604372) (lf 958549) (lf 958549)) (lf 11543830572))) (node (node (node (lf 40134926082057) (lf 8265096191712208519192) (lf 40134926082057) (lf 40134926082057)) (node (lf 1450033) (lf 119860189937736) (lf 1450033) (lf 1450033)) (node (lf 122610245066907) (lf 134701315194918) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211543) (lf 12348751904) (lf 3211543) (lf 3211543))) (node (node (lf 1543675923) (lf 1008918473160097832) (lf 1543675923) (lf 1543675923)) (node (lf 12953575599) (lf 1035944469642133588) (lf 12953575599) (lf 12953575599)) (node (lf 6913024035) (lf 1130534363252768862) (lf 6913024035) (lf 6913024035)) (node (lf 3342663) (lf 101166881636400) (lf 3342663) (lf 3342663))) (node (node (lf 85232590957989897410068490) (lf 8412697176895033917484) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 127557309112456) (lf 1103472077786349576) (lf 127557309112456) (lf 127557309112456)) (node (lf 7315742797) (lf 7674755336560062316552) (lf 7315742797) (lf 7315742797)) (lf 3187075)) (node (node (lf 1368103) (lf 1117019159478976564) (lf 1368103) (lf 1368103)) (node (lf 123709085556937) (lf 137998776188950) (lf 123709085556937) (lf 123709085556937)) (node (lf 140754200461496) (lf 7010510426915794632724) (lf 140754200461496) (lf 140754200461496)) (lf 13422878792)))) (node (node (node (node (lf 286731) (lf 15033171979) (lf 286731) (lf 286731)) (node (lf 10920940892388331929636) (lf 8265123232001670463546) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14698569923) (lf 137999849668640) (lf 14698569923) (lf 14698569923)) (node (lf 2007261) (lf 8560226080294565445652) (lf 2007261) (lf 2007261))) (node (node (lf 11611021453) (lf 125354526933016) (lf 11611021453) (lf 11611021453)) (node (lf 1466531) (lf 116561923440716) (lf 1466531) (lf 1466531)) (node (lf 1843421) (lf 138002266783818) (lf 1843421) (lf 1843421)) (node (lf 3227943) (lf 792723699068698660) (lf 3227943) (lf 3227943))) (node (node (lf 10268876933) (lf 123153758814248) (lf 10268876933) (lf 10268876933)) (node (lf 5033746499) (lf 9150621008329054142554) (lf 5033746499) (lf 5033746499)) (node (lf 1099008067021611172) (lf 6493929528659879837704) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3440987) (lf 12348751940) (lf 3440987) (lf 3440987))) (node (node (lf 2080595991) (lf 11543756844) (lf 2080595991) (lf 2080595991)) (node (lf 44535388921869) (lf 1103512759717183496) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407076245678) (lf 8559955859918876213260) (lf 131407076245678) (lf 131407076245678)) (lf 774702701744422923))) (node (node (node (lf 873787397950718084) (lf 7084324427007554584600) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11068532859376786243596) (lf 8265123235300205346880) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 134155184283858) (lf 1103478676735262756) (lf 134155184283858) (lf 134155184283858)) (node (lf 3252619) (lf 792716003695263766) (lf 3252619) (lf 3252619))) (node (node (lf 1302673) (lf 1026915279751708712) (lf 1302673) (lf 1302673)) (node (lf 104465954128038) (lf 125358016593996) (lf 104465954128038) (lf 104465954128038)) (node (lf 15101321423) (lf 1130531062570352702) (lf 15101321423) (lf 15101321423)) (node (lf 3424565) (lf 90165859614756) (lf 3424565) (lf 3424565))) (node (node (lf 1302679) (lf 981879282806980652) (lf 1302679) (lf 1302679)) (node (lf 12027736542807803314182) (lf 136354475212896) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66527500755045) (lf 8781388844198808289288) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457381) (lf 104459510792254) (lf 3457381) (lf 3457381))) (node (node (lf 10625756967207516225552) (lf 1026932871938015284) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1062970472298815628) (lf 1130514566540247052) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 2007267) (lf 7453340366678639755276) (lf 2007267) (lf 2007267)) (lf 126450682626059))) (node (node (node (lf 11074183301) (lf 105563317338136) (lf 11074183301) (lf 11074183301)) (node (lf 7449468967) (lf 7822338331533634011208) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769417) (lf 1103478676869480486) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326221) (lf 7674755346455666966554) (lf 3326221) (lf 3326221))) (node (node (lf 3288473609) (lf 1035930175722176552) (lf 3288473609) (lf 3288473609)) (node (lf 12819325083) (lf 9150566961834990714964) (lf 12819325083) (lf 12819325083)) (node (lf 1153045214564942032) (lf 1130517869235929162) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506497) (lf 1071957877524906022) (lf 3506497) (lf 3506497))) (node (node (lf 101715094462613) (lf 8265060173910305767468) (lf 101715094462613) (lf 101715094462613)) (node (lf 44535120437257) (lf 1032298) (lf 44535120437257) (lf 44535120437257)) (node (lf 136355080093924) (lf 1044936277747367944) (lf 136355080093924) (lf 136355080093924)) (node (lf 3482023) (lf 1044949469739221062) (lf 3482023) (lf 3482023))) (node (node (lf 1351717) (lf 14630469684) (lf 1351717) (lf 1351717)) (node (lf 16040714443) (lf 1130514567077117972) (lf 16040714443) (lf 16040714443)) (node (lf 2007253) (lf 855765297221861396) (lf 2007253) (lf 2007253)) (lf 1105972))) (node (node (node (lf 79791760605869320014209030) (lf 116558433779736) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11215841098488869093392) (lf 123158724870216) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9224371956933029675162) (lf 134702523875376) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326231) (lf 4698177568) (lf 3326231) (lf 3326231))) (node (node (lf 10134659219) (lf 981901273039798312) (lf 10134659219) (lf 10134659219)) (node (lf 864796144299262110) (lf 1117009263874359380) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15504007363) (lf 7453115184498247565320) (lf 15504007363) (lf 15504007363)) (node (lf 3391821) (lf 7674701315354766327856) (lf 3391821) (lf 3391821))) (node (node (lf 14698111123) (lf 981879285223211052) (lf 14698111123) (lf 14698111123)) (node (lf 58829979623499) (lf 1103478674856214536) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315497005) (lf 1071931485487562760) (lf 7315497005) (lf 7315497005)) (lf 3416479)) (node (node (lf 10847144904496058220550) (lf 8456585268) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1008921229322191048) (lf 1130525562327777302) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1007723) (lf 855785094202769428) (lf 1007723) (lf 1007723)) (lf 112157300195339)))) (node (node (node (node (lf 548899) (lf 15436144742) (lf 548899) (lf 548899)) (node (lf 12550791341) (lf 1008908578226700346) (lf 12550791341) (lf 12550791341)) (node (lf 48933972369429) (lf 16845832224) (lf 48933972369429) (lf 48933972369429)) (node (lf 14093884496544902529118) (lf 8781695095570539806740) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 112711552835717) (lf 10201415704) (lf 112711552835717) (lf 112711552835717)) (node (lf 1387172460461703204) (lf 8412697194487219961932) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1826911) (lf 138003608961118) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 8781442902787499622436) (lf 3408169) (lf 3408169))) (node (node (lf 954846693886673028) (lf 1117018059967332392) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 42336097181763) (lf 119855224012890) (lf 42336097181763) (lf 42336097181763)) (node (lf 57731273252903) (lf 738665108095631368) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162463) (lf 12348751942) (lf 3162463) (lf 3162463))) (node (node (lf 6375596055) (lf 105560230330420) (lf 6375596055) (lf 6375596055)) (node (lf 51132458639373) (lf 666609718919331852) (lf 51132458639373) (lf 51132458639373)) (node (lf 1007735) (lf 8191048000041778364428) (lf 1007735) (lf 1007735)) (lf 954846689523597323))) (node (node (node (lf 2483101701) (lf 94568200896536) (lf 2483101701) (lf 2483101701)) (node (lf 11611185293) (lf 9150566950839874437184) (lf 11611185293) (lf 11611185293)) (node (lf 134155184283796) (lf 138001058660388) (lf 134155184283796) (lf 134155184283796)) (node (lf 3449251) (lf 8560145016600784257046) (lf 3449251) (lf 3449251))) (node (node (lf 1433735) (lf 94566456066088) (lf 1433735) (lf 1433735)) (node (lf 104465551376534) (lf 9150621000632472748108) (lf 104465551376534) (lf 104465551376534)) (node (lf 1008928926708908190) (lf 16442392644) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359035) (lf 8781695104366632828964) (lf 3359035) (lf 3359035))) (node (node (lf 48929945346069) (lf 1116987273641361452) (lf 48929945346069) (lf 48929945346069)) (node (lf 44535120453701) (lf 15301689444) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500754985) (lf 747672309632122888) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408231) (lf 1044939574134636606) (lf 3408231) (lf 3408231))) (node (node (lf 3422855203) (lf 112158642372660) (lf 3422855203) (lf 3422855203)) (node (lf 6376005711) (lf 1130488178797658132) (lf 6376005711) (lf 6376005711)) (node (lf 2056403) (lf 909804095509413900) (lf 2056403) (lf 2056403)) (lf 9060728872))) (node (node (node (lf 188423) (lf 109961363914776) (lf 188423) (lf 188423)) (node (lf 12819243183) (lf 8043735289215570313288) (lf 12819243183) (lf 12819243183)) (node (lf 12691792317210304249880) (lf 1103486373450989606) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3260687) (lf 90164651393056) (lf 3260687) (lf 3260687))) (node (node (lf 5436219409) (lf 1026926274868150312) (lf 5436219409) (lf 5436219409)) (node (lf 69823350956091) (lf 1008922871877861460) (lf 69823350956091) (lf 69823350956091)) (node (lf 140752589668560) (lf 1130534361910591562) (lf 140752589668560) (lf 140752589668560)) (node (lf 3195205) (lf 936839987327451174) (lf 3195205) (lf 3195205))) (node (node (lf 84122707067016) (lf 9150503889449974857772) (lf 84122707067016) (lf 84122707067016)) (node (lf 57730333810761) (lf 1130480481410842632) (lf 57730333810761) (lf 57730333810761)) (node (lf 61030211084363) (lf 909801896486141960) (lf 61030211084363) (lf 61030211084363)) (node (lf 3252619) (lf 1044949469739286608) (lf 3252619) (lf 3252619))) (node (node (lf 55528894341157) (lf 15033172020) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388905489) (lf 1130488178931875862) (lf 44535388905489) (lf 44535388905489)) (node (lf 2039929) (lf 6125057704176870785044) (lf 2039929) (lf 2039929)) (lf 12482723851))) (node (node (node (lf 684626317392527492) (lf 8412697165899917639704) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 106114751766673) (lf 125357748158536) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510321755) (lf 134701986136112) (lf 6510321755) (lf 6510321755)) (node (lf 3522841) (lf 111055641034784) (lf 3522841) (lf 3522841))) (node (node (lf 12013723795) (lf 14227767336) (lf 12013723795) (lf 12013723795)) (node (lf 175926223028256) (lf 1117009264277127252) (lf 175926223028256) (lf 175926223028256)) (node (lf 57731139018789) (lf 666607513789169672) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244369) (lf 936845484885590064) (lf 3244369) (lf 3244369))) (node (node (lf 14832328853) (lf 1008900882987483180) (lf 14832328853) (lf 14832328853)) (node (lf 120410416455883) (lf 1103486371437723656) (lf 120410416455883) (lf 120410416455883)) (node (lf 130307430383788) (lf 666609712812425228) (lf 130307430383788) (lf 130307430383788)) (lf 3539325)) (node (node (lf 15503581351) (lf 105565599039546) (lf 15503581351) (lf 15503581351)) (node (lf 1008921229322158224) (lf 1130500273828397082) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056379) (lf 7674701299961603538964) (lf 2056379) (lf 2056379)) (lf 981901273039798283)))) (node (node (node (node (lf 1335429) (lf 8456585227) (lf 1335429) (lf 1335429)) (node (lf 11678351522) (lf 12483117114) (lf 11678351522) (lf 11678351522)) (node (lf 51133264076821) (lf 138002265882656) (lf 51133264076821) (lf 51133264076821)) (node (lf 17249018081) (lf 6493992586751244533782) (lf 17249018081) (lf 17249018081))) (node (node (lf 385041) (lf 10201579544) (lf 385041) (lf 385041)) (node (lf 1387172460461588500) (lf 981896877409255500) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 69825364451407) (lf 134702925660222) (lf 69825364451407) (lf 69825364451407)) (node (lf 3457325) (lf 101166076330020) (lf 3457325) (lf 3457325))) (node (node (lf 1252017190694215686) (lf 126452293746728) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 55530505183301) (lf 125359358771296) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608643239) (lf 74772696530952) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408225) (lf 1071971072872398928) (lf 3408225) (lf 3408225))) (node (node (lf 14966579355) (lf 981894675969933364) (lf 14966579355) (lf 14966579355)) (node (lf 100344827939109294114897932) (lf 1130493675819008012) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1007715) (lf 6493992581253686394892) (lf 1007715) (lf 1007715)) (lf 83569997447179))) (node (node (node (lf 4630618117) (lf 83569997676568) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577741) (lf 1026926275271098432) (lf 130304007577741) (lf 130304007577741)) (node (lf 1818774) (lf 134701180829732) (lf 1818774) (lf 1818774)) (node (lf 3211529) (lf 936831191234428950) (lf 3211529) (lf 3211529))) (node (node (lf 1695919) (lf 123151745187880) (lf 1695919) (lf 1695919)) (node (lf 136902151184537) (lf 112158642618444) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332689952801) (lf 138004682096708) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522875) (lf 855785095410728998) (lf 3522875) (lf 3522875))) (node (node (lf 18143619751945) (lf 102266124582956) (lf 18143619751945) (lf 18143619751945)) (node (lf 48933703852103) (lf 15301853284) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731139051561) (lf 828759097586614280) (lf 57731139051561) (lf 57731139051561)) (node (lf 3359083) (lf 127550328717380) (lf 3359083) (lf 3359083))) (node (node (lf 1351843) (lf 116555346772020) (lf 1351843) (lf 1351843)) (node (lf 7449731147) (lf 1103478675661520916) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 8781559983183671934988) (lf 1728691) (lf 1728691)) (lf 864785690750451723))) (node (node (node (lf 1237127) (lf 8412634115505134338072) (lf 1237127) (lf 1237127)) (node (lf 1958063) (lf 116561655005256) (lf 1958063) (lf 1958063)) (node (lf 104576584825608357357961242) (lf 134701315047462) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195157) (lf 91264163037216) (lf 3195157) (lf 3195157))) (node (node (lf 11879456905) (lf 1026930672914726952) (lf 11879456905) (lf 11879456905)) (node (lf 11732417495893935505438) (lf 1026937270387376212) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 7181475939) (lf 1130534362313244752) (lf 7181475939) (lf 7181475939)) (node (lf 3211591) (lf 999890383050309670) (lf 3211591) (lf 3211591))) (node (node (lf 1269787) (lf 8412670155297269645356) (lf 1269787) (lf 1269787)) (node (lf 99135754527527676485861384) (lf 1103466580228128776) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13355992207901063921738) (lf 1071931485487398920) (lf 13355992207901063921738) (lf 13355992207901063921738)) (lf 3449251)) (node (node (lf 125355869642914) (lf 15301640244) (lf 125355869642914) (lf 125355869642914)) (node (lf 12396644407632502259728) (lf 1130494776001740822) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1693419988130267224) (lf 738671707447132180) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 105561572507659))) (node (node (node (lf 900803498022609030) (lf 981868290106933272) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 105564995960976) (lf 13422641224) (lf 105564995960976) (lf 105564995960976)) (node (lf 6510321741) (lf 134701986283568) (lf 6510321741) (lf 6510321741)) (node (lf 3293467) (lf 6494001601647080685604) (lf 3293467) (lf 3293467))) (node (node (lf 1220629) (lf 1026940568519524392) (lf 1220629) (lf 1220629)) (node (lf 106115624272048) (lf 123159932829786) (lf 106115624272048) (lf 106115624272048)) (node (lf 107598678076771388835266596) (lf 666607516205088776) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424597) (lf 999895880608448560) (lf 3424597) (lf 3424597))) (node (node (lf 14765211788) (lf 9150611975841031946284) (lf 14765211788) (lf 14765211788)) (node (lf 981897982156300482) (lf 137997836664840) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 69826438324271) (lf 828743704692031500) (lf 69826438324271) (lf 69826438324271)) (lf 3441023)) (node (node (lf 57727112241189) (lf 918836585679126586) (lf 57727112241189) (lf 57727112241189)) (node (lf 5704933395) (lf 137999044624410) (lf 5704933395) (lf 5704933395)) (node (lf 1711434936395595868) (lf 81368558632980) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 116556688949259))))) (node (node (node (node (node (lf 286725) (lf 119855223881739) (lf 286725) (lf 286725)) (node (lf 57727649128485) (lf 954865382698156090) (lf 57727649128485) (lf 57727649128485)) (node (lf 1794259) (lf 1130534358689366042) (lf 1794259) (lf 1794259)) (node (lf 2105581) (lf 81369766608916) (lf 2105581) (lf 2105581))) (node (node (lf 9887652990688889487364) (lf 9150593950447406153752) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3959840803) (lf 8265096220299510841420) (lf 3959840803) (lf 3959840803)) (node (lf 1810651) (lf 16443179076) (lf 1810651) (lf 1810651)) (node (lf 3326241) (lf 8781397866791225835556) (lf 3326241) (lf 3326241))) (node (node (lf 10182981044251920580612) (lf 1026943867054456872) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1597507) (lf 125358956118106) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229092) (lf 675614713043927048) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227993) (lf 104465953390654) (lf 3227993) (lf 3227993))) (node (node (lf 2214846487) (lf 1116987273641803820) (lf 2214846487) (lf 2214846487)) (node (lf 1679437) (lf 1130525561388253192) (lf 1679437) (lf 1679437)) (node (lf 131407076245678) (lf 7674512144379207122956) (lf 131407076245678) (lf 131407076245678)) (lf 112159246352395))) (node (node (node (lf 1335443) (lf 1008889885857480728) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 8412634137495366893632) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974708232082422267924) (lf 138004682096672) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3187075) (lf 828753600967917590) (lf 3187075) (lf 3187075))) (node (node (lf 647215) (lf 954857684640038952) (lf 647215) (lf 647215)) (node (lf 12416508055) (lf 9150593979034708475980) (lf 12416508055) (lf 12416508055)) (node (lf 15101321435) (lf 138001460691006) (lf 15101321435) (lf 15101321435)) (node (lf 3309873) (lf 855774095059959844) (lf 3309873) (lf 3309873))) (node (node (lf 10671562903) (lf 864785690750517292) (lf 10671562903) (lf 10671562903)) (node (lf 97926681115941660810297348) (lf 15033253984) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130857454854310) (lf 7674584199774221926408) (lf 130857454854310) (lf 130857454854310)) (node (lf 3375461) (lf 104459510775870) (lf 3375461) (lf 3375461))) (node (node (lf 53330676293657) (lf 954875276826345524) (lf 53330676293657) (lf 53330676293657)) (node (lf 1062970472298815690) (lf 138001058463756) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 679987) (lf 855785093665898508) (lf 679987) (lf 679987)) (lf 105557411561483))) (node (node (node (lf 11074084997) (lf 102264782405656) (lf 11074084997) (lf 11074084997)) (node (lf 4228259887) (lf 1116998268758081600) (lf 4228259887) (lf 4228259887)) (node (lf 66526426865737) (lf 1130525563267301412) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178765) (lf 101165405241370) (lf 3178765) (lf 3178765))) (node (node (lf 3288473613) (lf 954865381221548072) (lf 3288473613) (lf 3288473613)) (node (lf 1414197357364863002) (lf 8412697198885266473044) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 12986944727638820388896) (lf 138003608223814) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3408193) (lf 101166210547750) (lf 3408193) (lf 3408193))) (node (node (lf 10330573011789929414664) (lf 109962706092076) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 57729259986953) (lf 15436071014) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608659657) (lf 101164197134344) (lf 128108608659657) (lf 128108608659657)) (node (lf 3244399) (lf 127550328864836) (lf 3244399) (lf 3244399))) (node (node (lf 15235080355) (lf 1026940568519524404) (lf 15235080355) (lf 15235080355)) (node (lf 14966989007) (lf 1130507970007253012) (lf 14966989007) (lf 14966989007)) (node (lf 958517) (lf 7010438369321756573716) (lf 958517) (lf 958517)) (lf 11543085067))) (node (node (node (lf 79790579942186610048679940) (lf 8412670144302153367576) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 35737416605737) (lf 9150566955237920948296) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610245001371) (lf 137999850078246) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227927) (lf 104458168549408) (lf 3227927) (lf 3227927))) (node (node (lf 1812111379) (lf 1026932871938015272) (lf 1812111379) (lf 1812111379)) (node (lf 12953575583) (lf 126458065109076) (lf 12953575583) (lf 12953575583)) (node (lf 15504023779) (lf 1103512766159634536) (lf 15504023779) (lf 15504023779)) (node (lf 3408201) (lf 1071957878195994672) (lf 3408201) (lf 3408201))) (node (node (lf 12550660251) (lf 981879283881033772) (lf 12550660251) (lf 12550660251)) (node (lf 15570903176) (lf 1130493675550572552) (lf 15570903176) (lf 15570903176)) (node (lf 7315742765) (lf 909801897425715208) (lf 7315742765) (lf 7315742765)) (lf 3219847)) (node (node (lf 56627600613411) (lf 126452293746740) (lf 56627600613411) (lf 56627600613411)) (node (lf 114912724066449) (lf 1130514567211335702) (lf 114912724066449) (lf 114912724066449)) (node (lf 136905574121656) (lf 7674593213570546450452) (lf 136905574121656) (lf 136905574121656)) (lf 13422362635)))) (node (node (node (node (lf 548875) (lf 15301640199) (lf 548875) (lf 548875)) (node (lf 10920940888539839889416) (lf 981886980462428218) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14698569875) (lf 134701985955872) (lf 14698569875) (lf 14698569875)) (node (lf 1941725) (lf 8781587009179482718228) (lf 1941725) (lf 1941725))) (node (node (lf 13758505101) (lf 1026904286380720152) (lf 13758505101) (lf 13758505101)) (node (lf 1466515) (lf 9150539935839179931724) (lf 1466515) (lf 1466515)) (node (lf 14832804045) (lf 134704134553680) (lf 14832804045) (lf 14832804045)) (node (lf 3260711) (lf 7674638258362913259556) (lf 3260711) (lf 3260711))) (node (node (lf 14295441557) (lf 1035953265466703912) (lf 14295441557) (lf 14295441557)) (node (lf 14161633475) (lf 1035947769519194202) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 675614715459846152) (lf 1892455) (lf 1892455)) (node (lf 3473755) (lf 127555697705028) (lf 3473755) (lf 3473755))) (node (node (lf 4228112411) (lf 1116987274044571692) (lf 4228112411) (lf 4228112411)) (node (lf 51132458688581) (lf 1130534357481406472) (lf 51132458688581) (lf 51132458688581)) (node (lf 974965) (lf 8781316788803793485836) (lf 974965) (lf 974965)) (lf 918817895927611416))) (node (node (node (lf 1089541) (lf 7822194189957278826520) (lf 1089541) (lf 1089541)) (node (lf 11879686309) (lf 8412697187890150195264) (lf 11879686309) (lf 11879686309)) (node (lf 1098999269653364884) (lf 792723702625468452) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3318163) (lf 855785094336987158) (lf 3318163) (lf 3318163))) (node (node (lf 1433745) (lf 94565113888808) (lf 1433745) (lf 1433745)) (node (lf 104465954128022) (lf 9150611993433217990732) (lf 104465954128022) (lf 104465954128022)) (node (lf 15101321375) (lf 1130534361105285182) (lf 15101321375) (lf 15101321375)) (node (lf 3473717) (lf 90165859631140) (lf 3473717) (lf 3473717))) (node (node (lf 1253401) (lf 1008900880973856812) (lf 1253401) (lf 1253401)) (node (lf 12027736546106405347334) (lf 15033417824) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 57731273498697) (lf 6494001586253917896712) (lf 57731273498697) (lf 57731273498697)) (node (lf 3506533) (lf 1044939574134489150) (lf 3506533) (lf 3506533))) (node (node (lf 87046201075363972919787536) (lf 112157300195380) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1695823) (lf 1130534357749841932) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 855760900920426508) (lf 2007251) (lf 2007251)) (lf 1105960))) (node (node (node (lf 738671712145571973) (lf 7822320290746845429784) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 7449600047) (lf 8265060189303468556360) (lf 7449600047) (lf 7449600047)) (node (lf 53332287234073) (lf 1130500274633703462) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162383) (lf 747687700647411744) (lf 3162383) (lf 3162383))) (node (node (lf 5435957257) (lf 12482723880) (lf 5435957257) (lf 5435957257)) (node (lf 12550824091) (lf 981901275455766612) (lf 12550824091) (lf 12550824091)) (node (lf 123709958095056) (lf 138002265997386) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522881) (lf 855775194571587622) (lf 3522881) (lf 3522881))) (node (node (lf 101715094462601) (lf 8412634126500250615852) (lf 101715094462601) (lf 101715094462601)) (node (lf 57730333745221) (lf 136347898544234) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108541542600) (lf 1071957875511640072) (lf 128108541542600) (lf 128108541542600)) (node (lf 3359091) (lf 122052099637318) (lf 3359091) (lf 3359091))) (node (node (lf 29140078370853) (lf 1117012562409111604) (lf 29140078370853) (lf 29140078370853)) (node (lf 16040845519) (lf 137998642118676) (lf 16040845519) (lf 16040845519)) (node (lf 8523817079) (lf 81368558338068) (lf 8523817079) (lf 8523817079)) (lf 425995))) (node (node (node (lf 110510650499205) (lf 9150539907251877609496) (lf 110510650499205) (lf 110510650499205)) (node (lf 11215908654132681342992) (lf 9150593976835685220424) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9224371956933029609626) (lf 138001058758704) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3408153) (lf 114354578554912) (lf 3408153) (lf 3408153))) (node (node (lf 10403094675) (lf 1008922871206674472) (lf 10403094675) (lf 10403094675)) (node (lf 1581121) (lf 116556689129556) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 7674476113383164837896) (lf 15504007331) (lf 15504007331)) (node (lf 3457357) (lf 855780692129726512) (lf 3457357) (lf 3457357))) (node (node (lf 14698373275) (lf 8412724198492798189612) (lf 14698373275) (lf 14698373275)) (node (lf 58829979639883) (lf 1130500272620437512) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676941) (lf 8781695088973470040072) (lf 15906676941) (lf 15906676941)) (lf 3441021)) (node (node (lf 10847144907794660253702) (lf 16643981364) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8265082710607389065360) (lf 137999044313114) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1007707) (lf 101165002588180) (lf 1007707) (lf 1007707)) (lf 13690830855)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15435874315) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550774947) (lf 123157785346106) (lf 12550774947) (lf 12550774947)) (node (lf 51132995625029) (lf 138001460477984) (lf 51132995625029) (lf 51132995625029)) (node (lf 14093884496544902529086) (lf 82468069965846) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 13758734477) (lf 1116976278525526040) (lf 13758734477) (lf 13758734477)) (node (lf 1387172460461703188) (lf 981896876067078220) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 69825498701915) (lf 134705745166440) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457321) (lf 101166076166180) (lf 3457321) (lf 3457321))) (node (node (lf 1237015) (lf 125352782102568) (lf 1237015) (lf 1237015)) (node (lf 46734143692867) (lf 136354072559706) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029808136231) (lf 747672307484590088) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277151) (lf 111063023157322) (lf 3277151) (lf 3277151))) (node (node (lf 6375858207) (lf 12885426228) (lf 6375858207) (lf 6375858207)) (node (lf 100344827939109294114947140) (lf 1130484879725854732) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974947) (lf 8781343810401557757964) (lf 974947) (lf 974947)) (lf 981868290710913048))) (node (node (node (lf 4630585349) (lf 774702707247513624) (lf 4630585349) (lf 4630585349)) (node (lf 15906218125) (lf 981890280339488832) (lf 15906218125) (lf 15906218125)) (node (lf 1818834) (lf 1130507971080994852) (lf 1818834) (lf 1818834)) (node (lf 3514795) (lf 82468070260758) (lf 3514795) (lf 3514795))) (node (node (lf 1695879) (lf 105557411659816) (lf 1695879) (lf 1695879)) (node (lf 12953526425) (lf 1035940072937799756) (lf 12953526425) (lf 12953526425)) (node (lf 1843297) (lf 16845045828) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 828759099599880230) (lf 3391803) (lf 3391803))) (node (node (lf 18143619768329) (lf 94566456131628) (lf 18143619768329) (lf 18143619768329)) (node (lf 48933166964805) (lf 1117018059967381604) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731273269289) (lf 747672310840082440) (lf 57731273269289) (lf 57731273269289)) (node (lf 3457383) (lf 114354578571332) (lf 3457383) (lf 3457383))) (node (node (lf 3422871587) (lf 981901273039798324) (lf 3422871587) (lf 3422871587)) (node (lf 7449747535) (lf 137998641659924) (lf 7449747535) (lf 7449747535)) (node (lf 2056371) (lf 7674755338759085572108) (lf 2056371) (lf 2056371)) (lf 8456044555))) (node (node (node (lf 319495) (lf 9150485864056349065240) (lf 319495) (lf 319495)) (node (lf 16040468655) (lf 8265096218100487585864) (lf 16040468655) (lf 16040468655)) (node (lf 1794139) (lf 1130507971215212582) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 90165859352608) (lf 3293455) (lf 3293455))) (node (node (lf 9731940489) (lf 12885426216) (lf 9731940489) (lf 9731940489)) (node (lf 69823350956079) (lf 123159530176596) (lf 69823350956079) (lf 69823350956079)) (node (lf 140752589652176) (lf 134704133767248) (lf 140752589652176) (lf 140752589652176)) (node (lf 3227973) (lf 91265371258918) (lf 3227973) (lf 3227973))) (node (node (lf 101165338640532) (lf 918828890439909420) (lf 101165338640532) (lf 101165338640532)) (node (lf 48933703852041) (lf 1103463281693196296) (lf 48933703852041) (lf 48933703852041)) (node (lf 109412288176133265261609034) (lf 936823494653018120) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3375481)) (node (node (lf 125905692565667) (lf 1117015860944044084) (lf 125905692565667) (lf 125905692565667)) (node (lf 53331750395921) (lf 137998775877654) (lf 53331750395921) (lf 53331750395921)) (node (lf 13872496543863466164312) (lf 6493992585651732906004) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 102263037575179))) (node (node (node (lf 7379382255801213173892) (lf 981868288764755992) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 864788446912544912) (lf 9150611991234194735176) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6241869909) (lf 138000521019440) (lf 6241869909) (lf 6241869909)) (node (lf 3162395) (lf 114354578571296) (lf 3162395) (lf 3162395))) (node (node (lf 12013756563) (lf 1117009263874179112) (lf 12013756563) (lf 12013756563)) (node (lf 175926222913568) (lf 8412724223781565628506) (lf 175926222913568) (lf 175926222913568)) (node (lf 107598678076773038304280644) (lf 6051198663690790535176) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3342673) (lf 96762929397808) (lf 3342673) (lf 3342673))) (node (node (lf 14832279693) (lf 8486529189186280128556) (lf 14832279693) (lf 14832279693)) (node (lf 120410282221763) (lf 1130507969201946632) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 6051198665889813790732) (lf 1957999) (lf 1957999)) (lf 3359103)) (node (node (lf 1035923583015338118) (lf 109963645616186) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1008921229187940496) (lf 138001058578458) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1007725) (lf 855765298966937620) (lf 1007725) (lf 1007725)) (lf 1026937269984591883)))) (node (node (node (node (lf 1597573) (lf 16643981319) (lf 1597573) (lf 1597573)) (node (lf 12483674284) (lf 102263037968442) (lf 12483674284) (lf 12483674284)) (node (lf 48933972254741) (lf 138002668584992) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249018049) (lf 7010501420816051503126) (lf 17249018049) (lf 17249018049))) (node (node (lf 647185) (lf 1116976278928293912) (lf 647185) (lf 647185)) (node (lf 12416606375) (lf 8412724216084984234060) (lf 12416606375) (lf 12416606375)) (node (lf 69825364451359) (lf 138001460543550) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522861) (lf 1044936279626416164) (lf 3522861) (lf 3522861))) (node (node (lf 1252017190627065862) (lf 868392) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 55531042054213) (lf 1026943868799320160) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777063) (lf 6125057697579801018376) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440993) (lf 130854232637528) (lf 3440993) (lf 3440993))) (node (node (lf 12819095703) (lf 1008916274136809524) (lf 12819095703) (lf 12819095703)) (node (lf 121510062301387) (lf 1130494775330652172) (lf 121510062301387) (lf 121510062301387)) (node (lf 1007699) (lf 7010501415318493364236) (lf 1007699) (lf 1007699)) (lf 10201653272))) (node (node (node (lf 4630683653) (lf 10200973336) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 125357211287616) (lf 130303739076749) (lf 130303739076749)) (node (lf 14899888278) (lf 137999715713060) (lf 14899888278) (lf 14899888278)) (node (lf 3227913) (lf 82469278236694) (lf 3227913) (lf 3227913))) (node (node (lf 927837191354318982) (lf 426024) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 136352328261784) (lf 136353133035596) (lf 136352328261784) (lf 136352328261784)) (node (lf 53332287299617) (lf 138002265882694) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162431) (lf 101166210383910) (lf 3162431) (lf 3162431))) (node (node (lf 48930482233365) (lf 8412580083304722071596) (lf 48930482233365) (lf 48930482233365)) (node (lf 57729796874311) (lf 1117018060370149476) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500509225) (lf 7674638242969750470664) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391851) (lf 114355115524164) (lf 3391851) (lf 3391851))) (node (node (lf 12013838499) (lf 14227767348) (lf 12013838499) (lf 12013838499)) (node (lf 6375989319) (lf 1130500273425743892) (lf 6375989319) (lf 6375989319)) (node (lf 1126034062429536434) (lf 675621310113693716) (lf 1126034062429536434) (lf 1126034062429536434)) (lf 954857684640038923))) (node (node (node (lf 1368199) (lf 918817893981454360) (lf 1368199) (lf 1368199)) (node (lf 12819226791) (lf 9150539933640156676168) (lf 12819226791) (lf 12819226791)) (node (lf 104576584825608357357895706) (lf 137999849930790) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227925) (lf 91265370996768) (lf 3227925) (lf 3227925))) (node (node (lf 14026940553) (lf 1035937872303685672) (lf 14026940553) (lf 14026940553)) (node (lf 12953575611) (lf 125358553464916) (lf 12953575611) (lf 12953575611)) (node (lf 6778806339) (lf 134705744511064) (lf 6778806339) (lf 6778806339)) (node (lf 3227975) (lf 8781695105466144456742) (lf 3227975) (lf 3227975))) (node (node (lf 50031738740763) (lf 954857686116761644) (lf 50031738740763) (lf 50031738740763)) (node (lf 128107132035209) (lf 1130488177992351752) (lf 128107132035209) (lf 128107132035209)) (node (lf 13355992209000575549514) (lf 936823494653034504) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 3473785)) (node (node (lf 1026915284114751620) (lf 1117018059967332404) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912858317001) (lf 1130500273559961622) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303956185273) (lf 7674584206371291693076) (lf 141303956185273) (lf 141303956185273)) (lf 954873081225707592))) (node (node (node (lf 106507) (lf 8412724187497681911832) (lf 106507) (lf 106507)) (node (lf 105564995944592) (lf 136352864600136) (lf 105564995944592) (lf 105564995944592)) (node (lf 6241820749) (lf 1130525564072607792) (lf 6241820749) (lf 6241820749)) (node (lf 3178785) (lf 828753601907441700) (lf 3178785) (lf 3178785))) (node (node (lf 46730922074131) (lf 1035947767908483112) (lf 46730922074131) (lf 46730922074131)) (node (lf 1153027620231119024) (lf 9150593986731289870426) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 107598678076773038304034852) (lf 666607516339306504) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3473749) (lf 1071953475720118320) (lf 3473749) (lf 3473749))) (node (node (lf 120956615032972) (lf 1026915281496997932) (lf 120956615032972) (lf 120956615032972)) (node (lf 113263389532354) (lf 1130514566271811592) (lf 113263389532354) (lf 113263389532354)) (node (lf 13503516619794991923246) (lf 7010429357724455305228) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3506559)) (node (node (lf 26940786663433) (lf 112162668904506) (lf 26940786663433) (lf 26940786663433)) (node (lf 1745107) (lf 1130514567479771162) (lf 1745107) (lf 1745107)) (node (lf 2105595) (lf 936830091722784788) (lf 2105595) (lf 2105595)) (lf 1008926169741606923))))) (node (node (node (node (node (lf 548869) (lf 123152416636939) (lf 548869) (lf 548869)) (node (lf 57727112224777) (lf 116560715481146) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728707) (lf 134701180551200) (lf 1728707) (lf 1728707)) (node (lf 2105565) (lf 1044916484390305812) (lf 2105565) (lf 2105565))) (node (node (lf 9887797105876965343236) (lf 1008889887871205400) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959840787) (lf 8412670172889455689804) (lf 3959840787) (lf 3959840787)) (node (lf 15101305045) (lf 16443179078) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 828759099465662500) (lf 3162407) (lf 3162407))) (node (node (lf 10268876947) (lf 123152416636968) (lf 10268876947) (lf 10268876947)) (node (lf 4765294659) (lf 1026940570264436826) (lf 4765294659) (lf 4765294659)) (node (lf 1099005867797004452) (lf 6051207670890045292552) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3359067) (lf 12348604484) (lf 3359067) (lf 3359067))) (node (node (lf 4228128799) (lf 94566456573996) (lf 4228128799) (lf 4228128799)) (node (lf 44535388921925) (lf 1103509461182251016) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040706222) (lf 666609716570521612) (lf 16040706222) (lf 16040706222)) (lf 83571943735320))) (node (node (node (lf 1597587) (lf 10200875032) (lf 1597587) (lf 1597587)) (node (lf 1351139265060642852) (lf 112163071557696) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 102762974726246480931749908) (lf 1103473179177041956) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3195139) (lf 747680006213517334) (lf 3195139) (lf 3195139))) (node (node (lf 81605370723245044590002182) (lf 981879282806915112) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12013854871) (lf 1008918475173527628) (lf 12013854871) (lf 12013854871)) (node (lf 123710025195727) (lf 1130525565012131902) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375413) (lf 8560145024297365651492) (lf 3375413) (lf 3375413))) (node (node (lf 1253527) (lf 918828887084269612) (lf 1253527) (lf 1253527)) (node (lf 12027628456416746422278) (lf 1117015860944126048) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 130857387704486) (lf 738665111585325064) (lf 130857387704486) (lf 130857387704486)) (node (lf 3391845) (lf 1044939574134472766) (lf 3391845) (lf 3391845))) (node (node (lf 10625612834976808763408) (lf 981896874993221684) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 8707854109071898132620) (lf 1130507969470382092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 111830139851395718072385586) (lf 909828289194442764) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 112159246352424))) (node (node (node (lf 10000375941) (lf 7527136356769936703512) (lf 10000375941) (lf 10000375941)) (node (lf 7449485359) (lf 136352327729216) (lf 7449485359) (lf 7449485359)) (node (lf 48933972287513) (lf 1103509463061299236) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195149) (lf 7674701303260138422298) (lf 3195149) (lf 3195149))) (node (node (lf 5435957261) (lf 981886979388424232) (lf 5435957261) (lf 5435957261)) (node (lf 1414197357163462682) (lf 981901274113589332) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 123710025212113) (lf 134705744511046) (lf 123710025212113) (lf 123710025212113)) (node (lf 3440961) (lf 999900283486847014) (lf 3440961) (lf 3440961))) (node (node (lf 10330573015638421438472) (lf 900814491930394668) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 48933703852101) (lf 1117019159881777254) (lf 48933703852101) (lf 48933703852101)) (node (lf 136904835915977) (lf 936849886690279432) (lf 136904835915977) (lf 136904835915977)) (node (lf 3285391) (lf 1071978764487606340) (lf 3285391) (lf 3285391))) (node (node (lf 1466531) (lf 1035947767908483124) (lf 1466531) (lf 1466531)) (node (lf 16040730831) (lf 134700107071508) (lf 16040730831) (lf 16040730831)) (node (lf 2040053) (lf 675621313871790100) (lf 2040053) (lf 2040053)) (lf 94566456066059))) (node (node (node (lf 79791760533807327459983364) (lf 8486457120597125791768) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 35737416605713) (lf 8486511190180933402696) (lf 35737416605713) (lf 35737416605713)) (node (lf 120410684874907) (lf 1130525563401519142) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277079) (lf 104458302767136) (lf 3277079) (lf 3277079))) (node (node (lf 3422724115) (lf 112157300195368) (lf 3422724115) (lf 3422724115)) (node (lf 12819325103) (lf 1035944470984310868) (lf 12819325103) (lf 12819325103)) (node (lf 15369789635) (lf 5460866824533992112136) (lf 15369789635) (lf 15369789635)) (node (lf 3162443) (lf 855780690787549232) (lf 3162443) (lf 3162443))) (node (node (lf 14698143899) (lf 119858310889516) (lf 14698143899) (lf 14698143899)) (node (lf 127557309112456) (lf 1103473177297993736) (lf 127557309112456) (lf 127557309112456)) (node (lf 7315693645) (lf 936823495189987336) (lf 7315693645) (lf 7315693645)) (lf 3375485)) (node (node (lf 10846892702916925472774) (lf 868404) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 123709085556881) (lf 134700241453078) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056315) (lf 7010555462912068419604) (lf 2056315) (lf 2056315)) (lf 1008918473160097803)))) (node (node (node (node (lf 286739) (lf 15301927012) (lf 286739) (lf 286739)) (node (lf 10920940892388331913224) (lf 119859250413626) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1744981) (lf 138000520839200) (lf 1744981) (lf 1744981)) (node (lf 1153058959936815324) (lf 1044916484390453268) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 11610988677) (lf 126454038577176) (lf 11610988677) (lf 11610988677)) (node (lf 12550824099) (lf 954875279644983372) (lf 12550824099) (lf 12550824099)) (node (lf 1810645) (lf 138002669437008) (lf 1810645) (lf 1810645)) (node (lf 3309863) (lf 792723700276658212) (lf 3309863) (lf 3309863))) (node (node (lf 117108257235077) (lf 125351439925288) (lf 117108257235077) (lf 117108257235077)) (node (lf 15235375299) (lf 14630600794) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 675614715594063880) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490139) (lf 130854232637508) (lf 3490139) (lf 3490139))) (node (node (lf 6375596059) (lf 12482723892) (lf 6375596059) (lf 6375596059)) (node (lf 42336231399437) (lf 666609718516678668) (lf 42336231399437) (lf 42336231399437)) (node (lf 958563) (lf 7010456379322219577356) (lf 958563) (lf 958563)) (lf 918817891967762443))) (node (node (node (lf 872488965) (lf 8412490000317058220056) (lf 872488965) (lf 872488965)) (node (lf 11879686285) (lf 981890278997311552) (lf 11879686285) (lf 11879686285)) (node (lf 134154714497172) (lf 1130500274499485732) (lf 134154714497172) (lf 134154714497172)) (node (lf 3350935) (lf 101165136805910) (lf 3350935) (lf 3350935))) (node (node (lf 1695889) (lf 11543085096) (lf 1695889) (lf 1695889)) (node (lf 101167016493206) (lf 1026932873683042380) (lf 101167016493206) (lf 101167016493206)) (node (lf 14967070927) (lf 16442245188) (lf 14967070927) (lf 14967070927)) (node (lf 3506485) (lf 936838888352776228) (lf 3506485) (lf 3506485))) (node (node (lf 18143619768341) (lf 94565113954348) (lf 18143619768341) (lf 18143619768341)) (node (lf 12027736546106338197510) (lf 1117015861346893920) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731273498665) (lf 828753600028393480) (lf 57731273498665) (lf 57731273498665)) (node (lf 3539301) (lf 936853182003937342) (lf 3539301) (lf 3539301))) (node (node (lf 1335331) (lf 13690830900) (lf 1335331) (lf 1335331)) (node (lf 5436465227) (lf 1103464382010146836) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 8560145011103226118156) (lf 2007219) (lf 2007219)) (lf 327691))) (node (node (node (lf 1105927) (lf 8265042148516679974936) (lf 1105927) (lf 1105927)) (node (lf 1450159) (lf 112163608428616) (lf 1450159) (lf 1450159)) (node (lf 66526963769369) (lf 134702523793446) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211535) (lf 792723697592205344) (lf 3211535) (lf 3211535))) (node (node (lf 3288604689) (lf 102263037575208) (lf 3288604689) (lf 3288604689)) (node (lf 1126004372998078618) (lf 8412724220483030745172) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140752589668572) (lf 1130525565817438282) (lf 140752589668572) (lf 140752589668572)) (node (lf 3547567) (lf 8560145025396877279270) (lf 3547567) (lf 3547567))) (node (node (lf 101715094446217) (lf 918828889097732140) (lf 101715094446217) (lf 101715094446217)) (node (lf 48933166948361) (lf 16644030584) (lf 48933166948361) (lf 48933166948361)) (node (lf 136355080093896) (lf 855758701897170952) (lf 136355080093896) (lf 136355080093896)) (node (lf 3391859) (lf 127550328864838) (lf 3391859) (lf 3391859))) (node (node (lf 55528357437477) (lf 119855223881780) (lf 55528357437477) (lf 55528357437477)) (node (lf 1712209) (lf 1103509461987557396) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 936830091722489876) (lf 8121147495) (lf 8121147495)) (lf 8456142859))) (node (node (node (lf 110511187370117) (lf 954846692342661144) (lf 110511187370117) (lf 110511187370117)) (node (lf 11215908654132681310224) (lf 1008916276150272072) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9224362949183415074970) (lf 1130507971886301232) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3424537) (lf 127550328700960) (lf 3424537) (lf 3424537))) (node (node (lf 14161191059) (lf 1026937269984591912) (lf 14161191059) (lf 14161191059)) (node (lf 35738356162593) (lf 136353669906516) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876069) (lf 630578720528236552) (lf 1876069) (lf 1876069)) (node (lf 3490125) (lf 96761721421872) (lf 3490125) (lf 3490125))) (node (node (lf 981886983952621714) (lf 1008900881645305900) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 99739700883462732043010058) (lf 134702523547656) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676909) (lf 5534689831825006821388) (lf 15906676909) (lf 15906676909)) (lf 3473789)) (node (node (lf 10847144907794593103878) (lf 1032244) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 941365585509941392) (lf 1130493676758532122) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1007675) (lf 855765297624760340) (lf 1007675) (lf 1007675)) (lf 13690830859)))) (node (node (node (node (lf 1106053) (lf 1106026) (lf 1106053) (lf 1106053)) (node (lf 12550791331) (lf 125356808634426) (lf 12550791331) (lf 12550791331)) (node (lf 46734814781461) (lf 16442245152) (lf 46734814781461) (lf 46734814781461)) (node (lf 14093884496544902398014) (lf 936831191234117654) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 918828891648401540) (lf 83571340296216) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11363716796102272647188) (lf 119860458373196) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 69825498701903) (lf 134706147819630) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522857) (lf 101166076182564) (lf 3522857) (lf 3522857))) (node (node (lf 10256524826167014998022) (lf 126450951569448) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 55531042021443) (lf 14630764634) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563847118798918) (lf 792708304429383688) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3318163) (lf 114361558040656) (lf 3318163) (lf 3318163))) (node (node (lf 10671579287) (lf 918844280247222324) (lf 10671579287) (lf 10671579287)) (node (lf 100344827939109294114947084) (lf 1130488178260787212) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 974931) (lf 76970511826956) (lf 974931) (lf 974931)) (lf 981868287690473483))) (node (node (node (lf 1409392645) (lf 954846689523826712) (lf 1409392645) (lf 1409392645)) (node (lf 97318390243469) (lf 1008911876761583680) (lf 97318390243469) (lf 97318390243469)) (node (lf 14899888278) (lf 134701180813348) (lf 14899888278) (lf 14899888278)) (node (lf 3383707) (lf 82469278220310) (lf 3383707) (lf 3383707))) (node (node (lf 1433759) (lf 116553870114856) (lf 1433759) (lf 1433759)) (node (lf 16711688377) (lf 13691076684) (lf 16711688377) (lf 16711688377)) (node (lf 53332690018385) (lf 134705744511044) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440955) (lf 792724799788285990) (lf 3440955) (lf 3440955))) (node (node (lf 48930482233367) (lf 7527109346167288709164) (lf 48930482233367) (lf 48930482233367)) (node (lf 57729259987013) (lf 125352782151780) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738633) (lf 8560036922513145774088) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211625) (lf 5906153540) (lf 3211625) (lf 3211625))) (node (node (lf 6644097059) (lf 1008922871206674484) (lf 6644097059) (lf 6644097059)) (node (lf 5302214727) (lf 1103473178103300116) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 909804096448970764) (lf 1859795) (lf 1859795)) (lf 94561490010123))) (node (node (node (lf 581639) (lf 900803496814116888) (lf 581639) (lf 581639)) (node (lf 1433767) (lf 8486457146985404858440) (lf 1433767) (lf 1433767)) (node (lf 52232909840411) (lf 134701315031078) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 792724797103849504) (lf 3326223) (lf 3326223))) (node (node (lf 11879456909) (lf 918844280247222312) (lf 11879456909) (lf 11879456909)) (node (lf 69823350956063) (lf 9150593983432754987092) (lf 69823350956063) (lf 69823350956063)) (node (lf 1859683) (lf 1130525566220091472) (lf 1859683) (lf 1859683)) (node (lf 3342661) (lf 999890383050162214) (lf 3342661) (lf 3342661))) (node (node (lf 828746454143238280) (lf 8043735273822407524396) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 57729796874249) (lf 1103464381204840456) (lf 57729796874249) (lf 57729796874249)) (node (lf 13355992209000642732130) (lf 74772696825864) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3408249)) (node (node (lf 125905692565637) (lf 123153758814260) (lf 125905692565637) (lf 125905692565637)) (node (lf 101553310987325458780586000) (lf 1103472078725873686) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1693419988264583272) (lf 7010501419716539875348) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 12886007872))) (node (node (node (lf 900799099506311300) (lf 119856968712216) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105564995961004) (lf 126457259802696) (lf 105564995961004) (lf 105564995961004)) (node (lf 6241869901) (lf 1130514568956166192) (lf 6241869901) (lf 6241869901)) (node (lf 3195163) (lf 5906153504) (lf 3195163) (lf 3195163))) (node (node (lf 14161240211) (lf 116556688949288) (lf 14161240211) (lf 14161240211)) (node (lf 106115691389105) (lf 8486511200076538052698) (lf 106115691389105) (lf 106115691389105)) (node (lf 107598678076773038304280612) (lf 6124985639985762959368) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375445) (lf 999895880608301104) (lf 3375445) (lf 3375445))) (node (node (lf 10335977612) (lf 1026915280154820652) (lf 10335977612) (lf 10335977612)) (node (lf 120410416439491) (lf 134699301765128) (lf 120410416439491) (lf 120410416439491)) (node (lf 69826438324327) (lf 6124985642184786214924) (lf 69826438324327) (lf 69826438324327)) (lf 3383707)) (node (node (lf 26940786663461) (lf 8412634134196832010298) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728595) (lf 1130507970409906202) (lf 1728595) (lf 1728595)) (node (lf 1007709) (lf 8560145015501272629268) (lf 1007709) (lf 1007709)) (lf 14227767303)))) (node (node (node (node (lf 1204359) (lf 16644104312) (lf 1204359) (lf 1204359)) (node (lf 12483657890) (lf 136351925076026) (lf 12483657890) (lf 12483657890)) (node (lf 51132995510293) (lf 16845045792) (lf 51132995510293) (lf 51132995510293)) (node (lf 17248821441) (lf 738672806824542230) (lf 17248821441) (lf 17248821441))) (node (node (lf 253963) (lf 94561490010152) (lf 253963) (lf 253963)) (node (lf 12416606359) (lf 8486511192379956658252) (lf 12416606359) (lf 12416606359)) (node (lf 12913153249393756454942) (lf 1130514569895690302) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178801) (lf 855774093717782564) (lf 3178801) (lf 3178801))) (node (node (lf 10268893331) (lf 136347495776296) (lf 10268893331) (lf 10268893331)) (node (lf 55531042086981) (lf 126458870415456) (lf 55531042086981) (lf 55531042086981)) (node (lf 130857454854370) (lf 6493992579054663139336) (lf 130857454854370) (lf 130857454854370)) (node (lf 3490145) (lf 1071984267011932264) (lf 3490145) (lf 3490145))) (node (node (lf 14966579351) (lf 13422362676) (lf 14966579351) (lf 14966579351)) (node (lf 114912724082829) (lf 1103478675124649996) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007667) (lf 828753600296828940) (lf 1007667) (lf 1007667)) (lf 10200743947))) (node (node (node (lf 4630814725) (lf 7822257240352062128152) (lf 4630814725) (lf 4630814725)) (node (lf 1062946280693858444) (lf 1026926276613275712) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332287332425) (lf 1130514568150859812) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260681) (lf 999881586957139990) (lf 3260681) (lf 3260681))) (node (node (lf 1187857) (lf 136347495333928) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 13691240524) (lf 1531963) (lf 1531963)) (node (lf 12986944728738600517712) (lf 138002668585030) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309887) (lf 101166210400294) (lf 3309887) (lf 3309887))) (node (node (lf 48929945329673) (lf 105564659515436) (lf 48929945329673) (lf 48929945329673)) (node (lf 44535120453641) (lf 15435907174) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282128667113555558440) (lf 792708307113869320) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3441003) (lf 1044949469739221060) (lf 3441003) (lf 3441003))) (node (node (lf 15235063971) (lf 1117009263874179124) (lf 15235063971) (lf 15235063971)) (node (lf 7449731143) (lf 134702523645972) (lf 7449731143) (lf 7449731143)) (node (lf 991349) (lf 6051207677487115059220) (lf 991349) (lf 991349)) (lf 1008900880973791243))) (node (node (node (lf 1122313) (lf 112160387203096) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 954873080621727816) (lf 16040452263) (lf 16040452263)) (node (lf 104576584816600607743361050) (lf 1130514568285077542) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326229) (lf 96761721258016) (lf 3326229) (lf 3326229))) (node (node (lf 14027202705) (lf 13422362664) (lf 14027202705) (lf 14027202705)) (node (lf 106115691405487) (lf 9150611997831264501844) (lf 106115691405487) (lf 106115691405487)) (node (lf 6778806307) (lf 134706147213400) (lf 6778806307) (lf 6778806307)) (node (lf 3260743) (lf 101166881472560) (lf 3260743) (lf 3260743))) (node (node (lf 10404224882845061103626) (lf 116559775957036) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 15570960585) (lf 134699301470216) (lf 15570960585) (lf 15570960585)) (node (lf 1941613) (lf 74772696842248) (lf 1941613) (lf 1941613)) (lf 3506553)) (node (node (lf 125355399856260) (lf 125352782102580) (lf 125355399856260) (lf 125355399856260)) (node (lf 123709085573325) (lf 1130507970141470742) (lf 123709085573325) (lf 123709085573325)) (node (lf 140754200461544) (lf 738671708655091732) (lf 140754200461544) (lf 140754200461544)) (lf 954873077803057163))) (node (node (node (lf 221195) (lf 8486511163792654336024) (lf 221195) (lf 221195)) (node (lf 1466419) (lf 13422805064) (lf 1466419) (lf 1466419)) (node (lf 15101305051) (lf 1103509463866605616) (lf 15101305051) (lf 15101305051)) (node (lf 3211553) (lf 7010510435711887654948) (lf 3211553) (lf 3211553))) (node (node (lf 46732801122323) (lf 119853881704488) (lf 46732801122323) (lf 46732801122323)) (node (lf 140750441922744) (lf 1008926171754922074) (lf 140750441922744) (lf 140750441922744)) (node (lf 128108474425509) (lf 7674512142180183867400) (lf 128108474425509) (lf 128108474425509)) (node (lf 3490133) (lf 104465953226814) (lf 3490133) (lf 3490133))) (node (node (lf 14765162636) (lf 126455380754476) (lf 14765162636) (lf 14765162636)) (node (lf 119860593524939) (lf 1130517864806744072) (lf 119860593524939) (lf 119860593524939)) (node (lf 13503584176538181550126) (lf 666609715228344332) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3539327)) (node (node (lf 57727649128487) (lf 918836587021303866) (lf 57727649128487) (lf 57727649128487)) (node (lf 14698586323) (lf 1130517866014703642) (lf 14698586323) (lf 14698586323)) (node (lf 2056429) (lf 81369766592532) (lf 2056429) (lf 2056429)) (lf 1026940570868416602))))))
set_option maxRecDepth 524288 in
private def p32742 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9400c80ed03b208dc0bf5059a0b23132384c76b0e111d663ad8758a1b72fdc7ff8bdea1b33ffc5fa46f98ed61be286bc5c505020a5286ac5f31435434e2da82b2a1a30bdc5fa50cf85020a4a866cc9f077632b2865c5f3043e087401280b71fc918c631885fa9fff065c7ff50c9805e00c45d381711789431e09a81311769431613090c3878e161a3bac7770eea3f5a32dc65b0eca18ea7bfcf7f16b943061e380bca17f080c61450bd84c2161a85dc0ed203d42e62f990b8a147171485150b9856a0baa85bc0b90b0d428e14090a2a12f425c5e9818317a942d61518fe0a167035403950b1877e0ed41d6909d0d0d411e12c85f3044206bc82350af8ea61a2a856c131022d42ae0fb81fd16c9427e0a68072a12b1a0431ec7530c7941d602a81fd21294166151904f20ea427c5ed9059030a302a83ac5f300fe2fc40cc9074a13f033c6055059a09e2f6c84f8fe3214a091c82c50a980a60462853c135034d42961df8c5ca0b3014c82c509f81c203a484f50a38526178c16150a18eee1aca84fd01f17e142762f8837f17520e7c65f509b819e032c5b050998b8a0a4c7ea85d6a12f06140c58beca12b00c4032509398be145465e46a18d420222323c7650c8d3fe67fc826aa1232fc4847c51517f53f9e7f38616a11b16fc7f38fd68c6f18dc3ba8fc4a02713dc2d390130e4918ae05386510c561a2c0f6508b8306029c04390798c9a1d8c3224625805e18b403481e90c72004c31286d9065141561e190788d0f0eec1df8cbc8c5f1b8c053862f0cad18b6343868f0c4a18b431c86e120a9422632880a6a10f029c32686510c4a18ac31c86dd20ab41540345085814e0ca432890838ea61b72840c68f0e2e1b8283fc05500ae317283ecc7520f7145483b50798be2403a83bc30b065d41d67f2907384b241c60128220a0df01542f981e7035e41b612c8220a0d70efc63a5069911e226c833c577112540d681a9010a0cb019400181169f1b01147c6506381a60ed482b46a18c8e1d943505061878602f282dd05b014d417e3a98664a0bb292452185771481416e33287530ca1416605386510c56199408e5057814e195413686a58c5a1a9282ac0070651414e3b18660a0a307444984ff7814e3fdc31c504f84ba413261ccc3916ca0ce461e504d8be60704110504b829a10e2824c2ed1f49411e1218055201b40340535019a0321a1a822c18b022d410e12e82aea08315140ef503f8c4a198408c4fa584d23e940f3503d8ec61a1a81dc05900e540e60cc817aa06f1d9433b50358bfe17cc11f8259206706ec11050318ec61b62817c0a70ca218ac36e8326a05b1d94327502b8c4a40a633e81a8a01b403432a5027834e029c7fb867ca04b16d402d805d055d408e0538651204318ac3328118a03f06647f246678cce1d1c346501d822e019480dc66120331d8c31c50178cfe40563b2865aa0271ddc3a650118be60782807c39f06fd40360f3900b8c5a1a3a804c1a1033a10f2803c04100e540163bc873d8ed61cf2801c0d704f1400634780a70c5a19527ffc5f30be23ff20f0c2590439076e0ed801b03c13ff6078816e9ff709a47fcc0a70d3e3fde3b1864c9feb034c134869f0c4a193405383b119913fce2598ff1896a06aa7f7c3bd19913fb62d9843680f3016403c4feb803a00a40ec4fe98c2a3f9e3ba86370ecf1d9c2fd4fe39fc63f827f2c5f30be205ba7aec5cd1eb93f8e1518c989fc316cc21c4fdf856a049c14582ac9f83172c246842a8bc73f0435941c58b96178a0e1c1c3038a16f231ac5c70a8e177a2ecc4230dfe176431a875e9fbb049c1574fdb811a0eaa7ecc5cf0a6217527ebc5cd1f893ee67dc86b29fab1d5c354c76b0d5118ce3ac86330d8e0bc27e3c5fb09863f1c3b44fd38b8e187415b85e29fa31c7c31a86cb05e53f3e0de802a9f9b06941794fcb897e3f2637c8fc78ed61c6a216c5cb07fa123c086842c9f8b17a430b46ab8d560bcc31986c69f871dd47e0c7770d4d3efe14a81bf8bf606fc3554fbd8b7e17623a8c7510b4d1bee3ad86fa8ce318d43384fbb8e1e1c8435c47078eee1c1a7dcc7770ea93ede2f982cf051e086a7dac75b0d553ece2488fb1811a05ea7d7c5b10b563dea7d6c25704351c7625f83f58eb21d6c38e43eb87d602bc1fa4db19b6208947784fab859e06ec7d4c25904353e9e02c80db00e53e9634387630d3d1af63b186bc9f471b7c7d0c7470ccd3e7e05a802a9f3b170427e8f9b8bf61ca40dfc75b0ed906f60de81bf0b793e661e483829f2f0f3405e4f9589120e9a7c9c5b7086d3e4624a84c28e271d8c3894f8f89120eaa7c6c05906ba01da7c5c5710c1d3e262e385e29f0f016406d80769f0b09542c44f838992131c3074f81878a0fcc05584b29eff2df422b8b849eaf17ec17887690ed61b12318c76d0c661aac3b486310eae3d5a7bec5b30b5a3dee248860e9ef311dc2f6836b0ac611647bbc5fb0e0e1ddc3b34f7584b608722acc5ed0ac60dac2ac4f738b7e175c27b8f718eae1c9e3b587269edf17b423b856b1edb089c2fd869b0e961dba7b5c5711ed312243074f678bda11dc1b5845e9ecb11cc22d4f6381de03dc0bc4f6187c20fa405e4f5f8b7e17342f485230a4e14a42ba8f5d8bae18547adc7551eb31ddc3ba44038802100c0154f578bb216641494f558aca24722eac5bf0ba9) (ReplayFast.packedGroup 6 0x29c32a87170e9215fa890c0af04f53fbe06583b71fdd44761d780510616447288fc051223b0cfc1944c9385ee324a88dc50d0b0543d687a80a6a2331bc41ec5117804602f288ac3cb0b0d444e2f9825b044200a42f883cb0705441602885f31996185c12d80cd220944461208586a21b0f1c884c25b0b0d4416110833f18be06ec1248c3f014e07e401990f58ca218f40344bad975a415466d46578cae029a847c051026a0462843c0ab016e09e2251c61709454036300817a9fdf08241a28fed80a2421a671c62f0659338619c8cba90eb04d443a4c45810605ea343c68719920edc66947db8c9a029a251c0b9016e161c7f6819d094617862f0824b049a31522f0cc69049232b2251d10d221217840c080b700a217cc2518c69180a30946718fef00fe029c32687630c7208840dd8c492202050467044a3a21a44242518c670bc2300c03f8181017202dc02885f10be6088401481af03760e0c6228ccf03f20eec80085151989128e8868fed033a17c42fe84a306021f6c888900d1816315462f8c4d0c22423a806c0b721ea40340fe81f9185d423e1778457146940361e0818100a201fc80647db8bfa3fb40ce8301078217840c08bf117ee2fb45f9861103fa0bbc3ed910489470f0488685e109462fc42f08181016e01442f9822120422f4c0d78b9717de01f40fc908f2001128e1e0910d0302014403f80a72222194c3a387150c9a1d8c3228fed033a02dc2f991130c22128c22b821d2042088c8798baaa22701fc05b85f3043a408411190f3174d128e0c084a2a22302e405b85f10be6443e1c180290441443605b80c901960304607902117313fb68848feca00340040f4510b80220582884c5b50342441e0cf82b2a20b092c02880cb014e19343b1869f04dd1d3e3b5874f0b4d440e16882b2a20301440fc803300c943fe05c90fb816e161a81fc05100ce40fc31c50f5816e17cc0d78220a1e700bc04250f1826a03240fe8243001d43a65e98c48a1c702145ce50df805e00c45ce817117714376028803506a2019a868c2ef04dd431e25d83daa0cb02e405b901d8a3a162a007c05120ca1c5c34781e7001e001480e506580a219043349064a1770f047f750b980a204d408d5097815602dc13d50338772029a816c015014e40b43134c2f8be640cc6174bd383762f4a33dc18d00fe19ea36ac7530da941e636086e2a09b0bdc13d50218be608bc10e46bf84aa161a33dc2db02be1afc38b867a987341e40534c33809208cc600c1bb03b12f5632780a697a717cc116821e976b0bdc1594bb385420c025d8c63d0c912d4607481168d6717cc0cc85a984a60baa14cc5bf21bd054614c8fff00be16d42d481510d66066412c90b8946f3f94076817e912b099417a4881809601240bf484985a60bc241dc24f04411ace15986178be643ba2f3c0fb02a505467ff85b502a242ec15645a9853216a42f0cfff03363fb22d4c6170b520adc176805100be0a647ff891d0b6a179c2f98fe501c203b42f08897108620ec44a8281109221d45da8a37022e220484d86b3181d28de0c981911fae0b0c3bc86b58ed61ad2440c0310502171402886610ec618e4033853d21be1d5c3b586b5058d21d602880c9030a4082428d05f0d01212630b85a90532178441d85f310863ffc48e85e70bfa21245ee830104060b44851484985323ffc2da86b385ee0acc128904c8bc33f940768fff0bc116a630b82991ffe16d42fe8303055a42ec0cc90dd0b5217868638bb102762f522d4c5b505323ffc156902504a60abc48e901f004a07d42f985a905a2017c2f385fd112e210c41d828105861acc3bb8755109222542f085470a86214444481d1187121262e290df040e30ca30bc299123a2d4451b88490c2e0bc410190f51075185e2f888750be6210c44b86010bce17f436286cd0ed61b3c35a877f0586166430b8493092a133c4404b5180be3ffc5ac4299923a17f414c8bf316a22fb45d98b5d03fa2fd45f882a1054a2fdc1808bd3026a28da5d9cb5121e22ecc3008059008642cc0bd4b51a1e22ecc14c812d17e6049c5e9909700a6046c33087630c722d445ae8c0121f600d45fc4b51829e2fd214cd0f1176616cc14c80590086036c0398a13829210e214ccb5d1426434450985b505322f4c15682b517da04d44494299942643c45d990e321d2094414c8bed0282300214cc5f31086225c8788b51123a16d41558bf1056e07e410088951076437c1408fd5053143a648e860121e62fc40fc8bef02f6035c87450f3854a2fd2869c6f520131b043254a378be643ca509ca130be616cc129900905d5284e8788bb3123a18042d485b50b662fdc50990fd05562fc486981f901d6052c5f7804b0856044a509cc010c0217f42f980df17fe2fb426a84bd14262ca41698a36a1fb094413d50fb8196019c1a18bfaa1f303ec0bc50f78eb21b1a87ac5e70be6225c421884905a6428a879c89710860b4c42450f181f618040bc50ef8382095c11050ed809205f2875cfff1fd943a611b8278a1cf175c872c5fb0eae1dac3b45021834e408434046958e961a525f4c5b308692d665ac8be8983f1d1c3294b59983e2f540a08b58983f04e409b8b6097d32fa460f81351705438e2fe814b05fd17662df83f9089211d42ec43f587ea1302870c1f71869437e2e685d6a1bb17c42f9816f0c02)) (q (ReplayFast.packedGroup 6 0x32c41b78007204208745d48223011132c61c38cb0a0130144003806903f22f4c61e467780fe01441d8833f0cee1afc2f09093194e063c80450938cee1afc2f0833f076201fc028818d2013029c32887530dba338e193832d060a0c2c8ad909319a519de19f83b100fe014433b8ca718aa063c8048cad0bc21454671500981760ec40ae807f0796327c18588cb174f446c88e48cb8db61d94374836f07161b8e8108ba68cef0ec403f8051031a1b8c2f080a70ca21d4c36e864f0eca19dc0c6833f0762057403f805122160c9a371c3cb031a02ec19f83b100fe01442f986a1014e0924882830b204208741938b9d04461b8c1c5900922451a8602886510ea61b74193818d00fe0c2c882415d894617cc5f486a102ba02fc06480cb019a3054607825305d6307417b83c522ad05760ae88cb0b6610e41518c88a05742f46564ca5a0561982622c5f109662e6630085fd09a9232e0ae86a1193905765cc86a100fe0144622815d226a32b482783bf18de329460a82470686060c0a08379814e193432887630ea618e436e8067000e0c9a0aecc4517321a8403f80510b6217cc1bc8cad0a4e0efc62c8bad0dba1d4c32880a7030605746078c0b0a2a07f4465437997320de48889133076e1a840ad86010b0e09846509055193d44ce5cc86a122660d0c85e8ca4a26731145cc807f00a244cc053864d0ca21d8c3a986390dba0c9c18280070616456c0348c7703fa317a899c6a10306161c1308c1486f3185c19f83b1188a17c45f484a3173212cc25a86a100fe01448848cad175a44cc0ae80a7229a0de2899d13322a5311630b8c44a25b035c8a1512b84a644aa622c6a117321afc65683bf00fe128c8a8915900a2316436e87530ca2029c0c1815b0c0231148a04c59877e014462c83050616456c849912d0659456e2f88382a2b317cc120824b0bc20bac63082f701be455e81280bc98b30efc62c51518d422e6435f8cad22a2455c0288b9917d217c425184b3096a1a8435f8cad067e454a8abc5f10be6424c8aac383005220ea8a9c3bf22520cb21bcc3bf0be2193432887630ea61bc436e83d7064e0cb41c2830506f2424a8a8c33f0d422e6435f8cad077e17c45f484a3096612d4028830b064e44a636c87630de20f6a5ccc6a117d216c41e68cad173232748948c75209e317429381fd229f246448e8577124544a625180bb0be61a848948b998d422fa41e68cad078a16c45cc8ca1229e31e48278c610a4e14540fe8918a29f128c05d85f30d422fa41e28b9919420bac17b8c8ea29b19443a986dd22930cfc0289148a297029c32887530dba0cfc8a4c30b064d2e6630b8be9079a2e643508cad07920eb405d85b10be6149c10e822318ca0574899909d8be62862632cbad00fe01446328c7718be07f47fc4bad848e092c6264b998c2e1a845f483cd195a0f241e285b10a4e2eb484e91492042452c0c18b98a29318042ff808307160e9c8a4509d8be642728a4c5f313f627fc2bb89f8975b0eb403f815d22922eb4810914b8d422fa41e68cad075a2e6c5ce51498d422fa41e68cad07920eb462f8b9b84962e6a5d6c02f06160e2c04386490ea61b745d65147878a32fa350c6a1019203040659141181d450e02e8251017945068108b98996b0d0c19c8cb4a25b0d0c6665125817609e284ed0931431332e1e6913499770f141e68cda975b01448a146a1831a2fa403f85f10be6332c1e4837f07060e14014912d0c2e444c110821f049e088c5d68cc918ba31d465883b503fa00d484e86a1228d2eb61df83b119762eb489280351762022282ad05502f544b62f883c907060c1401482d100a217cc30b91130442178412780a70c9a19443b187530c721b748928c59225a317262cc051064e0cbc19c851518b1332e5f48ccb0d0e185c8a05143867e0c9a8a0d141049a06345cd9143031a01fc62e824d00a2029c896c6510ea61a2c32687630d3e093402885f318ea07f48969147849a09aa8a2c1fd04d5450e126807f031a014405386510ea61a2c36e8c6518be424c63b81fd03d2004c1974c6580fe014405386510ea61b7418590e318ca0c9a897c64d0ec618e402885f3044206ec6148033040601a4632c34318c9438e1858051014e19443a986dd225d2e6e03f8051014e17cc1278bd3204208741108223035e2e6c32687630c8a01fc61e8ba9006602125cdc07f00a2029c32687630c8a2e6c01990e321e7014428a81f920012e6e32687630c8a01fc8798b9aa2832fa46658cd30d0e185c16885e1031a01fc02880a70ca21d4c36e8cc922770c2c6708051064d43a632887530d16185c63482d10bc2014487481f90362079a665c3cd199644d612f8586999744d489f913b199632f41d7910d197d332e1db83b1221a332a89fc2450492313289dd135079a063403f8051014e19443a986dd0d1644ec89c913d80a217cc62e8c7504b608840fe81af03d144ee1e68051220a0c2c19791398a1a44de12d858aa20b44348825135879a1afa899c5f3144215dc50d513187020e141ec5021849e4082649c4a30be6094c64982eaa0f7029c32887530dba41ea897c515065d44b6111821f035e079a895d1271839416682c8c50a253327417582f71911449e2f883c301be445e88b8382995b3f8c656512580a231a46648c83197607f401a833900d1448e01780888cab) (ReplayFast.packedGroup 6 0x18e2601c3c70d7d2fae0ae84a30be217cc47f8bf6975b057425185f10be62e9e47f8bfa9207057425185f10be62ff447fd07102dd23f60c8819517d63ffc60146d9a23619de02880810c5e44720aec15d01960324607815d018203248a0464f81960324607418f879a2fa20aec15d0c9e19dc0c786d91fc6413c37890a503fa23f20c7c677031e193c0ae86d90de223fc468c5f10bfa32b430b8c69060230940fe82ef11a123fe1df8cda8de341ac64146d98cee1a861d691088cef193c0ae86a10db21bc47f1904f0cee23f62f885b1120623fc2bb852711f91bc6350818f0db2098486284a30be60bac17680510c2e40441108c61044606bc0fe82431f491b6630b86d9193a1b6462e86d9174e01fc02886f10bc2029c32687630d3e1a840ae85f103fa18ac66489030be217cc2bb8a0d05a609ba36cc6f1174e01fc02885e1014e19443a986dd0d421b646348c59017644ba36cc6f1174e178436c85b10a4e0574374807f00a2029c32887530dba338236cc6f1174e178435085f301761b641104ba7831a060c60a46f1a21a1a840c785f318c23284124825b0442063436cc1af0db11a86327815d0d421bc463a904f189a320c2f885b10a2a149c47e81f904b230ba378c6a105a2063c3278c790aea0f1c81546a18c9e31d43278c6f031a01fc02886a11906093405386510ea61b740c7815d0c2e320c63c8ba7078a3162350c18f0c9e443463c418f831e0ed41d883af1992444c65e467783fa41620c7c617031e1a840ae86768db301fc02880a70ca21d4c34581fd03cd19de2d886f11991063e3508677031e0a84644418f8c9e31d485e807f079a317466281fd031e411a33bc6170d424424327807f00a202ec1e6867718ba327412480a70ca21d4c345911b22791a860ae85b10db21a848278fe30de3149c37446a18c2e1b64350815d00fe01442d885e10a4e2eb437880a6975b19443a986dd18792e9e2d885270be231bc6268c8318fa184428a8b0c8db34424350c61702ba16c435085270db21bc60c68cad0dd317c458b8b0f0aee2c2236cc64f0d421b642f08bad1fc51b6632780bb0be61a8410e8221044600a403f8051014e193432887630ea61bc436e86d918ca44ec66946d9867e17c489846a18176193c25180510be60f3435080a1031e19dc6338c7d05d607f417680bb0be6088410e81af04463e92350c5f301761a841e5833f0c9e01fc028822103761ba460c824318be30a4019820300d218e43b186d9174d306605d864f00a2313463b8c2f061600cc0fc8ba980d22e9631c87630db20c9a374c0bb0be6128c17582ed043a088c1e58051014e19443a986dd0d161ba42c18ffb0a1a07f488e8c5e8dd302ec6268c2f03f241ba350c3cb01760cfc327807f00a217cc11081bb0d4231546378c35048607f401990f48d430cfc327807f00a244fc35080a68c9f185c3274677831a063c653464f8946193c33b83ad0dd21afc1298fe3077e32fc89386868dd30eb41e783b1188a442a33bc6e90cee193c2f9825309460bac17b9025191e037c05e46e98cee193c251815d0c0217c42fe83cf188a13443748c0b18ce2e6e25d8afa8dd31ba412982d11736161c6564b9b974a0f3c25182530be60bac17686010bfa13445cd8c92974b128c12985f305d60bdc6094b9b80fe014412580a70c9a1d8c378867d02ba17c425d8aff15f206b42bb862b00c6431a33bc64f0946094c2f982eb05ee19dc0c18c128cef19dc3278fe30be6094c25182eb05ee2e6c62846778946193c12985f305d60bdc1e38c8f0c9e17cc12984a305d60bdc33b8c888dd3063c0c18c208cef193c1e585f304a6128c17582f72236322c185911d0be6094c25182eb05ee057403f86db0eca1ba41b7838b20422e92327cc1902ba193c35f8c9d195a31542f885b11751193e3278c19194231540ae85f10b620f1c64e85270cee32b260cc64f18320eb435f8cc319b7056c300868720aa32fa661c4a3077e1a1c66d824f224d30665f4864f2126063403f805109461afc2f080a70ca21d4c36e8ce118b219343b1867d0be212cc25a8c191986338e0a081a899c301446648ce119c5424e0ae85f10b620f141e68cbb228e31845d4c5270ced232e06f8cb08cef1454584464f9752193c62a8677094617c446584b30d7e12d464e833f225230f2465c15d00fe0f341e48c9d195a327c28a830b11964472804c6db0eca1ba2327c64f17530eb41d883b50d7e3322327c6770c9e1afc2f08ba89963093c05e4ba98be2128c35f807f031a014405386510ea61b7461e864d0ec61bc425984b519860d541eb838517520dfc65e4ba9871640845d44c3d80a20cfc671464f831a19dc03f8051079a0f242f080a70ca21d4c36e864f18ba452462f464f80fe063402880a70c9e1d94374864d0ec619141e480bb02ba17cc61e833f212632f261ec07f031a0144053864f0eca1ba432687630c720f341e4815d187a32f4658900906dd30f603f818d00a2029c32887530dba43a428a8bd31fda44740fc8c3e8cef19dc61e8c9ca2170ecc6624c3d987a19dc0ae86bf0be233146648611162d441602880a70c9a1d8c31c8069000a400261ec677193a19dc028815d220a05742f88cc518ba33243088bd3187a07e44815105831a0eb405d807f0be60f2c65e8c5d0492029c326864f0ec61d9432286e92127))) (q (q (ReplayFast.packedGroup 6 0x3fc434187470ca642c40534625875a1892251cc1b031a01fc85d80a70c9a1d8c33e81ab097233320d7c5fd02ba0c040c781af094240342518c1302322d8402080590b66198421c44a3a27e0bbc2518c690ca316c4293905c8947033c177818d00fe17c402a84a30776029c32687630cfa3fcc312c0550be602ec1e2821d044608cc8318ffb03ee3102251c055019e0bbc0c6807f0be2128c2598ff10d061d1c32980a7076e3322251c0550be602ec65d821d044608cc7fa81f7189112862fe815d0602063c8068665023217c45c68b611efe2e141778611146906be89f8c4d181e1bc464181af0b6610e408c8b6d008201643308c6c835f01540c6807f1742030c05386510ea61b7483e41a3a27e063403f85f10b6a115c3088625146a0acc0a6887b034a068c25080a7183e1c520c7c5f304b608840dd821d0446057489f818d00fe063c62f8c77187e306c02a81f705de033c3508ffa831f057412d90b70bfe096c2f9821d044206ec11f81af0042088c89f818d00fe0464350818f079a02f406a869f16d9063e2fe8301227e063403f86010be21a3c34f80d5017a0f1c268907f09463184605818f18cd128e03f818d227e128c32887530d16446c0f7469f82322da45b0909b215601541778ffa8d1f046430085f10bfa17cc5b68c0f18fa035422b80bd078e134463c84bb1456282c1698afe8c9f16c41ae864e8d0f194c0534665808201642da8625056619860a690b28c9f148c2c046258b6a0aaa251c4a318f2307466b80cf2065128e1d780a701a60344607418f85de115c25d8a2a82bf03940af415d8b6a0acc09585b50566057408c8b5d0be6093c11084a317e905760ae86e317a630d401c8c5500aa063c8668cad193e01fc2f9824f044206bc64e830b0a2a18945ef80e9002a189c3b286db20ed189608c8b750be6093c11085b50c49128e06d84a282bb063403f85b50566063c343907f0be6093c1108021043a088c8108bd30b6a2fa42f0815d0c4b036c25182aa8bc3037c1e280bc831f063c35f415d823205745be44a38042006c84f415d82322da45bf8b6516a6092401c838b018e30e40444073829201ca0a8c4bb093d046630b8119094617c42f9866102a2178404c80a10232057425180510be62fc45f981fd20220964110822305d606bc82445e18bc2193c30b86248c9f046425180c9019a44ac32746258bc2128c2f885f30cca05bc013838301761892332c5e102a204640ae85b117e22fec5f981fd22263f8c29383bf0a2a1eac82345e18c2e04642da85e10cca3ffc32786b305ee0aba332c0c902ba2fb22f0c119094617c42f985e10cc341cc0b746258be217cc25188fe8bc3054408c82d102ba2fcc5fe8bf10bc20eb41dd902a8bc307f40ae8bfd0102411c08c41518232057425185b50be6094c17582f721b20aba08cc1510232185c62a42d9876e327208cc15d02a2436c08c818518290466312815118de057486d8bf70be217cc251816f01da2f14098864f20ea18e43b1866101c2014408c41518c2e0544312815d00a20b6404c80a311fa0f248ad8fe1060a3ffc5fc8bf317f62fc465a803503fa2ea216cc625227e17c40ae84a30be60b6463a8bfb18ba032c7ff816f03fa03b436c42d98c4a05442f884a30be616cc16c8fff02de009c1c183c908790b6689f911302ba01446028bf317e242441df80cb03fa2fe419c91050c5a002c0f441518c2e0b645d28fff02a206445f141518c4a1a3c16c85e1174a17c42f984a302de03b43278fff02a2240c63a41518d1e178431282d9174a05740a886650de20eec1b688d08ccb432c11180810be217cc251816f01da03843278fff00a2029c32686510ec61d4c32286390cca2eb434f90df17b62ee40428131173a019411990be8d3f020402880a70c9a1d8c34f822322892eb60288bdd215a2ef216cc61705b12e9e17781a685b3189434785e1172e16c4293868702ba30145fe8bf10a2a2e9c84e82d916892e9e040815d17e6032c87146d997c61b645e44b979ffe3f82481cc5f17ca2f2c0fe86d98262003a347d1090c4a0f34875815d079a23f41e38c25075a01445f98bfd17fe2fec122808122951896312824f17d5189630b868f0c4a128c5d2824f12051a3e31285f10be6455436c85e10b661a3c7ff84388d1f1a1c0ae8051180a2fc45fe851506162f4c1978bef0dc206c40fc87170d1e07a2481c6010be217cc61446258c2e05743128b970176128c2f885f312062e9a5cbc0bb02ba128c2f885f3078a23fc5ff49038c4a02ec0ae84a30b662e5c8938902972f057447e86d90bc216d45cb8fff05652e5e1d680bb02ba17cc6028bf117fa02045e9902104422fbc5cb81af018243ca312c62501762eb25d2c15d17f5189605d86d9094617c42f988ff0c2e0574602824d067e03341d68bf10a2a05740288bd320422fbc5cb81f90c491b660ae84a30c0217c42f982551806309436c8bf7194205bc00f80ed1842057486d8bf70be217cc251816f01da2f1409890c900a20eb41e58c9f193a0c2c5d246d984aa161c601815d0b660f3461786d91207240c5ff4c2f84aa2eb2481cfff08791b6630b83cb04aa240c12a84a30be217cc47f815d079a23f41d68c03184a09545f882490db130a60b7801f01da308661080bc984b03240668c1c9843035c0bf4ba5867e2e940334c19a062) (ReplayFast.packedGroup 6 0x30762e481de9837122c0bf4c15806a0ce41948c139832019a607cc0f1dea0d3c7774c0f86720d0c7784c0b9b7614546d9458584aa0f1c2c24c03895e10142344bff8ae20ea25fcc0af015a161a269c50f0af91336269860709992fde0c890a897eb101423f84a508d12fce063803b072202225f7c27901760fba3a9c0590ea52fb606f827897d7123c3074be984a60bdc5ee4be587fa10aa51ac23b14692f8e0208237012e12440bc4bdf87f211625a9c1b116a644025eec0df04f52f6e02d819d01792ec65d8808697a7036c5b0c04316c12f2e239862897930534288427584aa09d25e2c2e101792ef612981a10bc12e5e0d08b9697730ff47e04bad897a0f5a5d4c307064d2e960d480871743191c33f4b9d88fa17ea5cdc1e900260ca25b4c3cd16d12e5e1308f96971b19743244b8985020b025c2c6bf0bc60b025c1c391010d2dfe09e8db696fb12f40d4423d847a183a5bdd05f0db91d463a886388caf1b9c32b863920f201a4003832690a321448544b758d2241e41954b718dce40a25b6c6e722312da6130858896cb10740824b61829e40ea5aec02103b12d4e31c903d03cd2d461838328946b0e8c04b4a2b9f3613ea505d0530db91d4682987509207417c85448ff8bf61b3417948fd80ca406c36e48d18c7221ee82990a88fb7010c81d47ab826a1b723bbd08106511dce02a90008ee317a47f3476f8186422a3b6c0811fdd19de1db86768c5b015c316476b8766431a3b4c24521a11d962f4908c8ec717a47ae475b8be63eaa08bc185022d1d4e06d90068ea30614847474d830a43c23a5c3b1223d1d262f790a28e8f012c0ec406980a201a2032c05100c9019e028806680d70144035455d8bd615722adc5eb0ab5155e2f585568aab17ac2aa445d8bda117222cc5ed08b113e62e084f889f7170427d41e780aa079a044c07d0111058603f816082c701fc0b1432b80ae0caa194c0570651021603e8084864f015c193432f80ae0cba196c057065907ae02a81ea83df01540f741e980aa07a20f6c05503d90476029811c8237014c08d436f81020dba043c07d010d0a5e2e28296852b171414a429b8b8a0a6a212c5c3084910a62e18428884f170c21344238b86108a149c5c50525175e2df85d68c2717a430942c18bde0b0222fc5ed08bd116e2f6845a8e8317b47b242c78bde0b1a162c5ef05890b0e2f782c28bb716fc2ed44218b86108230ac5e90c2918662f4861889fb170427e44f58b8213d227bc5c109ed01ce02d80728e531d6c3a8466f8eb619ba390c75b0e511bc63b586f08dd71dac37546998ed61a6200ac75300291c163a987048cbb1d4c32e46e78ec61f6a311c7630c451b3e3b186e68d9b1b3c36646bb8d9e1aea358c6cf0d611a76367869c8d2f1b3c34b46738d9e19ca38fc7210e3d1c3e390870e8dff1c8437f46ef8e421bba39dc74b0e811cd63a587348ddb1d2c376472b8e961caa2d3c7770b4d1cc63bb873a8deb1ddc39846c18d821bd236bc6c10dad1c5e38b87488e731c5c39c46838e8e1a0a313c7650c4d1b4e3b286d28bf71dcc2fd47158ee217ea378c7690bf51b8e3b785fa8c531db42fd45a78e9a169a00ac6290029189e31380148c47188c00a46dd81d2014c822415f8306057a36cc0d5008240ea35fc5c5219d14162e4850483eb01740fa42cf8be60b3a2efc5c70bbd11ae2f8846a88db17c4236446f8be211ba234c5f108d101d602c807480f7016403d45038b92140a285c5c90a15141e2e485068a13172428444338b9610ca217c5cb085d10ae2e5842a8863172c218407780b201da2f2c5c70bc91ace0228f868d4303747c6469f82322e3234dc11917051a3e08c8b7e8d1704645bd467582322d92332c119171119862b6860e82bf01fc0af46538d5a19463a5869a8c9f032c83a4269848a033c17782688c9b187c7b5418d831a01545a8462b8966101423746258322003a288c0451f4d01ce0218072844b1d8c33a403980fa031411280390109029e5cb80a6822f038c09781168947035c13d44a18336178216cc11916e1068e0e88f72814f185c053418f8372077a0aec11f01f105460938438814f029c5fe815d17ee44fc5f985fd06022fb417781510ca230120a8cbf717e205441db8bfa82a30204067818700aa0bbc2f9905704463dd2053c18f02ba327c03f8c150306029c8668151094204645ba81a305b112866568c6f019e060c62a824300aa01fc65581ff0a2218aa16ccc6f182a033c62a8055048617cc16c821d0442088c0dd90e11ff10b6605b80bb1889054664f811916ea329c22b8151034632b42d885210dd1068e06e80590bfe17cc1ae8f8d00ee006c020823f043d05466538c150c0217c42fe8ca109a22e6a053cc6f182a315408c8b75014e054425082d902322dd406e81af186a06c40d183cd019e060c121805500fe44e480041af80b206ba250c3cd0c9d06be0228076834704645ba805903ee01dc0228c3482a30f3487d8c44814f443460a818300fe31bc06780550486329c1dc80a70ca61d1c38a845702a232820c7c18f02ba44fc2da81af0346317c63b8c1b00aa0bbc06784a3220e333a0d1c1af0b6a441c2fe815d0602063c08c84a116da313460786f1190631f402a81a2835f05740c7913f031a01fc2f881af18be31dc6698c1b00aa0bbc06784a3199e403404186250966)) (q (ReplayFast.packedGroup 6 0x1ec47a1805b0992464473c47b19db6132476c462580ba189476b84c919f5189612181fd234a032c312874d1ced18961ac81390c4a186c3d987750f61469602d8e3d1c7e0d542648e3aa33f01648cf91a51abe35741a38d50a34b01648d28d670666355a8d2c05923470cec19a8d548eeb1dd414c519f866202d4054919f07dd35866b083351ab1467e7d29025233e01645c091a196f20cd45bb519f9fc23e0c0598021218f15c410d50a587fa3daa7f0c05b1fc1358e00f80171ac539b605980a904f1358e2e5811299db358c1c78cec9c0b05b48a44dff88ea42926fdd0c721ad34ce735833f1cd933f62cc829499f7017476a8d331da506de02c81b719fa38141a78dfa836f06dc19c83431bfd06de02c81b7066a33ea0dbc0591a0106d60db81b50b4d467636f90831f42422400490a8a33712d47d2519989b6158427b519789ca14126a0c5b7087134de6a08d36a32b15442a784e50a111dbe03f876ea327092400751918e9a39028c7c6a9053546362468432a3170ce4784514d866245326e3c1351b8d373602d8e15026237328c4c5cd0c25461e1248ff0a30b15c404a83aa8c5f18bc197518385a63f5a8c0c30b06dd45fe3ab917d8d520a4a8bdc1d10d7d433686685daa2f3074c2b484fc971b021c5c68104a2ef45d46a24ffb9ff6019a60fc479098100160098005183d436e2b490daa2eb0cfc1a58f06a2e718e48188326a2e3077c8b7c56f0c1d45b60808428982b0c1c60a4d3380ba016419d83551a6545ae02d8438a2d307dc0fc8d3ea2cf42fc1494e2980ba016c02c8d351c5204d472e4dc180ba016c02c91671a1204fc6e0516780ba016409c813319ed41be02d906e9df72f7477d4fa5a04a02d4058805b0966101421c47199f4a1c628b2c2f122c71b343bf4d4183ee35028b0c48502da05e28afc0b3015209ea3e0c1cd03a21f028aec4850c1d456684d90d6a2af07f40fc8e86a2ab15bc285515380ba437a8a8c1fd1dc1453605a80a907e518b631681e8a29708848a4c289059d451e242817ea28b0c1c19a8326a283092c0f4513f8226123c215513d865202940f4513b8082035403a446388c605ba89cc407061e16f2899c1910239300e2418373180544c606a8076a25f05ec60d80ed02dd44ae39d870ca24f017405e51238be6183a88fc56b0729446e1fe85bca233187c3075111808601e2669c54d0bbd1c0618e8701084a16842d284fb217e0a52380c6fd0e021cac3588cd2a21b168c14b510b863a441e26d84f4a20b165c2cc909e89a3122c26850fb880a10f2879c5990bad3f8e7f182610b0543c62e685d4a1d718340bd8179008e025a86ec4e521b943a6239849508b106fe2e281bea1c734bc75e90e186723afa86fc4e50a4543762a28502a1b7073c27e41c58c3a071286cd001098143461f184d4a19f1bfc21043a789220e9a866c7570d52435a428c8510359432614a90c78d621d847de50c589ee42fe39586aca17703ec0be41bf837e1afa85bc7570d521afa859c4db09ed42c61b58554a15b0dac22c50ab888642961fc8422a1470dac2ad509f8846427614a909b8d621c02849c6e30e5613d2848c4e50b79423e6308556a11b17bc378508b85023efa83fc49508b541f6202846e9917322c3145077999a108283ac25720e707040fa48d191a24372838c25120b941be1fe8438838f071c835c1c90b79418e384871b098141760dc81f4a0b7037c1f8462380aa06c431150598a2a0cb282ac249032a4222827c1390235412606b822f012d411e2e88614a08b093c13c4219849e08b40dd8218a06714dc53b502b8a6214ac53947758eea1d52814cf710bad409602d843aa043136c27d501387160e1c6bf4c1398260c9a808cd87027235ba60ccc19065940360258112a00f0fe47bc50018e3e1c525b2c03d16c93ffe12c80bc8cb70d3c20e865b00cd03a607180e91ae1196e32d810481eb03d40b74ffb8c4e18ea7fcc05320453fd627585bc9fe70efc28783289fe3061482d811a9fdf1654309427d81ae025a13bc27d015a09da7f3cfb50d8d3f06248809502fd3eae4f68fa7917a14e44ed4bbd977a0c0a7d2cf590c252ef65de84d49f2f136427b4f8d89b2404a7c3c4c10e3e1df27bfc61d0c1d3dae243842a9ecb17342ec4f5d8a92177a778ccad085536ce1ff842a99c303641f84cdb8c3a0aec7c44cd78e421cfa669c2970b4613ea667c0d9012d333637f87149993125423984c0998b15846224cc38df21c9c27a85a1084132fe16982c4997b120c04a816d02f932ee1fe842e996b1b8c39d855a995b16dc2814cab890e10ca35bc6b71f6a435a653c1270559328616882ce992712146494c9f8e3612fa64ec127086d324e0b6846a991f125422e4c8b8df6108a644c5cd1f79320e12c82ea98fb120c2e4866098f306942624c6f98de0a5263bc111086131d627484e7005531be2cc8fbc98db0f3c25f4c698882108c07d817e98cf05b4632c40508d530e623a8c3898c31cec3714c5f8bf6164c7de4c5d8ece0a0485082c698b343942ea4c558dda1c32626c281058d31260dd821a988b020461e4c41a1ca3ef261fc70b0eb23ef261ec4db0ab530e61fc845e8017015437090832016422400581e8986b02041dd86e6985f00640ec4c29890611ba5d0c1a717420212612cf8f06fd308602581de983f0ca460ccc1900d1) (q (ReplayFast.packedGroup 6 0x38fe2b0910a9c7b172c88d4e3b877e4162699c52b20652e0e0638b82806f00dc0424c8f88e6323a3b5c0d10ed51da606787688ec716fc3b14c6788e63e422c1c19b0b05301601b919e97fb12448c24bfb8ac240825f8c48518cd28d606c8a34822f014c08b461780fe02045fe8bfb0c2e2fc48898c050b6234ca231c19b08c51e1628d87849c6f186c7c44e27808244c26b2cd65012e006c00e821b01760df270ac5150c5937362d0845e9b2f01fc6264d65815a02bc10d802906f9311640c8c450f99356e1e68d4f84b602f2699c5150a4e2052622c5c5188a17ac2af87c50dc601f43288229039a1eba622c5eb0abe15bc4088c61188934c62f485ed100934660e982289a1f150c2ef4d0d8b8a3182677c2890555304e29781cf0ad23e5a106c20d1f2e1c9c3494379804a00640ef41eb86f200040068c12800b00140f54c0f8b760aba5fbc30706552fce1e591368c5b00143164be1863e40825d0cba11666159c55b4ba18ac615845554b5d950615ac4ab4a71890e10c2481c88b10be0c7c435485189ca147a3d4c0db04f51e9e53a902b14e1118e07b84628f3301041ae91308f2b06c412481e68f2313b4015478d83823eb22c1c3c908ca12ca2c0c5810176160a3c2c5ab0b6216dc0e1878184a207d2369c347072200ec06383b1060e451436d90830da61bcc191844307ad1d4618383b117e6192484183268e8f159c27a43138a2a4502027c05b009e0c4c3a38343067238da3a3c05b00b2344419a8d0c8d1712440bf464f88ea0fe4210411987f20462311c6131eb63ef2271c0371749131e07d8caa874340042624285830a21420dac0c31741062e7d1832e82331be4210404f898e04641d0813106260ce4018834301c603ec02e805b00b2013c0a987811cee188c65584a50f221e8c3ca85c307f217a423a84210dee1c1c22c845b076e0c2c0c590a90cc619ac81b862720f20cbc2e884e3036a169c72e828502bd188e189834306723d0a263c331016a02a41f983a10e8e0c4a1d0c31300b20e8419d83351aaa04641d0831302660cd407180fb00b601640a98d19030a42a4331866b20be191c83c8681098e0cd419880b50166017402c8d310c461e6428a85891ab5188e05a80a900b2143419783ef000e0c2c1c2919f1aa60e7c67444c7813a41bc3c8843f03510e8608c80e3062603ec02d8059098e346c0a9818507420ec41db8d672152359483786630f22191c6ab8319007a1e348cf839f19dd0e862638059023203ec02d81531a360e843c0818500b2038c05980a9009e188c81180c3019e33bc69f822f04f1188e02e80591a6a090c1248d3f1dea353a263c059023204bc68d43a180b20e841898ed51a910e86189833906863c2a18ac19321510c4e687811900ba131c7308e5b062a397c1898e6d04760e8411b8e5303f202a460b80590d160cc405a8efb0f4e122c1f687a907a239d21d0ce6d0476305c02c868b1df60e84311431380b63854071805d1cb603ec6e68031009e365c03e80c10c9e1924042808704462d747299101036218ec31383131cd5193e02d8e1501c603ec6e6905f17ee399c5f486239cd60d2c73a43158232131c687805b1c2a038c07d8dcd00ba396c32786390c76405432380cb006204143a88e751cd60c6418a80871b2e30cc729862301021e141cf8e728ea30f3c1a58d32898f343c02d84c712061d440c28e3b06aa38f23a8cd0f023204ec02e805b17c23b4c71d8ef301c61d425f0cd0f023204ec064805d0696466c0d486810c7a3bbc3278ed0920704646878be106aa240c02d8e3c97c3131c687811900b638ec481c0e322be0bb443a47518ea2193a263c903030a016c0c48e3f17c2046402c868b01f60cc48a68f83098e3e2c0bf4903866202d405483f31a1e04648d286810c7a04ec02e805b181e389c0718902981f04ec07d8331016a02a432783ef016602a47e08279181d2d7600b8b5ca34b12d46878119027603240d44d0f80b204646878d5ea33f030c0434d0f9a1e016420e8d509a1f016402d8d0f026603ec0a98cbb0f21464632e8678a18f0e3c0434b8d806e030c5c650258b6e10c27c5c0b501520e8c1f74f5180ba148a7a6c4e50a053ce63ae85da884b1be42124efba2be3be617c860e9def06c40f34ef585ee457a76dc05b1f253b5e358829a9dab0d0c19a8d428233046473bc493204938d62eb8fd5052933ee06581fd04861b9c7fc8639000601925a9c341069a35423d8c7b11e6e0d6479d47b1869e0d447a741b786720d141a18f4482333e948cf81b7067e0ce41a181191e86131c79e41199f4a467c08c81b6899342fc27e411986720d0c65984c90e8e046419880b5016602a4010860f218e0fba3a3c3430672189619f8f3c836f467c0db8625069e0d5479a46259e920d2c79b41b7a33e016c3d88e3d1f4a06dc3128e77026a0324660805d1daa131c2648119233600845a991011d5a1d1c8b78c2096a7016c71e8e77030a04d4064805d1daa02cc31f8683035a0bb45ee874d1de91ece0fc8b528f63467c1a78fa50c4a131c2648119066202d405980a907de39ac65787b1181e3e2c13c47b180b638d402e874d1da118967a6834f1e711326059861f0c4a1ec43d984c917ba3bda3d9d15f1de60d5477a47b18c3e02cc19f83430f6213248af8ef88f633bec7a8462580ba189419f83390686) (ReplayFast.packedGroup 6 0x4af612f8522a57715b486e52b98b9215b492c52b788e617ac3b387070dc61cec874d0e90b42156a22fc15b08bd2c4e2f485ed162542ee2e286290dc63ed432882970452020c85d52498bda492295ac6f10d8a0bd2959c5290a0d4ac623c8473158d36ce16e921c890312046d952af956e15ac4c152ad82b6482a955cb330ad2260a954c60d08554a9e14c92a59ee61d5c2d1917ca54716648b352a18e1e159c38a529f81f610ca94ec9870ad22cda94dd0bf1f2d49fe2f9927ea50307349404a9388f611cc549529983a60744454529783a648da94ad29508ee11cc552529595fa11ec54c52939f6a4432948c49524954a3e27685bca517074c0e888b087eb06941fa52858b6e4a127d4cfa9059d2a6e945847308f62a6a946c5bf18814a2e553847715fd4a261e884bea50f2a7423b8af4914f074c453528583e2149a62cc5bf18b14a0e1a9834d06823cd2940c5cd23dd0fd61fa8fbca4ff0a2471e527d839e47ca93dcf710ba946167de81cb23092ad62e685cf156949e60e68904a46f48ac5fd50c58ac248da590d0c505351dee597921116411c2e24a870b0ef6323c93bcfd702b6328293ac577242240148235273959a11dc54752718b8e17cc14485bca0ab415410d52538ac2494a937c5c50de118ce31985d6a4db17ac5668ad9151e2b9c52f84730ac6173c22591f8a05315848149106a4d74844802924aa4d31cac60952678ad21bc2867d107219e1cb2450c1d303a22282932c30d08693f6e2488fdaa4c711d423e8a92a4c33e6c883525f88ea48a292ec47508fa269a92dc1010845415627490548c63496c2e18b1313d6261c5a68b290bda15a40e984410c61490e3589242a4b711d423c8af8a4b317cc7bd525788ea11f454d52558e421b1a929c4db03a213da928c1d10e01493e2b28714a49b1df4925c5770ba2184a924c3f920ed491e18f8cc2a48b110491452438b320a4a920c47508f2270a91fc47508fa11e4548523d88ea11e457f523b820246da91cc1d323e548de2b2893ca46b16ac28f5233839a23ba918c7390dc14806900872ca45f0a2416e82b70f1a0aaa916c1d1116548ae85f829aa45317a42e691f8a44f14e447b43a1834a0e82912c5b90eb5488e36688948cdf1b1c3378146a443101421a50778b8641da906c5f32419487e7de87570e4e1aa45fd841f053548360b6920ca43b1e34677521ba36a0a5a4f1c9f10aee278a71fc5371c7d486620e8bfaa42f170c73b4ed79dae17ea90ac6e30e764842909c1d30535481e2b09206a42313842bb8554a41f15942b18926a41b11ac2d6860ea4170a2416e82ce95532aa42b48567129d2aa64bb856b155148260e987b0a40f15942b1894ca4071cb439786b10dfe480c14b5205888246de88291b6a407169421352018dfe10a28ffc1d11f2d47f61e1837ca3f71abc35886ff0bf6167421351f98b8a31028cdc563233547de7978f2b06663c9222ec15b08b947d60e891f38bd6136c2b0848d9f3613da07bc30d01ee3e7c1c14401891a0f0c215840107fe0e0a8f8c3c307e5443e05680af221d243629e8531121947be8c28fbca3db14dc4cf51eb8bd20e828f4c38307860eaa8f3c5971f8931de2468c76a3cb1cfc3909106a3c716fc2e089dca3c3465428551df804a009c11080bb0705477605b80b9221d476e12c819905d531360ad8c4ca3b3009c00e811298d3110463485daa3af11042ed51d587ca02f28e9c5cd0bb1471601191c4a3a3171c30d860ea39f101c01545d98202176261ec56118794736093843a967b171473b8b3ca397169414951c981f6056c0be51c782ca05ea8e2c0b5070531a624887570df231a28d9c5eb09c2173c3a791b28bc7178c5c451c38bde422e2e2908a9f730b4c14c8fb917113f5637f872c9b9b435c7ea82988b230f2c12d910e8b1f37342c785910ab644ac22f4dcd8ece32d43838dcc9eef3ddc61c51c18b9a110461f914ca00340043bd51bf881200aa534c441088a29a28dec441088a29aa8ddc5b708693f0e7e18614a373110462051b79f7a3b4e3ab86a90df23b4a8dac5a5084545fe8bf85da9f5b17a47d651b38eae175a8d8c7570bb533f637886290eae3ed467e85d6a35f44e41c14f4d8a863d32666cccd084d1ca60ad82d10e5209fc16751ad85d20ab28d5c57714ed46a615d82fea34f15dc58f51a58aee2b928cfc57713c1466e2708cb4a30b463c3ab514d87f243a28a0c02b052244de20485bca26312543ba512f81a62db20d1c5390345446e00e81dea22700840598220a21709cc11f50f199620c027bfc5c71efd42ae62685e30d7d416627085770ab941560dd8508a06702cc015502b87c6132a811c6b1052940860eb8508a0031d6414c4ff18b7e170c4df4fad8de21d5c14c4f9180a63fc265ac5eb19691d2616987489f1717a4378875721e13d0e3ab85d49df710a484d829a8fbb013c3ee4ef58b8239da779c5270a953bbe2b08b1a9dab158456e4e778bd6158473b4ed388463b462d2829498bb17bc62e4e7789b632d273ac5e91ce717346204e6da1ca176a40bc8170ac2203a735c43f08822682733c5e90bd627aa730c9db0ac2279a72fcfe11df53976245912e97c7035c5f144e38186138a72dc405193909be069826e99c7015482a4be18192338a269c3bf09a519de06686768f6315845f041b7836e1ec2729c4752155))))) (q (q (q (ReplayFast.packedGroup 6 0x17144ce828910d20dac54187150e1e2a14227886f024e2b4c1fb92d7193a3ea4249845c95a71714547cf79092610ea542c5ed06d617148fc859519692a0e2e292b690d30a242e28aed0b9a12543b882d10f1a0acc0938e75089e21a2525d2bf151527260d282f4938f4afc56a499da47e292a376c3f906320f44376864f06d61be44e48c9e8ddb0c641e88421072a1bb437e494983964aca38ec71d1f7921b6436856b0ac62572436ca890aca252208cd2bf023221b497c8353133a3fc492e8a6525de0a242f987150de21bfc387875714b2271c4e64a5987f22964211815b01f629e64f2875b0a12294e3068178938f49744d3899b06323f6483b8a53138d299690792e9125d29667358c3913660dac4f5499da4ba26a44ce89c312960c649244353a57e26f208cd2f902320d4a442c3f90e8121e6552888515fa3d9c5934353a57e0d4c96f929512a6171452c920b1b66056c15a8a6d16561c5437f870f0fba2a645328879063245b252cd2bf06a64b7c94a89530b8a0a2438a86ff16561e3452c8fa9042e41543068b1507f205e407d93010845296696f87150e1e0a240ad82cb0fba2a645198a6507a20e8443c8959824e0aca3eece6b18722b041b58b4c86a7254c2e28acb15ae2bac546836b256e2bca08cd2f906a61f7491f920b12b2296408c4a6785ba33ba530c3f91ecd2966220815b25aa4b142e68a6692b31e3416e85c5051225644a5923f1cea317a4acca6105651f761a9920b257e4be40ad8a5914ae292c2e2895926122a3c56687dd15d929a62f685eb15f129862228449024e213a52cca4b26122a145618ad324da1f761b5858e86a70a2497c92bf0fba157c08c835294a70fdc1c441199626171491f85fb0d6204642948a5318be110462085970b32173c83b82930396141c2728ab5063229e2529d23f237a39d208ccb13247e1bc43ab81191f5a176c220931086a72c4c2e28a4b14c22bc452585c506a62564914834d14a9292e525847b08e62a0a525ca8508ee2b0a385c59720ed154e4f2875b0a090e262e49090823348fc589811925aa45fa08cd23f1f5a0a644a592c50eae110408c43538b8a0d4c4ac8b5d0712112c525856314b10e2624a85cd1f7a1d543af87591eb21c7c3858613097e154c1c48a8892b339d42258a4b14a64b6452c43538b8a2a144ac8a5515862b4c936922906d61c541a9911e94c32c4c53092d514be2b64378844b236129862e68fad05322d7493687550eb212543858f590c26154c4ae856b151123c6525847b14a91f7697c82890fba23c491f801b1f52056c58985c5257e4abc2fd86f120fe1ac43ab852921e6142c65684e5039629841498a690b3246e28e0c36b238141fe91f8b1320fe45fe3788c5f0eae475a589c5eb1625317e91f8a6f15fe4c442229248987f317c35882930b3e16646204a69921614f45374a61a47e1734530894b258a1104533cc3f1cd529862f485c51cea1d9c2208445089229a45308f59193a299c249924aa0ff48fc7d682990eae1c244a592c51cd70fe483f494b9cd6158c2b2894a9cd72a842b5896e91e3171495f85c90be64c2495786210c1e11c42fd86f10d621d5c87984e51cd63eb48bf88f0a4db2a142b18ad2a2ff14c429988d89cd749b457647dda5f24afc2e485f30c42183c23887dd1cd6140c2948509039617242f986210c1e11c495782890b7a0fdc97a85c51f5a4c44220917ea6232a9c18c8a6e8fbb4abc2e293090bf61bc435887570fba43cc987c4e909ce4b92879c5090a06072c29490f3052539ae73589e4a61b4b2c3784a6d94da2152985c441088a11244274a5795d215944af48f194ae14f447853098bda17ac56353078a06142c27481d8a5f34be44f284910ada14246008091009605f297cc16d25f24c16248856d003a02448f453038c9e272a97cce6b25f14c0621f8a7c94db110c2238a6ca5ff2b642258a5ea5fb2b64227886ea5f70f3429352f98ada4bde6008508a5eb46f42ed87570df2108423c8edb88ea2bea735c16902ca05b427484e71f3e3b6c97249e58b7213a47d449d588f211d457e49bf822605e24d0c5cf13c9266613282f0910b2bf41fc8ad690db21b44d089d5087e26fa436c86d1cd6112c4cc486d933a11144db4855910a215421f886c94c32984220844b10992986530844510c54bce01082170179474e2398aca94c3213c5378a5514da474c53051c5815202d48e283f3074927264f5849513914bc62df86f0a5df17b42f589c89db712cc76d52eda55e26bc4e589e725b227ba801c301049e400a975c8bd0a7a267a736c5bf1cd94ba62b589aca5cf0a3c167511f8dde447a972c28f00560a460b48fa8851f0a3c148802aa5c705fc06a8152a5c339541778e8e9f7f17147df52df8bda17ac5884c5f8ec2317a8bfc5db0eb245fc2cf8628a3d347a41d452dd849e086a082c105202e06a296dc7670e0e3d9a96cc36b256d4b5e2e485f3051e13a42de52d5a5aa158c2b28954a5ab261c2b58abaa5a72d2c2b2898aa55f4abc2b1856512a14b461e88a62874311341d04ed19da2116a967c42d10ed4b3627085770aad4b2e587856512cd4b265a485651311254e96485630aca254a964c9850ad62ae2963c5430bc94b169578563152d45968b28614a587073414952258a06489428552c18aca25c295fc48f17c93ede05b81a11f6d) (ReplayFast.packedGroup 6 0x262c5a5847313de48e429485e505722bfa8bfc28905721e347ee5179888604043148fbf0df646d28b6c473211d44ae23c911f82023b5a87cd2ab0aca15844bc47198e32130285dc1d3217543ce26d85569e9b28fc446897d160e3d3448a509d82da171c202828920d717cc8358fa8a1230ae47c4507f8bd6498282ac1d322f208a434e872e95fb11e457e501588f211cc5624fd988f211cc4da4f67885a22927add167216519ce33987229e9b11cc57c4edb9f9a3a4e7f38294937f26fc7d44e53803600940894db387ba475264fcc39225615524aec42d12b90e561b58394938b0dac18f864f0dfa1cec61e48b9938a24ac93e88b89553481c5544c9d8b8247ca593c5eb0b863e6c3d8487182f205ec0238112823321c408c4b0d8bd6493a553cfbd1eb618523f1c44d14b9013e02787e293cb101c18846ed8b7e39d22a9c9e51515046608c855313a504663768aa7260a15b408c8549164d2bfe52489231316226c57cc1a5244617ea553c553257e2a9c4de4af787920dfa376c6ed023129a620385bc94b30f0c1bf4997a02a1b6a376c553257e29a437685430aa64afc4e989bd13de279c13b8581233e267c21f8efd1262265413288bc8ddb2c343768553132e26a24d3c70708b5265e95f86ed0aa626943768553134e170c95f899d0dda2c4c2a98997087e29943b387150e0e1bfc1448a58932f154c4cb46ed8aa64afc4e983850dd92a9e2e192ec94d3187495c89d3135e1bb6532899d1396267c4de843f0dd926ee7e5864e8aa726ec917855293cb2bc496c8ac890130f4452d462b8202427472943a187a20e822a9c9e5101205b42428bf1154e0a2431585529013279457c8a6913ca20242e289bb193a4afc57b815b16264abc4ce8afe993b4c142b689e5260d2c3698284910ada47145864c5f85721792534c9e5101229a44dd4c41a1f2108a57ccaf913752d762728b478ada140a534d2bf0b8a2d1c9578af702b629a25a3c56d260a2c9e7d28b0da61e140a534d2b116261c543878ae9161e39ac5a549e590e24afc4f2899d14d226ec2a188090b8a0a24586815b168d2c362f592af15ff1c543878aff161a2afc5308b1695ff310458649e58ada2bfc0b689e525ee1244048817a95ff4c144dd92b90bba124453485430a92202495f8aff02b62c9a57fcaff0bf2295c96992cb0aca39ac24a897f0e1e493257fc5eb0b8a2d7423c87150e1e2bfc4c584791cd6259a57fc5c504ee3104524892315fe29fa620c5eb08f21d9c39887150e1e4b347358b0896bb171457e8b0d95e217ac3b38731259a2b9257ec473159129a657e887182da279424289bb257e0a2493888711f52103415c8a6890e305b44dd828910e218147c44afd93762c3495788090b8a4afc5748afd02b60a245a3cb4710e23ea415c860d137f006c01289be968f4afc14488711f52183400d8b26961b202495f89bb25721774574854916192c9e1448fa90f1a00941578127137d2c3613b89831486247453d8aff84ca10fc7714afd962611e438a870f169611e47358b0e94d3006c4df4809965a29a440485c513762c9457e8af795ee489257ec5e9129626ec2a18afd0de21d9c3bc873115fe2fc4249924b163d2bfe57d8aa3163e0dac9084afda57e2a165428ad494d326ec4048a69260a20242b689e525ed2a9e2b69224953f16047494a6993ca1014938480982da29a40ad85c513764afc404894b133a1c543b3870f0e622c9456a8aa715f60fe47b392cd153e150c57ccf4d15ef18142ef4aa7954e298457f480982da26ec9828af7164a1714404930f165a05b453492c10ece1cc493892cd080e2c7c972854303e2148a57bc16d1db6271a569c47b08f22692561c605060518ae7db85f302f643ac0578d650c552a1623e8aa2937726ec08c4a538bd217ac5a649bb82da0a247d4840525ad254e20285bc90f30f241be4871859e096482a485988f62a2a3eece75139d046697c8119257e3fc497689d28ef726ec4f584411ce911760808e5282334be408c845d162a4afc4ce92df10b22a142e2877b25be254c38a870f0fba056c43c836b229a466c4384879a5be254c3b3873115824b345298ab28ef74afc4ce92df12a61d9c39887150e1e2a9443c836b02b6294c3bd4a8592a617143148fb50ece3d6438a870f164e2d343ee84951293056c4c28289059e0b447e285990526073448f487194a62d1a42cd2bf15dd117697c811908ba4afc4ce92c510b221c495f899d129129e6302850a92934b1422085c5162618a43ac8fb514f22a142cc85cf161a13944a44a85962647e253cc5c5258a39d2442c1bb25b921c695f8ac890b3216457f4869889248ea42cc5c514d21d9c3988f5915f24afc56192cd15ee1514914844910e2049c434445da5f2117442c92bf133a22124a4c5db12920a4a44bc4e50a0d22162208a85255e0a241fc85ed0b8a1c5437f870f084603ec0808a7902b639ac4428f671506225a542d2af051211041fc85ed0b8a1c5437f870f084603ec0808a7902b639ac44288611507124c8e64a5393ca15143c6852290b30a2495f899d0bda17144a587670e623d6438a870f164a0fe442c836b1ece056c65a85950b46171431487590bae3efc29480fb14a6154a42cc5c5154e48a47d684490a52216409392cd153e21a6428843b0aea124c8c4445d9496271c95f886d0bda)) (q (ReplayFast.packedGroup 6 0x1a74220844f0ef60f64239856109b608942e684950346253c7b392bf1059253e2e685610bda170444ec1d30ee218a438a82d11f6a1c3c167829302b6169422d46cf9f6a4a7c14d469d8ef60f641b781190d9e089487c869d092a17342398fbd113a16840d188ac8d3b11cc2e0869c844b4afc1124949913a3ef248fc3f9113b1d5c3aa87091eb249dc22d47f7937a27144d7477ba57e0dbc3bd87dd888226f23bdc3d908e60dbc2e086cf125e15a495f877a8d9f4afc2b083d906de170411284731ce91a762b48e748c6311e447543d9a57e0dbc112845d0c620f642e685690d9e110434e8ac68d9f15a42e685c11cea4ac423c869d89b6068c47546318b8224ac4da8fd90ad211043ee445d82da10145f88485059e3ea423784b1095e0084014837d1f623ffa1fbcff5251e4b921ecc96512ae158423c924486df4afc06242e18f1a0aca112c0c50b7e099c1128b13129e0b8431885610bf61b8c358872b06de3e1c4f7436f92d63fbc4e742e1929e16fc4b08aed1382489c91c4225818a16fc08c8af108f211041128987253a3ce44f54225818a2bc4220847902da12142df85eb0ac218a473b86fb06d211bc1fb8c40818b40141338b2b04ce03144c441c982da3ea40b68029059e0b842428bf1080a12bc23792f31f660df2062c1c9152211e4133909b0b82294c39b845d018a2c443b38707255a39aa062c2672136117452982bf13da2c2c0e985c108f21b8c3958bfb06420c5c18e87670e621c1c2fd86b10d3a136c73b85571a32089c2bc80c5010e191432582250d9e1b041b783d9092a39ac7e3815f0535117623c85c114a627c458c81d30bf618a434e86fb08ba227416e82b505f6098c113473782da482a0e4ca9108f2099c84d85c114a6247c39b898d130a25a43b387f70e0e15d42bb8e6b1302056c1448fa90f1a072429347378512099c84d85c114a62a4423c87670e0e17ec35886f10ef2247c39b8b4d13d22c4424a89491cd51cde2e0826714a6426c54884790ece1cc4383891f169e4b345858737153226c455987f71cd648e42ba815b0f1a14a429081c91f511cde1338a912136247c5a78b0b0b82294c23c87670e624b34371872b0e0e17ec34e89e302b639ac4e68a3303a648e45fd831d0642074c3d88d19044e150406280870c8e1cda4f1c2671522247c5a7909b14a63ea43c689e2961711e42e092d915832c9c0e989cc93c7136c2e084790ece1cc42ab8575059e0b440e492cd09222b0424a87710b3242ec29389e29583149c585491f84ce2a4423c85c102da1214144891f130a39dc1b4907c923f099c52985c121362a4423c85fb0d3a2b044f48a450f62247a560c16d1f5207243c682cf05a2099c84d85c114a62a4423c86290df6121408c8ac1167a2fc40bc849301f60db42ba857718520c7c3b88597084d30a62e089b1156648e42948520967b05b41678fa9090a3ec41748c0325e52b060b689f103a62cf4593836915821014614509d8d321b1284dc5690ac22612802c11904ce2ce27f7c5c10ad2074c9099219187d3e1e22084790b8230fc378924909e646c27b8c0d307b13ce60e98c3e96db1cac79c4affa3ca43ca566c44f10d52a461338aee947f487c20c841b246d28ee5fd8a2d883a0a6a4e1c5d51ee242ca4d6d09b084d0f7618f831d149d099e13381191636099c59283dd213a099c95f89710b8217ac2b0899d0dc61cac56a89ad16da2a8a4d6c9c324122a421eec26712e2099c248909d13a60f745f28ad487bb074c2f98afb0ac217ac2e085c708ea26b437192390c0a1cac2948bfb05120c7453585e506be0d9415c83dd0db246bc1d44a25a47a2b62148c02505212766048868a937f469c5964267a45e099a4d6c5c11359154e0e98552935b47cc29485de92ef11e44de48a783a2229a4a7c47908e62b32487c15b02f1239e2498f871f89154e916893486db43cc802861884cf046484e826715520db42a98b0516762aac47389d912ee171448781cd04ca3dba473d2d90b8a276a2a9ca3b147e289451692d90b8a26421b6c11904ce2aa484e8b130b82154c7f78aff06da4b6423985c1162617ec34e898325da1ec448e436d88e617042fd869d06da26b44a787b111cd0db64a885c1256e0db424a84730b821d9c3988cc5135e1fb491c89bf0a52317c42f4aff84ce0464554909d15fd3fbe08c82670aa617045548a49144e4b6452147b183a609941134553a13a259c84e8b0f213a099c08c8aa9152e11ec2e08b130dc61cac4e5911f03a6123c3d8855296db0dac90b4b0d827a0a6a133d09d162604641c290f904ce2cec51e8b0510222034599849508e6276c2e292b706da26fc8bf888a937f171437886c5034a3f3486c8fc705ea0b5416b844d225d1fde24a85c30de245b43bc8fee84cf45fc84e8491023243e457f8b13223e125423985c12336099c44981a521b2110c5dc8ae884cf42745898491023243e457f911f2336125423985c104ce1fdc41981a5088643623fbc40f08e61704586870f1cd6056c14489be84cf099c5dc895e84cf125423985c109220e1495b808106da2f9437886c510d61fdc7e681a505aa0b5c86c8fc705ea11341338b6ca33711cc2e0884b132a18a437d8be508ba28a288fc5c112ce2c3c4e581d3223e21dc9678afd247214a462f511f8b822f9457e911f15912bfe2e08b13162e) (q (ReplayFast.packedGroup 6 0xfb24f8c25f03e927ae4f5884d089e29524f5c4490882213a4f4c5cd154d188e2e6862293c7015467d485588f60f4426247e394da21543f18ad6939f049c0a949cd9e36184478149a1840607dc69740f3881203ca4cdc9a113364bfa4e0ca090d7e27024e2c095074d270e09382b0934f171462e49a195022bcc21f8b2e933711142208a6e85830b4c16049939d6a455c69d41eb80ae07aa4c2ca7f07a22afa4c0c48b23a125be2488bfe92d7121423449698d7e259616985e292c742dc14c4859950a11e442c40f38b7a03cc21c4957811605ea4a7c40d08d524ae095843c913b175c14c89a0904b26bc1e8899e8e4340048c442df85be2f1222ed25724e50236046829192560a42046c92b011a260c133808d120e0a24062845d15d211145878b4b13ce29ec23a83e30dee227222ec267011a43e44838b130b820314574845d16922c3c4f3861b1f1211d40e982b90c5217ec449891d1f6a1b34586889488bb17044c98a45145e074c30d85df08ea14a43148f9d1f6a28b2046d0f904ce136c22e808d1262262c2e681a3115d02364838b1305121704062848b0be6258c4ab83e3129e173439089cb099a0234412472183a628fc390494f93de253c58b496389b62bc44de85cd1063068c479445d920e031422e895f1312170430d85df0a5224c44b388af08ea47d222ec96304ce43e426d890716260a242e080c51062117423a86e30e5627b40e9923909f614a418e882f14f920c62e0861b0bbe14a44188475247247cc0e788bc906320c420c841b252e272a4b1d0f909b6031424585f315de474430d85df09aa14a41d1817f137a03ec4aec1d31641241e1448b3c811b02342498791095625240ad890686e33e5461283711f31255e222899f14c6253e23a872092930fe423a83fe920f0b3c4838fa889931324149494383a64a9a4a0c16d08dd099e133892ba14a0312483c0211ffd1fde1b4855a8aab136c2aa452d8a5a2d0a170c5370a72237a148c2890522031430f82dd06020bfc12782b50436400c00d81131835099e13380c521f20b84589892b120e1fdc4f38b4b24be2c3a483c98b0b9a241a3fbc5c10fee074c61f8475147e24be2e68b168fef27bc4e585cd08ea1fdc62c8529105e47b2495c0c515922bc4574895f137a173491481d3138611dc2948537151620bc52d49079262259c23a91f8917317a42f58aec90b72b2423b8a8a87eb14e446a41c9863e0722133c2890b8203141fa885b115a099c45c92df120e2ae4588831f0c9e1bec5548628920f03141fa885b115a099c45c80c5115a2aa448389c51579241e4b48ac1153122e61fa885b15dd22b62528bf090b7031424585f30ae647421fac3f510b5229e4c481d313d9222630f882c90b72d244c48aef14a6426c2e080c508ba11d41fc9077063a27b453e92390a5220be1f1835e88bb117458a4825899a135425586050c0646bc7ca46f7892613321fac291018a122c2f991d10c361bdc66d83f5099e13540b284ab07ce0e8c34581130036005c10d82df21e11bde06285f3091643e48e8845d104a09dc0ed86f7105e0f8c1d1868b01f6216c4a1892f24a222b242dc85b063a29ea417c0c50dfb186c41646f7818a076c2f9848b04ee186c2ef852921f2474441783e30746133c0bd868b0926056c07d86fd111211d41fc86f6911324ac4a088a70e011bf637e885b063a298a42dcdb11d5520c62e0923911711bf623a83f90df920be062882d8916135237bd0cf08460c7437b89a712811bf68678423063a1bf437b872b0e0e42cc22d81d31335209613b81db12be28a44de88f303a6099474747ff8d62472a3c8c1651f6d0ffe4d3876687ef458c30a43f5818a186c24585f323a205ec1d184d487bf186c31a436f8c364342133c26708ea11dc5464267959611f454c41c9863a294208cc3e707be02f2062c0c50392046458d41c9818a099c08c81c9166a0fdc1b7847308f22c0c1fa8ada87ef11042278adb085a22221b7d2bf06dd0fd614483fe86df046413380c503922cd456d8b370b9a0a241708b0307f21e42170c28908b9072614492bf06de031408c82e1039240521b7c28906de031408c85f307ea17e423988250b960ffc1fe842d15262c1c3ff887318ee17342278fbd0eae1cf496683f716012096062811908ba40521fac36f018a046417083ff085a2094862856512fa258c41785cd092a113c1fa48258b7e17ac412844f10e622345dc92d910b520962df8e730b7e3d32170c36f018a046422e82e10aca256c4be896308820fe42e68791892a2522170c5bf0bd61e44220844f15c22b1443285cd092a049c3b882d105c11e462df8e730b7e277c4be8c3f039a2452062c289018919ee12680e50cf51dee2f5847725b5031695f80c48d3b4a8c27b43d98b7a08962758790818b0f64112869d12de074c2b480c5165217349538539120d1c862b085eb0b82074c3148fb50e4228ea34ec22507b2031422e877b104a158426d85cd03464a6434e88f911da22a451f8a83113920962b085eb0b822b644b98a250c523ed43908fee8ef708941ec80c50ac211743bd856109b617340d1929911da28fc914477b8b8225cc5128f3887ff172c1ff816d20d51a76476844910490f664e9822586de0f64239877b0d3a113c220882d044a125444e895d106122762e685ed0b8215a444e482d86de) (ReplayFast.packedGroup 6 0x420c80252059aea13cc6bf51f5a1060ca2811cf3920521cbc2cc9022a22708fc8898cb0a36b14dc8da51f38bf23ae629c8eb8a3db0dcc2538468a04315bc810440197fa10044b743f785a60fdc5284fc385a63f0c528517d863e3ce24e8d17d0b4613e2209c873024e104a496c8bb13a2073c496496da53249e44b651a98b460a4a46dc5c90b8e152a446c5c90b8e154243ed0310e0521ce2d684388827104c09f813d01f6182c0bf86d916bd104e20985c71131104e2e5886b088a214c2208883083a47b425284930836104c43980fb0c16180c86884d502fe46a443b885f079e020c0ad85670736315422d487391b603ec30585c90b962194209841b088221f444682990eae1c248f68493094a21cc487845aa3db16b421a51cb8ad2472a8f2c4b11255478e0d8824303d1475e3238c04a0ff12b42674ad18ac241fa433cad1089e219a43fc441089221fa8e2c4410892220a46dd1d7238a47942228449104e236c29485c90b8e478c71548db8b920b8446d51e5a38a171c49051e381f6182c2d585ad087210d428f8523024a478a8e2d1d70b92171c8e2853923ca3eac0808898a3cb16b40a851c5a3ae17242e391c5088a2ce28e2c52901f6182c2e485ab0b8e16b48e28a75087210d40cf91ed0a3e148c8f1c3cd04be478c0bf80d901aa0d9a8e2d1d70882172453985ad086a10e40cf85290b9216ac1af91e5078a478c8e291ed8b92171c71551e587d22c6a8f1c05b0179475e2e485cb23ae2b742e385cb0a722bba8ebc5cb11e53fd601e8ff4a3ab07444b14beb8b962faa8e5c1d30d39330e6618f42a38b4af428f4eb983a21a72741c56f0a0930a6614802a9a6f3a0c69b8d289d073a0c0fe81f91d213a0e74182031d7146e6306817a928717342b48942a31312548c4410581c6061408250c5891e4312612c0411849333e0248ccea36b38fc222927aa367170c2e28836a35f15b428551a98c1605e28d3c24903d938561df8e14a33b096c110519b8bd611cc2c74e138a2614547094e2b8a5638ac49048b1922622fc0e988b093bb07340e789dc8a57466c488852b1231466e2998539166138ae59c852f1685388629d8b389a17342c0a081351c55342e8cd8d0a9a0f341c0a08e20a33704dc69f4d079a4e04dc6835187838607d28bfc343068a383a8b6c1c10a3a07d28adc02f00cd370e05580b907dd2fee6e18bfb19f1192e36b864aa2af01140ef81d9225f15bc281511f81ba0d741f98e2707d60f0c1d4510b8c3613525bec0d116f9441e27285430a0943f606d90fca207010c08950f580160ca43b9c00d00261dca67bc20719ed3e1612a91211f091e163c290710a112eb619d8bac8afb15942be50f3a1b2141a878c3c1076a12fa34ed0f10b2a1a72878d2a50bad43662db846b08de0c3c43c50cf87920dea862c403085510262048438a1770ad417d4ce1873e3382859c61b0bbd03c602d92e701e200aa84dc91d2103158c474503980a243d2815c3bd228940961d89144a03f095c05e5005876e0c2c193416181ca060c0b05003897206245f0465b8062196a800c19302393fd61838335083a0c8a6e1c13b026a370a7e1cfc30d89388609a8e209fe3032c0344fef88f2481216dc24905b53f6623d86f09f8f05b41674313877e06c41894fc38d6a0b0e14082c29f6f3f843074f9b9f361d1a7d8c05d00b616e41574f9d9a5e14546a24f998ade40942844f95856616ec21c4f8b8c3a46a27c3c489205509be123826e92df02544b7436f89120dba2aac5610aa9250624289409ecf187c2684f4d8ae2408279cc561220d3a4e2b68508806f030c01b4b0b88fe2c2a0b5c48502d52d362b78b4c943b17a450e4e778b8a478a54cc5f3153139d630d90909ce701548c34e1980a646723bbd08103d90c4e28a87770625371e1a5803500cd36c60228fce9a7717049334d1b84e609c405e4d1988ee18a2688c04300e933ee7498a5098ef2d242b18abc98bb08fc13882209883022c8854a3f836e355c51f8d68985f04a41574c29941244da355c5bb05590a3e14082d30d550576147802b020e05a4204815c984b035404b4bff88ea49225fdc13b025e342a5e2c3f9084d293624984ce91e323c423c847d14992e0e81c8c82969b13a40ea850496830b2c0bd4b3d82fe05ec076900c966b00ac0b492e6965f0a247ee4633a20618ca590c4e714d12c660b4810702b92c460ec81b91fb92c361698fc30d7d2c2e2528c64948b07345224a1d8bde17ac50e4b0785a62662581c47911ed253e2f8894e9187230c23e88c49603053c15e4aed8556256415e494f9412254a0b5c16b129d2b6e127821c946f183c51b817a95b300ec5c14ac7824e0562560c025185d2ae62df8f8a95670e042738508954f04c46e88dc71a0120fe220883e826304c4688813b1c3104c609781311a352a6601480250be205bc80f80b91523456c0534a85861a0dea355c6ab05252a066a48ee303fa3b12537cf79168129b62e28ff094ab049c7ee82ad14a709740fa4a5185a60bca522c9991fce1afa51fc3371abd25ae242840d02d625ac43c846e92d712144b5846b06fa05ac7cf43a188f60e8251dc1cd2155264e4c98d2122ae39f2519c1cd0d7d28be0d0843a945b02b405582ea94130a2c504458b815a02bc2c54a258b7e46ca4d0c40512d5264e4d0899294130a3401543ed878a)))) (q (q (ReplayFast.packedGroup 6 0x7bc32a418d831a067c6b7418d833635c40d08d7d00c235dc0c681ef8cce35f40308d7703d6339c3508d7503620d7405580b70f2a07bc0fb850d00f635e45ee8f8b0a9d19a60f58ce706ba01846bb805503021a1c7d089e30cd235ba4f1c0ab24491eae0a6807a8cd335cc0308d770caa03a40cc8e731af919560c090a883d736043348d7d033235c403f8d73019206846c4819d1ade03a40f580611aee060405b83bd062a278c7d08d790c7e440432a8d748cd301846bb8181016e09243348d6f032e067c6b88d891ae601fc0648f9117da35e482787ab0cfa40023d5c0611aee01540c087aaa09f0bb45ee4bed9f2219a46b78d730192067c6c4818105de2fb4800c1ad0972361a5f6c6691ade35cc06481971ae201fc0cf8d8900c235dc1248055030219f43d5d27b0dcd19a67c88181023601846bb80b70cd2402c5f681f903fa1eaa5f6c0611aee060405b91930f2a032c3d5cd751af219561168bec83d7067480841c7838e08820c5c0a500c235dc28981ec82ef033c6b94061971e01846c09001031635cc0bb8d8d1ade07ac1a68d79019e1eac93341eb8156006c32a418b82ee36346b780ab016e36040c5850d03ea006c0f5807680c335bc030818119ce3e446b980c91b0e413c7d0863f00d640961a18d8082ef07040bb90019ade40046b94655a076055421d82a1016e066c0e0914a80c32e4c32a8ce71f22018232ac6550a1a35cc812851d1b1a36040c59001826e361a0c5c3bf015635fc6b980b7200236141ae807b031635f43d580cf1af635e415a8bdca0030efc18380d106661eac1948d7d0dbe06640d08fa101d240046c4502583e204546c5834d1af208146ba88d1808a077c27291568cab02ac05b905d03ea35d400d903b00ee04b40f58d8b040a35ec6bc82b521f907ae6b9835d1b0e35fc6c08d85241e3e8c8124061816e339c030905d1aea48f46b78d7b05422342030c1eb1b16339c02881810a1a14746c68d81077e01846b7819d032e067c6be8d711b1235cc126861100fe032432a406183d6362c28e8d8d1b020efc0308ce691a323446b940619b0236342868181023619ac83c832d065e018400680111ff2093493341eb9af60a941508d6f03d635ca0bbcd81016e07d428e8d8b1b0e0d0428681771b12067c6b78d73241e19ac83c8bf71afd05de6c083bd24f205da517c19d145d49ee1de8d80a4f3060405b81f50a1a14746c08d8b02360d0493bc66b20f20cb2832cd871ae604dc0bbcd6f032e05da7c8cd87028235ca468c1eb1b16339c0648d7d20ca36346c087ab830209341df8e191f2200347b8832e83d7339c0648d7d03021eac1038d751b0207ac6c4819b01d223446bf47ab99ce03240c087ab1aea00cc80d80648f57339c0648d7d1b020d140f5806b1b1218e40cd90530f5635c20f5c0c9030202ac05b8345077a07ac1228d7924e708b413c526da4be499e39c8d7ca4c307045c7834ca4bf09141268d791b1a037c1e39142800b0d14100851300090d36128834d03e9497690886c10cd50d366b78d7f0a1a35cc6c58d87069a04dc6c0920f1f462fda92bc3b10de6420c8a2453f9afe0c1c29f418b84ba03746b9818500ee35fc00d830703ea14340c5811aa4a31a4483c8bf6a49f06140c3826ca037406c85c524d8e7235da506cd7f1b022834924c6df1f42046a922d2071b0148fe02c80db0179406680c81ec9197090c4658d78a47b07e46bd82a51aed48e601a8d7ea40f1e3406892070de648446c3516d8482090c1238d7722da363291bc2f71af548c61ae807a9faf016465840cd819a01a21edc0d307b51e3619d8d868e8b1a8c6bb874521061e347b8c50d20e92e4e6b78b8f854a35ea3c6c33f0ecb0efc196453f8a1e35fc90283371fe648c429f4739854235ea38bc1ff03ee07f46c58d7519ce1a8c3508d848d4714541df80d31b0e35cc908833b0afb48dc379454181a6092c0fe84d3867e385216bc2a31af509be6b79011001d09b66be82a91add09ae351826b04de07fc6bb80d3048e09b4111878c84d709ac0ff8d7b1aee0a846b982ef1af909ae351850f067a091c06983b100ae2e3c5c9826b0eca0ca437090830e721c5c379853f0a82134c2bf857d1ee20f6c23d8d3b0ece1de43988cc521120b5c24c8fd68ecb091c06986a304d6143c19e83b100ae003419686e121061ce438b86f3211215042bf857d1ee20f6c16b849908f61d92351c50f067a0ec43519237a1060cb2917cce7245b0d0c6c3522781b6489603d814d1af5283628a8307077e0cba4f5c08b02fd18964f586251aad27ae19983391acd218e2f58a0c8fc71f8c4f5930b08a2112c43149558ad2159c4aa52238412080c758498d931a25cc22089609b7b04e409f81411b79429e06490a6a43f28241564a0d8bda17bc506521989220e9290bc3071fe5484e0398e9d9d3a32420c7c5c9031d48461d884bd06760f6a907c18502352e8e2e382bd17453a762098bbe9cf7104c5aa4d4b857a0ab269bcff91c3234b600883269a43348474e8ec903f2352a690cd2d040207ec6904d2d9cfa081c6974d2b83f608046954d1d9a6e34b473d8d1d1a6e34b473d8d1e9a23037468848d3916a22844694d2d9a6e081410381fb1a5934760ff8d1c86930d247a4520981b601ea3bdc5630ef53dee2b88f7a99f70a0467d4e7b840208241038e7aa40f) (ReplayFast.packedGroup 6 0x35e40f7cd75049e49ca0f5d075001a15d402c8e190a4a07ac02281b9005613ac28f41eb8aea00342928d81077e362c6bf8337060e0ca484180571ae635d49308d7902ee08143d7924f0357091c844419d9b0e36040068d8b067a04941df8d730afa48420c6c24307620cf428983db0de6420c8578b9a801b36040ce8d7922da06346c281251ae606ac6b78d870762061409b833b03d6003469b41eb826e0cec3c3419d83d606746c641eb831a36146b980610f561eca0cecd7f01b60b240f78d81031a36146c38347076a04946b981ab1ade0614903830703d6067421d42c99afe06346c28d731b0228349038d8913c6360a0cecd83079206720c6c1ab01ba0d740f7818c835706ac6c2835d01ba48920d5cd731c3201845ca8b91035606240c381831b1235f46b88d81240e360c1e4868b08ca0dec0b782c9227106ae03081ab1af2036c42783b31b120f247eb484f9ae61ece9228d8287670ecc6bf878d024a3604199830722520c9a3d5c3cb04aa48fa0d5cd81035635fa3c6cd73097a361a0d5c307066635cc1d881251b0e12f46bd8d73054635f419382ef0dbe1a0c0d54787830a07aa3b9c3b106662d42351cd7307620f346c4878d09760f6a136cd811aee090c02b8125075a1a8c6c683cb079a360c6c4808106161e3429f902e832b064c0ca826c8e9701843a591428ed304d45c9474b9ae6037c38bcd850b1335ec15282a11ade1d2c6be426f9ade064413743419b0e091c0bb834120ea1c5c6bb4341868638541a0439d8b12361c6c5850d0ed20374673839d1af20f1c3b98d7703fa090c6b981770282409480c806a8b131da41e380ad0b111dce056901c8ed3361c6c58d7b073a35e43b987ab19ce35cc0bb83c700c20504812806b0c821a943b480bd00b6054c3c3476984c21da23d5c35d00f61eac096818d831a10ea3b9c3c700c21dcc6bb81fd109e339a3b9c25f224d1d3691c8068873b362c1e38b951722037c12a8585073a0fbc19686879af6037c5ee8ef90ae209e21cec51d1aee1a1c67383311b0e35fc01a8d7b1ae603245e48666865b0fbc24483f2813340446b782851b020d1404e8099249206b4196805d0a2635da142c177049e35e20d6c061017e04946c281771af223746c680bd1b020f0c0d6830b1b05070e8189004835b0d147f9416381be2372074cd7319ce04d407481631af236041db8d83013a029402e8d771af602cc05483ad172a2e443d98d7504f208e472f8f83073a0fc2074c06101d209542f0416380ba1dca074cd7319ce35e471d8135013a028c1d6874d1aee3e2c6be82ef01d212d414281ad1b0e162400186810a3a18f46c0917f0ccd03a66b98ce71c76028c1d68061172a2e442598e7308aa10140748d712172070c331903702c60afc1104f8b9ae6339c3a6924c9ce7160c6c183b71b0138ee12f87738e9a35da197c5150e2e002e0058773065d386609484089c2744746c147698ed235f25f6c06103fe08046bc923f19cd047608e8fa32009232e1258d8d00c20f1c465434d85164a1494740538322014c0928639022a00243738249048a35dc6bc81c120ea14741a6474b832204d4003901b024a062e0c58066800f06440038003006642a46ba866b20e241e4286874b1b012fa61da824d21112f2631c9031066236046bf8d87060e2f2412a8d8d077e14541944bc997d235f431f868317ba0bb46b98141030e069a5bac1fd1fe128366c083311b0e495c3b549e380c20f244f1805901b632c24f1c3cf06c11a1e1ae80df00f6018402c88dd1b1a278c6bb8d73025a06346c48189244e1a1a4f1c0df06ba01ec87e82b51af5237612a90c0909f07dc0ff8d750d42362a3cac307077e0cd4286832920f2190c01a86919ae6199e064814100cd14fe0c48d72868341d46bb418d9b0e03741e28d8100b201843338d8b068202f40c6825b1af2362c06e8d811b1a06bc6ba82050a7d063602c83c501ba01846c580bd1b02450c12a8d771c2614940c688dc8ccf03741e2805900c2199c6588d788d0f28346b7466781ba0f146c0805900c235fc1838335017a35ec8b68d73019e1eac6b7818503d60efc32ac25b1b1907ae70c8326833b01841208247247e35e20c6c1fb03fe35d43598d7883170d546c3412581a235ca030cd8100c204920c0c333175104960c58d85031a35bc6b9819f1b1212ec6c384cd20ca0cec092884e80c3062c6c283b1031a35bc0cb8d7100fe06040308d7700aa35cc068819d1afa09248449083017202dc198832d1c7614342c48d8c831b361c6b9818b1b0a034492e8690831701846bb80ab03d6339c6b9818d1b16062c6bc865503f635ec6ba81af1792361c3338d6f0dbe3e8434846559ae6361c32a866b0d0e35bc348c137241d1a1e0c58d7903d6339c6bd8687031a362c0308d77033a2f246be8d75049206c433481e88d0f1a4432ad0790caa199e0c68d8b00c235dc1988d811afe144c5fb418b831a362c6b980611aee06040ff8243019e199c1988d811afe144c18390f516ea062a334c5131b01199e0308d77031a362c0ff865583d6339c05581af031a362c9028dc3235e24420c6c1eb19ce35cc0308d77172a2e443268d790486033c0c6464d86ba02e405580b704f22f741f9864d1b8506360f58ce706ba02ac0c681ef825a01ea0c6c18d1b1249ec334807f001235c40cb81991ade)) (q (ReplayFast.packedGroup 6 0x14343b94125802635bc0c88005001a339c6c280df1ae635e417790a6823b00340ce8ce680d7004c6b78d7d0322001405f800d19ce0144035919303fa35e406f8d85019a1b9c7fc86390006062a066c00501be36140098d6f017e0034673800921523e846bf863f1b8d01ae0068f9119cd004e0068ce71ae6004c0a08d8680272e3c6bb8013001a339c03581f91aea086408e82ed019904765c78d77001a339c03581f91aea004c04cc22d04ed01ae5c78d77024e026481e8005002635cc06f8d85017e0034673805100d61e2431e82d71afa061c8d38be90a1a162c6c640cd971e35dc04c86bd1ae60afc16e8d7d030e0b6a04cc639000a004c6b980df1b0a02fc0068ce71b0e05046e38d7e80d700140098d7301be361405f800d19ce361c1aa814100d5004e6c08d79171e35dc121800d19ce07f404c8639206240f40f680cd024a07a4009832a819b026431c903103da35e45c78d770486003467381fd207a36141d883270026079a04cc00d19ce35e45c78d7703fa001405f8d8706861d32002c0051b01002e01a834b0199001600280a30015001604c8d77023a361409280050486003467381fd02ee48b431641258a2a064a005c12500b6002c1db818d1b05002e08e8d85000a02646bb8243001a339c0fe817700160cbc0c9c513073a36320c6c11d1b0a0034673806120c248b400280991aee090c0068ce703fa05dc70a8654824b04746c28005013235dc121800d19ce07f40bb8d6f024a14340c68d8d073a14a41a281ad077a36240c98d7d172e35047a8419383fa469c346903d1f4218e4899800316e9063600280991aee090c0bb818c824b001404c8d77048605dc0928d8d031b0efc1974125823a361400280991aee090c0068ce7073a144c3b68bf31b05047600280991aee090c0068ce703fa05dc030854104da0cfc1d88d8d0c5a143412d80bd00b635bc0928783023904960c88d7d03262da46c4411d80a2195a04ccd81001a339c08e809904be36341a08004823b026412f8d8d001a339c6bf87951b0d026602e800502ee0034673805100c202646c290611b0602046c0811d076e0c2c1048203073a35d46bd8d8d20ba0a8415282470a1a35f46b781910c5d047604c8d8500ba018408e8d89078a407a08ec00d19ce48b41db80810132361402e800502ee0034673811d073a363412381951fda40e4286803320ba35d208ec005001a339c03080bd078e363428782470a7e1db204cc05d000a003467380610132362c1048357017a36041358d8d079a0f2c6c48d83032a2e4c08e9005000641e4321818c813300140068ce700c22e545c88d81076241cc286851d0a3636341238d7b0e8a0a84152857f1afa0a746b786110b7a06446c486771b060f242309116800b35e404c8005172a2e446c081c3024a0e746c6826f07de0cb4127868684df35fc183800d19ce35fc01a8d8706620efc19490790c861a420f7c3ef065a0fcc2b8911883db003491741259b0a070c03091431aee360409291091b1904960068ce7049604940fc81ee8387360405d827b224a0eb404c8005001a339c0e18d771ae603241378d85050a36341e683cb03da36246c190830102338c91b8d7c850b0034673824b024a07e41168d7484df00346738d7301920eb405d80b500a201841ce85e10786232c6c68d891b060624040907a824b0034673812509a507b60068ce7073a0f2c7098d84838702641d68d73001a339c0648769182a35fa0cec5891ae5063619f80cc81333dc46bb850d1b0214542c08d8c800b003467380050a1a063404c8d770e9641c41428d750066360428783451b1a01a41e586390386360a04cc669000b35ec00280990166413204cc00d19ce01746bb820100b602646be824904dd00160068ce700c200141008d771af6450c15283ad013235fc6c08c150ed235ca002c0050a520674292806122860eb46c081ed1b0a0f0c1e2926d1b0636240068ce701020d140ca8fed019235ca0f6c00d19ce0d146bf8773006a41e432180cc833b0034673819d1aee1d2c8388d75050a07b46c04285801a339c5c7809883db0034673834500660eb460c419d800a36340068ce700c2092c0ce80bd050a36041df81ac833b092c0068ce701760eb40ce8d81035b0d14316419d801a339c3bb81ac800b018412a8005017906360068ce70402081c6bb90711ae9001603081631b0a003467383cb1b06360488e90790c861b8480583ad06ae04940028d77031a2e3c8088066831b003491c8ce6800b00340028ce6801b063428681ed001a0b246bc400d83da06746c6805900c200346c283c71a9d00360f6818d0a1a36040ce8d8d001a362c02c806107620cf41bd825f017a0f2c3518d830de60c2c8fa41ed831a00346c580db1af203746c28d81067a0ec4286878d0afa0f6a0c6cd81001a362c83a8d7703da02b405780db01ba2fb46bc8d850f1a06320f6cd81001a362c83a8d770a2606746c68d7300b201841bd81ed1af10dee0ce8d8d00b201841bd80bd078e09b46c2437b833a1952164cd81033a36340068d8b1ae6016403081ed82c609543d58d85017a360c09283b1067a0f341858d89065212ec84186f320260f5a0f5c045180106760068d8b033a143c6c0419d833a36146c083bf001a362c6bf8337060e0ca4370900b03d635dc12580dd001a362c0f681ff03f6) (q (ReplayFast.packedGroup 6 0x15c1df90849aa7354c83a4325883a00f41924d53808a354a6b7c5f10b7a35762068d5c9adb10e420391be9abb102c0154d55888223ca468c1b911a1354e0dc904087eb28f41fa8a469aa30efc93b4d4f808a077a69ccbdd01760fca69bc611104526fe2a485e4926b26fc59244f989b2074427c45538aa623040e781d112690fce06f83f29a67183430284d48c5b18b45a74949929240248024d2b88fa0c7c90081c29a2f02542b891e89a2b15a42b389509a2707448bd852f253534460e586be89f314bc27c4cfd8ba212547e24cf1887e3742568c5c115a1339e7dd8c8e99c716fc67e4ce18b9e14cc2eb4ccb8a8a465a661cae90ac62a2a645ce9b1dc607dc7624c6f89ca01aa61fc4ab099d24ae256892a983336f409e813719e12fb617990f705312fa62b189ae979326f4223899e977b286c2b189fc9737152c68e4b7b96f61a02355ca850871097621c86ab04ba303a5cbca092086487a5cac0dd24612e4e17986c50d8e1aa43ac8c6e972345646ff4b8f894a43ea5a8cf471ce212ec7a04b279eb2411a588c5b90a8121ee14081d110f52bfe578847916592b5e595844315dd28365a585611675278e51e856114852756445856111251d260e58748938b1294267477383061dca33bc5670ced15fe2e8857e897f069425f4341806a0d024b5c565044d254e29c91d48f5f00943d7408d89de0232133c4ef04cd25261db91808cb7187c32d490f87d213320c0c3b1030109d606f8274921b11fc8f648fd8182456a46ec3c319c1232e30d8f8690ff065c7fe487d80b236c22c7c5ed0b1d1d46199875090f715847ad436d8ac20db2433c5c5187d213e2b38b268f67170c8fd47af803225aa3d5c56920a91e9e2f889528f2b1224868478d8ac22bfa3c4c4751cd51e1e242920c81ef119c07b47838376077a3bbc04b1f9d1dce06181a88edb053c688476980964314806474d83323ffa312c337242d028605086250686468a050c0a10e9a0d3c1a38d5c8e9b3cd41aa8d508143028479b474ba2ee3c423a3c111021208923a2c4890ada0f8c1d2473986ba2ff2264c47b063e110466144bf94a243dc2644459897e11641e7836924311c6606287178ae24962382c1bb23391b86609925511291af627290df1996147a351c1a50886307a052c61f09162ef4052469181f6243a346c4e51d251a1e59e823e8cef11f492346698b7e3eb232dc48b099d195e2b891228cab17248b7464b82b62c2a050c0a11e9118be2a385e48c5b2d0c2bb8b488bc3120c2b68375075116261e383f28aff13842bb85188afb07340e789da89db13b41104541855a0abc12e91868a7f13640e145378b86322a296c289194d14962df90e68a37049c7f5815714122c42289c1d109a5143e01d83230c96021a269c5c50dc617ec39586b109a513ae2b481d30e4e1aa4269d1a909ed13262278c88893f1714895445ba16e32221eec4790b8a45e21edc3dd14b60c6c54543b588f64a221d9c18503510eb609e8b64873b0a04264437b9aaa0e2c6a943578c3e448a0f5c2b505fd028e11681ea813b114c381870520621a0419380a3013a06a21a5c3bd09720c9c43e8452868b0ee425c849e86830d3c80190950ccd0cbe09e8b7d202e2d92196c0e50cb50b6e0bd804702f10b5e02590ec859318a42cd84f4853b03bc8e74285895610ea137c4950e3109b6239849520c6116a135d2d1152d001e003826b0a6e2432135c52d1671064e0e881930535096e2208c588493092412d8d1703f2395a12dc20303ee3452124ce4f1a2607f47264219808a01e2103cc750a0d07b639386a9221a13da0f4c1e91dba3acc0fc8d6c83d334ac69c82071d09079e09182892359070e18f8746835b166c7b941ab89ca1514283419d8c0e0eaa0cac5e70529064e85f84f8831b176c0a186710ebd062e203843882af012c022815682ef0f0c807412590fe219a08ec60505f903a61f18f8e81af066c0b740cd851203d2052c61f05fd0286312834b1abd0266329829280d715bc28440658ae20312030c9d523a62b5a029c5f317d5004e2f685c31291003e2b889c4801b16e4155400b819e06aa004c60702fd001e3d38d3314f9001606b822f2089000e004800f1aee499c00280df1b0a003c6bb800b002635bc0068ce71ae604d400180a5014202fc12680071b1a019431c805310f5003e6bd80131ade00346738d73026a001405f800f1aea00cc00182491afa002c70c806111fa35c4165914702dd003e00182491afa090c0078d788017000c0068ce7001635dc121824903f235e46be8d751af6003e17b8098801735cc001800d19ce018439c8d7d048a497c38b8d78801335e400182451afa090c9264003800636040098d6f001a0ec41df83bd1b0a36340748d888007000c6bb87390011000e009800d19ce404400180131ade001405f800d19ce35cc0c2800e8007004c6b78005017e0034673805103fa35e406f8d851ae604d40c2806b0dce18e400580031ff101ae0098d6f1ae606140068ce7026a0332005c005017e00340c58ce6801335f40358d771afe002c0048001002635bc0c88005017e0034673811d1af2037c6c28d73069604d481f411d801600240098d6f001a339c6b982ef10e9002e0098d6f0322001405f80ad001a339c02886e7211218e433e9083024a04746bc8d7f0016080c6ba905d1b02) (ReplayFast.packedGroup 6 0x275e20291e491c711d423e88e091a311e423e88e2815702ac05784b28eef26cc23d89d686c723441b1474785ce0ba405e443d85560abc1738bda854f16ec153843c8863123c2db8747086114e62e68473092a1c721b3c7770861046e2e98e2b023614e452e8367084b42944794367823614e452e85d3124617341b38827089210947d54a5d8ba6046c29c82e112124afc4798fab08f211042948cf3236e209c07d81271a8229742914ced85a238145314ce98f3a1352212c1011f7a47bc864875709e61694212411b8ba638ac2e982e102362fc458281f3091633a45f28adc99d3222c23a886913b50ebe09483ae97e31294910436785c207ce0938529087216dc8e68523095a12ac0f980bd0f3a01c41b34143822a050a486c6bf1fce2122295c0fb21f23f045d044bf856a02921bbc4a708d224347b3837723f9046e08d8b1a83e312545f88b048237174c4ed82e10a56143495f8add088207c451e811b19d2222a08dc331025a049c8e682b51c5e3c4c2498e631676061408d862283e307c444584bf167507c6294842d024e2b7421c8d4108f246dc2d6852301f607c467683ae99e711e491d44bf834a12fc6448a170ebe1d8438f86cd19923f3458282d11c0929760f88a5d19db01bc0a94ce988f221a2670c47b08f22a1a59bc5e90bd62cda658c2e5017931d620383d8949b29ec26d81a311bd04160978104935b11d41fc89ad21ad1dc652687709853121c4e24c1d812a12440bd40238892008a60cc61f06010296052865a874b12441d24bfb8b82424a027c04f19da0e1c1c88cea97b303ec7e04b9b85c2337200bc0171ae12e5e00b8d5a875f005c1d74b35802e35ba553c0171ab929d600b8c2894bb005c6b64777802e1dda504c017172d146e00b851a8e8f005c3a3474d802e1d32052c01701491da600b8768840f005c103429d802e0a72112c01704490f6600b83d89347005c8304163802e058a4a7c01718e9251e00b9140903f005c68d4817802e2cd20aec01702b9204e00b894e85bf005c16f4119802e04623e5c01714111f0600b8db28f5b005c97347a3802e32c23d0c0171ffd128600b84a0817b005c05e479d802e3d82015c0170055100e00b84028cef195c04644d19b8613422f3c56114f5161e2b88f7e88bf19dc7a1437b88920dea1d2c09512de05f41b4845e86f719dc8d843138b9e1492124c9472586268a11cc5e914fd07262a78504832b29740e48a74816b3f4426240b3806a03247fd40b1802e324c10a8d5c809f0dec6744017802e3e9402782b71c6d02a6183832280bb0c1c1894017802e1eb202dcf131d8a145478e40598c3e0c0a011c1011bf500862b190b0802f005c7d2401f8ada0e9200bc04f04720ad43ce804f04720ad42458023003e03ec010801703b202cc05482790bcd007e010801703b202cc0548279003e41bc08987cb00ba016402782490c3e02a400b8c1b032a02c404b87c10ada3eda011c04f04720ad430f8fe100ba016c02c8587004644642d785ab0b92358c15982d105ee092468e854b01621e847af87a28163017402d805917f602c45ec81fd16ad02c609a812f16a9008e11880230ae202d41be804f0c3e08e415a80b1003e0c0416e906f10e22fd40b745e780ba0164124805b1a16341c55381f71b81161e7f08017004230748b84239809e187c7f0805d00b2005c01085870bce122c307856f047236022f3c0b30152017402c8017004209e40ec89928b0f017402d85af055d08e67d880b50166017402c82390b0e3bcc690427b8bda14920cac05d00b2374c67a81fd1ba9013e02785e70f5a01640ca8d2704f6457c69f4195832a1eb40fe915f102d06562f38e291025013e010804f002e077c6c68195103e36122f3c04f1b1a204c0ca8d8500b601640108ce1173630642f34ce1a2be204c3d6805d00b601641248d0b028204dc68381f71a112e6e610881f8a920af240bc8130f5a017440b81391d1e07e475b481780ba016c70d81f91c45204e0ca879c901f152485947d785a23f1a3e1c3b1064d18ce2b78bea8bcf016c02c8dbd1a0a04cc6794195832a1eb213dc05d00b2080c0fb8d34832b008400b8d85032a077c40782b9016602a402e805904f62e6a0cacd850572207c40788130f5a016c02c8ce10eae1aa43e581950396179c14d41958f5a1f5c0ca82650f86205c03541958fae36343e587ad19c21d5c354852900b6016431981949b1b363402748178b6e45aa407c04f101e15148a9480f9b0a0ae43d687cb102e203c75c881e8c67017402d827f0b3218ca68cc5ed1a31363602c83649b1702542b8823e9b1315bc4c044c98ace13226c3c56709b23e6a6c2c05d00b6303e60784389b07303c21e4d8183be264a6bfc2031a6935f64fa83d113f9333683a8cee8f671ecc14a859f0b4a33326bdc5490bbe18143038ef099af17e477d4a798a9229e47ae455599ae15524b6c04300ed24b64b6892c9af30b8464a4d77829e05fa170cd7705c229cc29e89109aef29f471089209aeb2cac8de8ad486930cdc1a44d739e8a3d3c1998f529aa306e4022818f00b20ebc46881270431046e6a8811a950b01f40408d9088c311841e48a8487af262c1328a48875f10e46a085b30b7630a21c5c265131102261d7838b07ae434c0444d71880610c26a9c3071ae130a65348c2891a341d46a988d09ae3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31d40154e578ac2244271cc90907a223a2215c42b0c1a14226acce6f1ab204d471c4e3b9c76220a726ce4d14f538ee1e8885e9aff35fc8b48d2703fa3a3a6bfceb71afe3a02442c3ab06fd08b611688848aab15548cc4d61a06a0bf26a3c1b71ac12fbe06f8bee8e971d2c71d918b1a8d393e06e807a862316e41884e4da35629fa71ec3d1157938ee8ba83331a8538be52982ae9c531a5410746738d26083a2d0c673028d13d62e186e30e560c7427a85a120ed2a9e8de8aa699e7049c5c74aa799e6296a42dc5f1090a195208dc11b10b525060b6848b12820b6c5534e238b9e17345084e219b16093c0e34431886249fa70dc3e317f90b262eb87570eb21c9c1644e158b42109a709c319047137ee242816d21b10f561ea9026874b37fc07d83a49bdb136c3fb4dd199861bc257ac06f00992b3e567901508ea2bd26e3c56512610e661b583989b8715b48ca91ae907333844294837906e110441c4dc19332260a6dec4e51c7936463d7816d10e120ee41d823e9b1b44ec888817e9b030444084894e924b17ac73648a19142234c0e789249adf159449f4d638ac6217a082c0d1020919de2488676835b164c0d64bad81a22eb23d7c0270f5d35562738b46950b01fc542445988e61162634c47918d1342e2f5908e8593170416449478be6251a137c47304dd096e23c825a835b17d40d6434583120d12196c13f06592eb61d88bac837f17bc0df47b18ad21ec2427c47d109d1fde3fb896e8127007404991e895272a4c9434451888a11444374cf38ba635ba20ac5bf09b640a420a85a699c31114228886a965328747364acfa02a2b3a0afcdff1992057c3c44b2388f2241208dc47502352b9e40c8cc5102109f611b827c95a73b545744acd952e2b162b18b0e950f2c942b18aa28fbb1f744e94a03a4c62a1c23b8ac493ef280c23e89f6885f16dc217894e953b0fe48564a5d99c2297454e489195ce11244484a8f8bd622e42208b2894232b9c2208b2293532b4c4db847d135127a639892cc92b3284423d89f691e3167421040cd819a0aca468cd0b21bd219e479853315c921465f489e6905f00ac4a78a688a7b2cfc2b18ab08a6307344af4505891644621b3c56f22310d8e4498565106507ce2f485eb1695054e8e28acd15a903c64d789e706d6272a011c0f1214a008a08dc47d152d008e078811b0b7e054c29981f315ca27845a285e90b9a008c2af86050c1a15b42b78ab112fe11f40e68867037e112450c888f1a0a0b443b840238b9a14cc4f0811b0a520d8c44784490202176401191ef161228640e5847f02da46bc87943638a6214cc08d85bf0a52049c5c78b0907f220bc558836309263de459f43638a523e4c28141f382a614f4078811b03e60d9c2b785050a7a03c408d836314b6214c53f894508920404940436782a6046c29e80f106ce14161b1899e86cf046c29484e502a607cc29e80f106ce0d8e294836310a2437c1f0913486cf296c4298a7f089204042e6850483e7054c29e80f1023616fc0f9812714b62e3c53183f912b215b453d8a8f149d054e07885d30a520d9c29888bd11e6054c4138449020216044f482d1229e3c7470882bd18322f4c1b24505a30a14120a9c15308b7049c6a0415391a20d9c298811b0a52049c22d860d0ada15bc28d88f102a630940bf48f1829e0d9222dc45b02352346093811b0a5235042834367823614a427288f106ce33cc468836499e70d9c0f980f086cf4bac08d8cf30abe15b41b34cf382362566272845b8a52140a1b3c36711be1114479436791d2248c479847d245103c61b380f1257e116a48dc5071183142c2db92a888b7116c376cd551211116e2998b1f08822b92078d2bf06ce116c679891b1b220d9c37689590512046c29480c5169a075c6b180f105651bb61b3895906ce24742f5891b039636446c6811b0a521bb428185b9056636040eb8129129d116e48d81cb06ce046c29488c108b603145a681d71ac60572460c3671182256616889e89183046c29483671b222564281891b039636342af88c09237046c48d85290a1615bc062491b823614a41b38d8d143a142c376c55f0dda246a4f4c923229e27a24acc5b912b1358e013801d1fd615bc6b146ed8a661bb45a24db38b9e2d1248dc6ed251a173c48d4db1803600941034d9186ce41d26c6cd850a662b9423c8b1e9b03116c6c04cf38a66223c4f08ae519e62c7a6c2c90908f223ca22dc5331432278422d8b449b0323046bacf55115d35c659f856512fd2d7605680bb07e114c629888df0a6629da298c53d0a6224621b3c11b16ba0d8c1b348d1808a40ec6a88bf90a41230643386ed11810d8e272852921be0d8c283436786ce046c29486bd89ca44ba1b3c11b09ca23c45608feb0d7a0ff42e485290a0617fc30683668d7b1af447881cb25d6046c27285d30a521f8c2818b470abe234443348f1823614a444b48d191e214f446888f28d7b046c29481270d7a10ea6b7c44b1ae92d76294811b1ade2d7495d83f117f221426b7c3c710a12d762948b5d07d535b61fe892a885f04242174d638a52253c2814d5d82520aca091c2b505ca048c158494b929611044364d5b9a9237b409d8e629a4308642854d1b8ac60dac90a4d0b9aa20d92684c5671fb134161448d049a0f11fc3074d05a0ea25620eec029003a077252ec47d159d) (ReplayFast.packedGroup 6 0x24ba0e4c0f1009a008c2e981c9051217242ea85b720d605a44a785b712560af4228921d05ce1e7421a84ab17b601b41b045d58916142430282bd243a0ba41738ce883934abc24585bf17e2049c58982851a0a0b443a3890f25c6124c07d877508ba1752044c0f1009a174c04481c9069b01ac2749075023e0bde15e82f6823f01ac27485b903c2253c08f834c83c3023c0858af483930224011888681f3122c07c806b129e042c3c040f9851205a4083811f1ec603e2044c04d01e20cc425a80230b92174c5f8870b044615bc55981c900d616dc27484e708a20af4495907502523a6c78a8f0b001a00ac01f82e7011e1e746d48f17018e02220e4c48b024e0a14682874701162d02078c5d3004603c444e81e1039220e20f0cbf103c228749578839239a124c390845d1b66149244ec0f10046174c7b88887943a4abc73687e397e2046a078c0f10ade174c8f0478182f205fc0b4808f129d03c645680230ba61c2c0788838853b042c14e470b96264abc08d8e6c8c9f27f423b8a0e8bab338c37887571139114615e84508b6316fc2d887570baa164c38545b18df2221a283c5ef0bd628121a6d06d056507262b7845b03910bde83a906d001909e61698a18824b388c4a58124821f39b42c9810e83c33a142228e4c824b2a3c292410f8baa1d5c62c8a5f1c2622e2078c45b0a0d013608781ab257e049402682dd03c10136092856f01e209e40a985b1024a15bc0118279009a03c41a682f910b605162ed87570df2216450e8e6d1986214429e8ed30c9e2ef491d8281082e289444940f18b9214147a38db0809b04942d8856f04f2008c2e485f30512482c39b8ccd05ee141400290751df201ac0b9804d0566017c08a91bb0926054c2ed875f0ce21d5c384899d1e9e1c847428935123e03c443b8101028916c6092856f047e023c83a82f700d616e46ae8c5c85ef085440b84e700d5049617b82e505ba0b8c13c810f00464abc50e81250f3a222217bc78104f2043c01182f710b2054c2d840cd90fe03323c0cc19018a287413c8023255e049642c81248b634abc215c0c5165109e613c856f056a172409384510a1109e6087842b05c60ad42e4812711761144038850904f22b0a215c42b217511462db85b1162110ae15a89c31fbe1e0217bc24f0c3e421c2458ce883c301ac274906c821f043c0f082f7257e2a9a17bc88916a6196a0f0d2bf03c1087e272842a83c3043c01185d303c215bc11f821f1882023c03b8f5483c3043c01185d3043e1f8c06281e12175087e60c865b1ebe0b44249877508a1043e2e98f71021e087c0628ada821f087c5f7861f091e172408788cf0ade446442d8ab3014e0bdc16c4bef8ba62fbc7b8c56f23c13b4e6618ed310a12fbe9578023119e031442c8b28919f087c5f7888891832164736434d8a12142c3c2800c843f2304272806b11820d3406285d30b9247842ff821e869b306416e81e0843f087c7ba834c9183174c467854f1182141a6d8cab3014d233e2e988cf0a9e4552467c8cf018a174c2a78db1043d3d8616e906c919f174c02c8c190546153c8f091550abe2e3c02c8c1905420b9416e80231cba309468e811b119d3d7e15a80589eb7049c0aa4f558fc622ee15a8ac6916f22ec12d88b69ea711ec3344d81921211ec4744a6594ca272c68c89ae959b123c0358d811f31193e661864f159931762b784e9129e023c62e4f518ac62d2a7a7cabf15e211745a58a9d162d3d2e98189bc81e303c44e5914d13dd3b4e8828ed30ba93d262ce8e6c99c3036c11f410f890e036c03d8077021e10ca467c6691cda17bc4674ab9937a37fc4e54a5f8b7e1bc455c88f18bd62aea210c42110da2ae4578488791e21bc242bc441110d20e641c8ce10892296a228c45114be112442b45078a9e141a7a3c61f1a0d3d16222864e9a2b112422f48ab9a2a22aa69dc5cd0bd20a642928757115634ec2b388a2915722ac2b588e49e872f74233800e9e8325c423c895e87170e2c4904125824a39b2189ce57123904961898124846308c460c438b8716291a113c227213a266213ec36b23350126024827c907f113c41f40fd81fa005279dcf3b1221210622488409e7f09c46744f3d8ace2a2a6c3c31f1b0d3cee2b388e89e6f22bc2b588e89e6b20cc2b5885e9a2f124468b4f299692158459c4aad8a5212320cacaad032928ae2e08a2a9e470dac2c74f218ad62af271dcb1b0ace2a8a557ce3b10a525564aa8aae91230c4c33488909de327f423e8a0695fb285423c8a06927f2bf457d847515a9188e49f85691479125e87884970c453b762b385fa816b069405a4aaf955e15ac4be4e5f9cbe262276cd1f107513b568fb8ed51e460cec7904ed5866a0d1c7944eb795de11d458a4eb39d0a11e449a4e8595e23a068d28ae8862316ec1884e738be24572738cadf167135ce6d78f3107223c9a1a4c5951fd10cf619e92831ce23cfc19d8f3a867b35cc1a48f3d067a3cda738c347066a3d2a56fc56715792ab67388adf06320c745564e7186360c745464e6f90be159c4454d078be2341a246c5c109192a3e2f48a8e95c311045704e6b8c5a3f8a443c449110d2b5e56b88989a8f351c4194e5f8ad22ce26a3c5691115221630085f10bfe221405346658aa20b843324b5381be0f141f74a3f83f23b620dbca3f036e2d4c6a34c75a26e)) (q (ReplayFast.packedGroup 6 0x2ff23f5c1d119391fa64bb89d28fc728e423c8a288f0f09944984781839e414445741cf839e074c45e474b9db20faa172c569115d0ac6172812b05611d1e1468c2e8e3b08fc0dd8f608e170b9417f46918bde17ac42146798b8211f46c345d58ad2074c24645b18926396a2cbcb2b1c7a29f22abc5e9090115162e08f8c8903074c2e084808a832c0c48543d985120f6229cc4ef1141137e8cf89e689bb389c0d780dd0755134683690ef0555132664e89e6898f16ec53a44c181862e9224bc85725f90f961f28fda890318a4949848c88bf47648f44451a1fe058c88a800e8857042c4ec4427906e112422789b6884349044de43fd8aa233721eac02922350eee41f884114010ed686b869105850d3611e8b3c85ef066c26842df83b60052164c56912610a9e18e8f44853b3e5c59387248497104c651424986d230f2118c31f084d07c62b381ed863e16fc16485950b26424a08fc11f13b507862e38a68839311d448f41a38bd6346a0afc54511a1047e2b389ae821f472c45740898e7a155a00ac0230112005408f80ff1d72248a07fc567157d022600a800d1675005608f800d05321d5c3938089002a2e8408780ff1ea608c2087cba116363d4c55540ff942a254c4844015a57e0034044811f021e2e8415f82990ebe1c7c3ab87090df21c9c2e681c911d207440d1919909fa07b426e84df15422a243f587e9064203ec20e80ff22c20054124867902bd07265d082990eae17342f4821f0392136c41841c985321d5c2f4821f15d1043e006810f15562b745998b1b23822c142428d90821f0034555812d001a29741768add05321d7c38f85cd16362044406810f08821dd439084c10e3a125c126818707a9043e24981f11635022614c87570d6a1aa408f810f001a02245d081e10496285c0e488cc8497122c30f90d701f6306c0bc815b05860b4460c823b17d616cc538408985321d5c39385e9023e0224125829d043e08c214ec8f312a607448cc8a04849700345d08aab0cd211f456e408985321d5c393811f001a2e841258089053a23a40e8919903da21740808a88853b047c044848b1b22092c0068ba105321d643ab85e90539022612582990eae1c9c08f808911d207448cc8ab68113043c044824b001a2e8414c87590eae17a408f829d843e16fc75c8d1911d5092e0068ba1091617342f4829d1b22092a14ec00d021e2e842e685e90112092e50185248113122c30f808922c205b48dc810b12ae08ec0588c19094e0b7a10fc47d043d092654a925311c108c6474895303a246644fd421f8ace49ba0f0c61f00a6051616e8230823f27bc00685d31f56003408f8e61257e26a4334411f823e26bc85285cd097e05120bac3cf0a7105164de8d151079047e00689da821f003408f810f028a255401191cb1d7222ca0a2c9ef021f047c011800d0b9a05140ba89431552043c4518953034624dc26b927e821f00340f080231286087c08788a8843f0034554802305321d5c0e881ed01f632ea0f0caa90046250c45782990eae07260e884c703d905d60a2802305321d642df848114c9051601182990eae17a408f800d02ea250c0a288ab03c105160118943155205120bac1c90046087c14c87570e4e05d20e4c02305321d5c39385cd124e24a42b3845f0492112425f8828823f003459d8023001a17a42e682990eae1aa44bc8aa913b614940e4811f14660a9a0e4c00d0392008c14c87570d521d6430f800d0b7e0a744728d19185223ea0e4c02305321d5c354824b03910a9e4ac873715250a760e684c70535092e554866914061cdc4fb8a33135611f44dc424989920c7c49684fc843f22ac2f482990eae07240f0894311790786451889f114a11f493741c991ca23bc23e8d3a82eb436c4de831f135d051675c8669125211f4493411f920a2394087c47b1a7502ce22583b4811305b43c38e73092616bc6508774809b279c0e88916801b0034272806b001a01341fe821e809b00340d5804d0ba6003401180b3107213942e48277057a022408d88590f4e2fd425282a70a4e2fe41e583ef00f61d2c4c988d708fa236207cc47d088a0c642d840b3801a06ac059800d255e008c07c8a1d021e1f8c553410f8b7e19a431485251f6a166457884450492237a07cc4e50be60a2406283890a1234cc2458127050a0fbc5fc92e3250a0a72044d2af021e0222059c02301661f8c42c40b3a55e10ac9578bf1162639b2044c5db0eae1be47a48420801b03e456680f9011201342e9834d016603e4044800d0392054a059c0b301f20224006804d0046174c310885b20ea047c0a240b381f2174c026800d0ade022419885810c42216c559907503920af4677806b0be619547858e9b1e2a3b1478e8309036202041dd80550496078404781750db2253c7318d5b1a92038405941e19d3600fc6d482cb071e39143b78e62839301ac2db828903c22c644a740f9a57e03e2092c1cd1d0d03e600680c5004603e442c812481f3287495788c081e304a42a04089a57e174c00680231ee24abc0628a1d154e2302006d0a5009a174c04480f1001a01ac27482f6801b0224078804d0ba61724245806b20ea0af4228800d02520b2c43840f181e2022407c9075023d02260448023255e072450e85970fc622422cbc1c9143a4abc0118bf1150616fc08d86690a4a165c2e78ab514de) (ReplayFast.packedGroup 6 0x1a9c4cf8281052a03ec7ad43ef838a214c02e8a7f0dea270c2f292c703c614a453b857f14f507a62498a7f0c3629ac24a922114c507164cf8a7f038a27d40f48a6b1fa6288c0d283ef05a23f343618f590ede139453b8e4d208d0fbe0f48a6b038a27d47e98a23034a0a2453f92bf14b6040422188911f8e298a0f4c05d1c6d071602e8e37050201742e3823914d607a4511861d038a296c08084790c563efc531855f1ce507160f481c5144507a653f828105a6069476d810114b6123c1f7405d94fe267c15b82b91446214c02e89f505a64afc14082ab14b629ac0808eda80bb017427282b910a60adc511899f03d229ac0d2876e83d3121c02ec99f056e07a402e8a6b0c36288c53f88df128a09940e6890d13ea17cc53b85d10b8a22ec5278a7b1c9a068c676916480bb0adc51188df128a073415c8853034a017436286a9053603ec0808cbb14b507a62b78a77133e171453f85c703d229ac30d82ab1a0e27d453185f31176293c0d18a7a83d315bc53f8a770ba20adc51182b910a6267c2e285c7034a07a42ee8a7b1c9a13841fb89f5224611c468585630e2e293a3b7c28914fe171c93f87a714b6298c0808443112107a62b782b91a4229fc53b85d1056e288c46f85811c9a0fdc4fa828920ea140c0f484e700aa04a415982d105e6458c823424b8d521be412546898202296a243c54321650fbe94f8cfa855738dc15582b714450aae30d85c7057e237c4cf8689090e35b46148a7f05a629144a28e5d09aa133c155808b09560fba344ca7f133e39d44298a5b0202194e4b290d68b0b29fc2e68a73133e179c52645118aee158414e429f83960052125c2950b4a496a07ec26501f90776011894281fb07344b58653146502a64558a3c80db259c132890080bb236446f405583ae0754015402d825a1b64493802d00da015448b8929054a234c12181f71dee1a2432380391b5a04f4001405580da04b402a8b95124e1b64022903b122e02bc14f888500ba16b42db81bb14e9017609686d900aa2e54022903b015e2214493806d122e0a7c0548953025201742de887d09fe077411188a3027a24bc6d6405d84962f0a02ac02d124e144407e805500ba20b202ac12d0db203f4493858516c203746b98f3122220cc46d78f27005a033c6a88ecf00aa090c796803b060e0ec43b78e4901da440c207850e8b0b247c07ec511005a249c10281ff00da03f46a888d281fb39fc15280fc80db249c0368b01005a04b413186d90602181c4954511805a098c493806d025a144406e903b16c201144a9891f1252008c27989130a160af430283008a23144409688b901511446036812d079e144445c891e8a23008c490405d83ee24da016c92700da04b44a58bd301b6144448b807b20760a9419888d31252254c01680a906ba247c01181fb09e6244c44b891b117e23d42c2810100b902a6797813d1be500b64a98927122e0a94469892903620154016812d0db202a40018df10da637d2054c3cf027a36b403e83910152192460249539e4a04f46f7494b924e04b436c8da31dce3bb409e8de716c2037477586d31dd10676302819c926f07fc7534927825a1b64782813d026e37ac716892700e501b609686d900da24dc493c0dd124d24de036812d2076010c6f5813d1e0924b629485e4924f3c146d28f031dfe1b4c78048fb8a5242ca469cecd027a378a416cecf1e6604dc1528e3280db04b436c8fd300da01ec81d8b61008a002453c85df172a20b447d892d124e05fa036c12d0db2037403685df001222e61af911080db04b436c80dd0bba22e4036854911a624ae95f893c91a73f4c09686d91256249c24588d2925b24dc0d2892c927b05fc0bd80ed220524de0ed853911f5234e47d892d034a14e629c88d31322073449e48fb9d463a846ce8e9f0da63a9245cc0dd025a086441686d92222036c05688b90c1a08fc47d40ab887210ec20280aa925f1d44795492b9eba1e0a494cea5027a375a493c60d047e093c3d4405d9bc637bc6f88df903f6017207ecdd7025e3872054c6d51e4a3b5479580a9060e03f248fcf33027a37da48bc917025e04dc6fa49179b8a04f4718490fa12e1e8a485c5431d0524164ad923313710f662f983d891f7031410e48f98046173429247f78ac21704371873b0fed068e23b81a2872717042b587270d321bc486d8393045522ee2e488ba91df171476b48eda0a640c41de8d2d06292386470882b04ca20ca472c95f04ca28a2470c2651095089e132822691b322544a248d781764482468cb952215233e36c8ce100f5230603d80dd09a922ee2b68f6891731b640bf48b380461d8a455c91104ca25e244ec89f113a3daa454c5810d3d0bae1e484b2855715c404a8491146d08461458b4d0a8641d415782ab042a084409582ea914b15bc41d48a39be637bc00187511be122866aa8e19169a00ac0eb91ae81e31f2c078802a8e8f04a43a38a0903e9227e2b784e903aa142244ec5b72042100a2c3c4951f9637fa241c5f10906161a448ccc91f9237fa443cd8b0019215e57b8434855b045415648439ade290a420ca9910e120fe248856d146d198624886609073170c2e289bc906f09dc17085511d2120c62e08d0890532cac23c8aee84db0fe413645578ad2155a24fc1d3093d18c631888ed08ea23e2318c4730c6120366c5824f17ba))) (q (q (ReplayFast.packedGroup 6 0x2c7c29982990eae1aa451987e881132bfc75980990bf211e44338ae5053203dc3ab84e1011102663f48099105224fc2f885c90c3a198442c4099857624fc23885f101323dfc4144099905201840e98223018a2bf414080f701320b445c240998132098c15b811c8247232423c88c481330a0403081d3013225aa07bcae908f22c92030c45f0246018417d88591e8203dc2108ace82470bec39b88591e8203dc22f8471037a16b430185ab049e0ad409181ef21de09c47798eb31c563392138c5ab0a4d048e04a857104e609c460e8b3d02ce048c1b99112849f02542b8870b049e300c40f424f8e3a0bf20dec47105f61cdc2f888591e8202542b88469049e16dc2dc8e21037a1342127c47105f63d0442c8571012a17c42348737049e03dc22f90ef0a4e3bcc759865088d30ad477c868688bf3d0442c82fb090624fa0becc4d02f910862fc84208837408c79c841b16d910862108eb90c6111465ec90cc8857008c3ba42fb9e8224fc42c82fb07e705b460e42fb85f621621edc4f70396203217dc4710fc62bf417d8479165a0b0c4e942fb937a0b0c57842bb95ba11e458d424f83de095422841ef8e0a362a048c0910751071e0ed82771d210666961829b05060994366869713322254107813b030e2e3423c84e2816f172404a8c1d03321c5c7bd883f153202dc11041998bfa3f0460e80ed012a17240cc80550bc225bc89c82cd23ba03d20cccfc1183a03b40cc930500d7253c03541999b16093c60e85fd01ee17240b68f43038d048e248800f094211a207bc3db12de07540eb8fc1183a03b407b913f183a22845fe896f07860254248856f02460aec2a48f7f0c3a06646b04123812a0f6c7e08c1d01da01542f081d703aa22844b78bfd078613fc2e4856f03de4aec70d83e50b060bec3c28123103d0bee7e08c1d0e9a0bec0a5843a83df25bc60e8fc101da2ff41e1854f03d607bc88782cd18e907ae2f991dd1fc9066640f83f30332187c0f543db8ade2b347e08c1d01da117c21583da88bf3f0460e8095092215bc22f889f02da22923b8c21501191d267e080fb03890b0e16980950e921b1435486b521ae472416147499092098c60e8d8b02b61d223b7c5c30f650d261a48bfa8e031f045fe46f58f82003a14bc29724061abc27d86898dfe3852328ce2b1e3d18ae35487091da117fe2e2908c8bcf03245b845e38b9214242ff85bc869b0de4440834d1082077a2c5c10119ae1c021a6c34d03b516162c5807a8aff147412f905c8abb010451a8f828a5b11948674487929e2d1a108c2111161100644081d8842308444ee928b1265084648989dd12f5017602e8a7d0046084453f42958b9220ba108c05d14fa16141088a23133e017453e82990eae1aa43ac85bf0b920a540e586bf13ea17cc2008a4f090e14142af8d190e6e298a243ca6b0802293c1088a2300ba29f414c87570d520a5453d852d090e298a296c56305321d5c39e870906d643a2243c99f03961afc39b89f488030844511899f00ba29f414c87570d520a540e586bf13ea17242e684910ada0d5c53580c50802025452d8aa718d247bc1fc80fb197a298a14ac99f00ba29f414c87570d52003414a89f51b9a03ec7e089451466237a14ac05d14fa00342b68491070a17241088a2305321d547ac875d0e6a1d5c39e85cd06ae29ac14a84d709ca29dc7268a7b0a2e4624155c9490ab90a5602e8a7d04733a4c006421180ba29f411c8211052a0b4416989f505123814167816905560fbe006930507dd100e23a866887df15b41edc94f0a110aae24582d105a627d414481bb059e05a42f985c9110220ba14ac2110472122c25a805d14fa0a643b086cd0eae1ad435487e50fc21d8c3ba8bed05e2091c1e08189019e2dc453d805d14fa0bc413191ab11be26644a2899f076a27d42f982890712221c0e581d503ae0a6c20186888473017453e82990ec21b345358211133e237c2e4805d05da18843aa8f5914fa08e44a2856f10b6298c24a918313ea0a2402981c914b508e602e82ed0c4229f42df81cd04ca266458382d113ea1c647028a4f1ede298a108c05d0b0a29f20f4c5fb248614920e2c5e321ad017695f8a5b03d229ac1088853052a288c0d28479038a017453985c10472179c47f429583d229ac23c82950422214c02e8a730b8e08e430e899f0cee179c080908b13e90a567e98a4f03d229ac10888531446069423d805d14e6159c0e285c1047223fa108c99f00ba29cc46f82b903d229ac11c842d0bca296c29484790bce144a0f4c5c70c3607a402e8a730cee08420f4c1e904230aac4fa41e980ba29cc52785670916186c0e28a7f04722f9485988ad07b614a408d85c10ee216545fd41c585a2017453981c513ea07a4429899f11be07441088a5b02020a6c356873b052a29ec4278c3d149e0da44b742959fa60174539899f11be07440f488530422296c080829b0d5a194451187b11289084602e8a73133e237c0e8927f09ae017453982390bce2f943038471155a177a0f4c2890572329a0e2ca7f05a63f4c511405d83d20b440e2885300ba29fc6538cdb0512288c16989f483d329fc0e2885300ba0a548488cdb258e288c46f8a7703d217447e287790efe1aa43668999128a08444cf8a531eb62cbc07d90d713e90a560e2885300ba0a5429689f4852b0714429805d07de) (ReplayFast.packedGroup 6 0x3b1c01d8de1005e004469780c9172e066c05f401182463b2c07e8ebb1d8a3b1c04b8ec1007637840178c4f18a201040c18011048a3ad45cb80a3033639f472180e5010e19347648ebd09e60c241d683250dae197a043cec702463b2c0178041172e067c7128ec5010a3b0c25e81991d7d010676383cd1d8a00ec6f08085189e314406880c3019e3b0c6cf8eb50082058c3cc8a350336067c7648be302aa157473e850b1d7a416c279918d083a2192008c1231d9603f475d8ec5030e025c760808117aa191c373867d0022367c84486d5010a021c5be8eb51d861e6476481491d7900460c3803b1bc202140088037010e069c1118eb505da09d2091cebd0246060e02b8ebe82ef0e3c5c64123812e3b040408ec501fa3aec0c3824d020a34bc01d8de1024605dc6cf80c3071e475c5ea41778662389a091c0971d82020476280fd1d76061c12681051a5e048c06880c3019e3b0c6cf8eb50f323b240a486d12062189475f4149812e3b04184803b1bc2107401e8325064613cc1c280491cf9048e04b8ec10102061c12681051a5e0c2401d8de1083a00f40429089186a1b5433e8323070a0e3c6cf8041010e412475a410580a20d3c0648ff7008d03f6763802f034203f41e287a081fb3b1476180971d8200ec6f08ebf1d7a0e1c07e83871fe9031e22a8382813b0c5433590791751025e04b8ec71d8a3afc01d8de1013a390c072808500ea3af204bcebd1cb200ec6f08ec5013a390c072808516ca19740c1832f1d86048c0cf8096813b02747618ec51d7a00ec6f0841d007a031c7128e59097a0412063c0c71d8e11941e4802f10fe0a2421e40fd8daa1bcc5d640c7813a3b0c7628085096e39640c480d103521a1436080fd0ed502760638d9f02923b1c1cf83c31d8a39641be84b90076378404283051d7a3afc20e8335013905262328176818f00ec01780831cb2031c0088ec70292390c0cd89a30d16306c5ae41499cb2031c76380111d8a025c0cf81230cba07ba091c681029102fe05f8e42818f3b1404280c3031212e40d486811d7a420c8158ebe80233b0c75e8011068e3b12008cec31d7a021401d8de11d8a2b64324865d018e10745b280110245089e01d8de1022e198c3238c05071e3af20f7c03b1bc203940428ec516ca3af20a4c183005e268c0a48ecb1d8a3af401d8de101ca02145b2865920620adc75f4149810a09541308eb5010e3aea05fc32d1d79025e01d8e251bc203940428ebd16ca282c32c4087819e2e9a03ad02b132e2d92023c0350ccd00ee043803b1b3e021475e80471d8639640b88e43030612d406881a9017e1a02023cebd0076367c72c81711c86060c04384b5010a011c6978035019206a4340863d21c2019a023c03b1b3e011c043802f189e314475f809707c60e8c03a8f83029210ea04bcebd1d8a00ec6cf8e5902e2390c0c18047010e00bc04b9049096a02146278c511d6a033c0d48681210640ac76382351f0500ee01d8ebc833306141d982730cf900ee15d8ec5005e0664712803b03de390c04384b5010a0d3c47e863f0d061dcc72c403b833238940178e591d7e0cd401d838507220e3c7618ec100e634bc1a08ec708ca296201dc03b010a00bc06081ef80e634ba0ccc1ef0dbe066475f41ef810e12d40428683076639620ccc307066a0cac19390050a1a0efc7608bf31d95021e042802f044e0cc41388ebd033207bc1c2839f1b3e00ec0608d2f00e63afc71282fb010e1924322905f11da1b7476385831c850bee13881ef03320e7c6cf82bb81863962060c8fd01822ec20f7c27103de066215bc3bf22890666762802f056e01cc6978ec1044e0cc40428ebf03323b0411382711d7e0edc75e802f056e01cc697803500a2020419881711cb2390c06486670682060c31c8ec70dce0f140cf824101790ade7128ec11d7a089c19880851d7e401436d86df0c8e3e8436e8e4302e239646cf803b0186431a0ccc1991b3d09c61388ebc84e740c48298327002242a2138ce59044e00bc1388e2500e60d82138c1851d863b140428b7d0cfe191c56c8d9f02e22dec7214227844e3af47628d2f049f0d3c02e4227805e25b20f7c02f07860fc20ccc30b076e45cc47e4085810a39620c0c06300b904f60a98ad6817f420c05f40d58cda051a042c12d005e021469780d51c4a04bc3ed8de082470e4428740d5810a34bc0178ec5027a01cc6f040bf83023afa01cc6670c7e1a0c5f0402f9d7a3b1406a8d2f005e367c72c8141017d00be72c8ebd01aa34bc762802f0246199c31d864700722b6476140d59d7e3b1475e8e5901aa367c01c8ec30722495c5d640bf81aa34bc75f8123017e00d4033863900723b0c8188180824700e47618ec501fb0cec75f40f7994a045a042c1411d8900e676280bf01be037406c8d9f1cb23af4697802f069e199c01c863b0c8e02b40428223189100e631d86471d6a00e473e408997a22f3c30740618fd2018411180c5011201843f18afd01ee03f46c2411d84ca07342fc87570ec21a6435481990455026670282d1044d022642c80890132008c0308223018a17dc2fc811d024615042e688b72396258c5918904823b0474044c08909ca11c449f85c900c2088c0f78feb1102204a0f7c68d011106f62e48660811302246c2411d81320aec8f987e88113018411180c515fa2bfc04c80610112)) (q (ReplayFast.packedGroup 6 0x11e1a7804684b711d45ef424189ca242a11ac4751789079e07289ec83570be479f415f8bd610520acc563072903f60af81aa810f021c11a90a511e603f4413824111aa248c0ac820b0eae1ad47b28901161622b40ad8cbf1199056608088bc81fb248c0438e371242173407e8023117a096c07d8e351b9a09fc466812702b201c47ee825d050a079c893425b810e3d6a07ec0871c6e2484563892304161d5c45e86f904e6017485288f3088a248c2e685d308ea03f41539229035e24442af91e081fb17b42458475088a47e48db855f01f627ac07e8f36810f090446a90a511e6021c12d88bd04ea248430d82b9104e0404491827b0ca6233213dc08d2572244213ac241010e42942e982bd1246008c4798d750cd211d4139ccf31201096e45e90a511e623a40438f3704b6248415c882711f623a479b88af1246040423e85e909021dbc488831904e300f402e425b88fa008c1384087a14a23cc12d89210046021c05b88e9124611f484d8668810f096c4908023214a23cc488827311d23cec043427384b6248401190a5117a2444120892111e624742f58e5709b61fdc1ed841b08322db212dd0a511e6122c12088d50b8e186c15c8827117a2474080825b12220c4c13988e90e2e2334161892284e7040423e831f0edd096e2f5848b016e15bc42d90812246046c84588cc84831094120825b123a187c23e847511d224043ca85f11246017445d85cd236a244212dc02304b609c6334892284c30c6402e425b862624746ba80b7210109362e286f10eae082c120cfd3124108d671b8920844f186c23f89c483d316fc0f442118ac237b2105c023053100862708020840f1be438480d083df158c85141ed87ae248a0f1c8e1104d06b60e8826509d619ca0d4cb4f05a6291a0d3c2bd1c5d066614f9198807b152401e41978912195a0c1c31100a905f62e8916482ef15ac31441618aa624544be81cd13bd05561088c308293084c3804125a27624f2089c0230bad03964f3811301ca2fa2089c11313964afc4de847513de008c2e6827a822f17241b341138226214401192bf137a26bc23e866913dd044e95f89bd02261f742248cf31079044e0898117024702dc48341178046176c3ab873d0d6a263c4f385eb257e26f4072811706d2156c2ca85a304b60b1c32589d2822f279c2f592bf17ea27bc03088f88227276c7d381170226017208bd2bf137a11142ed87570e4e38fc4f341139f4e044c4e989db257e26f42e98117010a048c41e844906f6176c4d787570df21c245f88f4b1572272c20f80d08247044c4e9812317e2272a091c9db0226274c7d38117132a4afc4de91cd02a2124c2dd89ef05321dd40e4812185a6263a08bc4bf0c3e4afc4de883d06f61e544d74113a57e26f423c84410046279c7308924821f3ce44f3410593ce008c81440fd87ce3f6a072c9e71cc202dc6e340e38f0e22f2068c3f907490326248809502f9030e24491d0818335340fe8ee4817f3e746a640a38432233a04ec1cb220d026e0eb829481330b4c45940979f2e1cbc35882930b3e134a043c47d03d9021604b808503b609dc04c80a912f224444ed81cd010e0af474790f9085a2b74220812716362e3c58284031675026604b80850f02026449890f90d390266042809701321e040d681db04ee026c4ca87871d0e20dc15e8331025a027414c89ee813b15a43ab875d0e4e1a641c9869521b608ac10780350181026e04280972395026608788bc812f008c042408784ee02a40928910810b262413b838b03b6084474382bd010a3eac6168e5f1cee0fd44908f6d169e243450f842d01323ada042c1db0716084441b8085167226241c582771d0e0af474784b5066227b4523892109d62d3c34986c5121a083c10588951332287c0f182d1030e0a24159814b01463752042c27703b60e2c1088e87057a021c0428b38810f10b4030408584ee076c1c58211185a397c26989ec80eb134c264406fa5822c92020c36500ea01bc02082070242102203ac6d90082142c306892a808301d40208045129e121c89785030c1a30946bb851a80eb0104022894f0a0618345f280438db224f2020c0450b9200941d7403d9c32177c302803d1a82140a01ec5e51af6177c1b2803d029a1b64004403d8086053c089403b961e2c9424a8b4a8023004472c402f859641b2008c085002206240178ec301a212ec0d48681005e3b0c75f803b06763b1201dc0971d820c2c841802f0f863b0a017c02f012e3b0475e801107720624040803b1bc23b1420e81051a5e00f4721807508aa026c043887f197601040428b2f1099026e04b8ec11d7a004401d8de1083a0c24042833106963afa03acec500ea1c0c01d8de100223af420e84b9010a01042294075812e3b040088713068900f60728457075a46440b0402f807a38940088493012e00ec6f0807501ca390c0cb802f134221fa03acebd002200ec6f080851d7e01d4762403d812e3b0475e803b1bc2004408b803d1a5e089c6cf8e270076378407180971d820ee40428331013a3afa01ecfa10c7e026c01d8de11d7a00f4042805f21c6019a017c02f048202f41e38ecb049a0b2c75d40a3806200e2008c0971d8200441db8ebe810f00ec6f08ec5083a025c76080851c4a0554071913b02ee367a008cebd1d8a0044020c3351d7d00460918ecb1d8a) (q (ReplayFast.packedGroup 6 0x7ae60581f51b41068607680d786fe0f2406b40ed80721214076816d02f5059e075843881db121401c807f00fa1f640b38b8301da363a0b3c7d90072020403e816703d6320c6d580ed90460b4c3e9409f9a62018403f8081100a1fc43fd85c318721c1c3b38563103501ae3ea88050ff630e438886bb1b2e1f3a01cc06b007201fc040880b1046200c1878c8f0e1a1c3c39d877d22920b441198ae719fa090440a403980d6025440587d90fde208c01c805d07a2027c16882d322921f4a01cc06b1016121441187d9011601fc01c87d3197e1ae438f92bf18ca12bc4eb87f9092602f4351879f0572049c12e403980d6025424288230fde023c04080b10f5e206424983670ac649ac205881508de151c01c409f890a03b4045808f00fe02047258e4704b2027c05883c9034202f2076c8dd20f901ae076806b101605b43ec87d3104605c403f8cbf0d721c7c95f89a10ff2124c35182750f3d01ae035880b061f01fc04087d910461f4c4018ce7197d01ae4058823100605a4047807f0102323c386873b046601ac57342278ac6163a076c0950b0603b20f5c58308ce10d2076c07f10161fbc23d80ed10321f4c2b189a70f9903b60b680d7a4ca0e0204fc47b00fe020403e87d9104620643e98563197e0e5c37786b8807323741af4001800200e430d92bf070d021e8ee91df02dd00e6040807d0be617c430b803903d62eaa01cc617153217c42f98095005e088405380bb06fd000600090cb0c2d0006245910b1302089c04383e90916186c25a84cf21d60e3c0b8800106ba177a000c33100021194296830f08c203b493880d68003000404f808100fa36dc6cc803919d50e3e60d8ccf14f215ca113c36f010f1f3430d8981188a021c0de8227257e1fbc23e84770fe5021e85985291302311403e808708fa4afc3fa87bd0fbe0c6c3d540878fde186c2e388110cee1f143e9807f2156073404341eba3be07aa1c3c5c713023dec62287f908fa1fba1c1c6b71b2d0dee7e9882086f3174c01191cb03cd0b8e1718cb086ef18843194373837608fa1b3c21500550c162a88304836f06dc02e41a78f0225e2094c129051a00940d38d4a86c7371c4f342bb8576274a1aaca5710d20d8a1a5c04506c10d167948c77016e4b22181cbb306050d065df8bc10c1d07ee0fd8cf6865f403456080b706f10836297820c865b07440e6894c864b37246ef81371b7d0c8e1aa805c862b0d0c02e429788fa07442b3831f052d0c4e6c6860d01450c463008d8d0d350c2e1bc900c8613074491543059a3a027217ec31d0b150bee2fd8a2b05cb1ac48d442c782021dba160c59f0cf10aee35f8a14856f158c2f5847706d615646688c60856713642ea42ad816e0032153c1d10536064c34486ae850b063441e424d8b8a17ec35d8b888383150c35e418d83a202720c5c56111f105d639381d113a10436226844715a9041e4c9809c81a3122c32a409d820e248c04e8f3b122217a4043810b119a360447480d101f622f42e28fbf0dc61c542d2873b0dfe08c4479891d259a10c448c409d810e042c46680c5020e2474840856f124617a40438d8101a203ec45e85c511f21b8c31489210e763ed4966829b013a2462085c087020e360406880fb117a17bc140909b1f7d041e45e8107119a0a0406880fb21ae1a9c850810b1242043430e88d50582248a086c107021624848488107021624842e388bd01a203ec46682810bde021c413810d177223cc0308b91120217c47bd8d751f7d0436043890908862ee4479410b919a034407d88bd010e24247f7802311e64334086844f104d041e0438175031a248449188bd11aa034407d890905122ee44798061050a44140838827034a2244126890105a210144738c92820f05d4068818d1242041c08582b90512049c7ee818b038200aa142c0871212110c21f882700ba0ae431790751fb9093614480d101f622f404389091c0a0b3c480815b08e61254664862b0e35063645e88d501a203ec04389090ba63fbc479810d104e0af422781a517260b441448023055a06320bac08700ca17cc2488f7f1242248c0ba88f300c21bb464487570df21c241424175810e01942f984911efe24840688909021a209c2278737018a24040ba8bfc81a30344247843301a3021c03088bd049a248447986ed0b8a008c2ed87570eb21be438482a722c224042f686292136034406242a79242008c2ed87570d5222f446685ff0d7e072c153800d1e750a9e45e8921004623342288d74850b021c39b920b018a24040ad891d01a22984474424d850a336c12682850c3a248c2e3808700c223cc45e8909104e0404221803d0bbe18d44888bcd0a52246426c8d2b0aae23a47bd88ae850b22f446a892311e6021c4848285104e040422181a5112233ec480916111990a1612682851232151c62f4285849a0a1401e8910850b22f449185e9010e01844798909054e3f0445782e50f02127c14284d2854f13bc45e8087121223a479d867907ba0a162948c5f104d093613a88f3010e242402e843f0b8e018445e882702020a140d288d50c3a248c12689010b0e2e4471c8719119909362f4824d11790a16142805c849b39cc2af824c850b209c47988bd0202021c678890884f711dc54e4091892202420f5c5f103d509d615c8f5a846311f4118427388fe0dda0acc47702b1) (ReplayFast.packedGroup 6 0x8bc095816306c108be129822f0b5e2ed415742538b5a10e4154822f0c060a9417f41558b92171c0ed815484a316b421c814d242508be2d785c7045e094c1288aec845f17242e3808517ba128c11185c70b5a054415e8ba3191a321c3a88c8482c716ac0b18526800b17242e3854b000908b6305860320fd00162e385c91c5600142e385810c5a3392002c5cb0b92008c2c08ce51d0a08b46238005009a044c3ab87270e7a14fc11789e703a2453a117c4d90c1618242bb85610ab627bc55f836903a60ea4117898a809b2ccc2bb8b3a800b17245988023045a311c2e5858119ca3a14305860902261d5c393873d009a45f461e8ab106d200141d443c7888600ba1ddc48b077500be24a802e878715a424f43b78c0232641db869e877717cc8e843b98bf202040e89166876f0ae46c643b5904a274a1d9c3f9092a11621d7c2d307690eb605b861f10b6034460c8049033d0e9e13b8e8683d31bc42fa85eb03d2279a120c44504810e96089875700c24bc21d1ca3301390e0e1c1893a86ab044c3ab86f900460d54736859d0a0e496c348439f90c64c321cbc8510d7e2ef21cac5ed07fd0e4e037844114ad0e462df90e502250e3e0308427037e0eea1c0c06111dd07a601181e8856f17b45e5415d803a05742f9828907121d5c089856f195a150c577415da2920b4400e875702261de42f9815d00c2330c7428af10c2a411c2c685951a162b8a0aecd891d0a2d0c8238af2803b0a242e4801d1bf61e9a00ec15d03ae003400e8381072217cc2c08e85071e36245468aeb056e2b2a1c7ccc326120e520aec15d0726135c984873d0be60e3c6c48061072e17146e84397934a279c0f789b4872b018441c86f082bb0e4c4a784e709d20e442e9815d02510e4e14485f30b92227c53a43918722075c63743918be60a2410a84e50b9231d21c7ca8d15d607bc565430f842a139414485f30b920c3c53a43879f7e169429b43838aca286a1bdc2190a110cd60898757004616fc37886690bda2c5a089d2bf02250ab63f58b248227044c2e7802305322d1401185db05320ab4578844500b90c3e0eb8f4d00190ab6072830f055a008c14c809d141a3ae2187c2ad00460a6459d42ad855a0bae2b790dc855b008c2ed81130b9e0a642e982ad00460a641758bf1162e11d457842eb80460a6496980e50226164c2df86291f6a008c08985990532262c961809c855b266c508898d01fa0de457082ac858b101c0a842ad963a0de44b94297945a221212ec5f905ea0bc411581870981096635f829b01f611f412c8fc11de1096635f88cd00460a4c2cc81130d7e27cc35f811d1275092e2828179153210020f4c1e90b26167c84c424188962b52000c0010bcd08ce0008b70846300046a9400b8002002a114c0012059089e0008626841700045ea41f58002415a0f5cd7d1429078681981f483430c7c0e88567052e168c2d284fb1faa08c20cfc56f016e36c2036c06d146105fe14d85f90d5a1cac0404173823a14920b7c9cb12ce472c5824111801a4c142178238821b0404125410b8676017207ac33500b903b6199805c81af0dcc6a740c9888e017205dc48b0c3e05ec17b8e5c810314bc8ff407f81f6032203ec5c3173900be1038bfd0e3631b2000c819005e000495f807c800300040178cc50e7e1d6410587430e1e01fc04090a517e202ea03ec08100c23bd2017c819000200bc39f875901ad00be000807d05da03b440a807f01022044411820b0eae1ad4384802f0be60a241c48405100630e46de87f881db020482c882280fb01f400080d78416208a05dc80518721fea03ec7d90eae1cf457380bb0eae1a642f985c905120b743e6881900fa1f1410a80d703ae2c8440b40d7855a000203ec07d0aca02e411440bb8fa61d5c35a8d9701ca000205cc1cd0139027e132809c810f170476e403988fe4742017c07f0fa632fc3ec400190420dec000802f018a00e2035c10d00b901960808ad4807300e4017807f010e01943dc87b71f860e0c07d806a810f00bc3dd87d100fe021a032c03900ca1f4a043c7c9215607343d2406585a60192035c7bf0f76069413a878a80cb01fc16286b50d8a2c1c0854039805e1f1c3ea807f0f9e28ec3da402f81da00bc01c806b150a21fc032843a80d700bc0768591013e320c0438065005e03b401c807f010201f46c98d951b1e184495f806a813f00bc07691dc80cb03b401c80650172066c0cf8a85183a1aaa032c0ed005e00e40328af70b8e020403e8bab150a05bc07a8463004a16f4259807d010202ec1e684ed03d62052032c57109660f241e283a6805f03b401c809f005e035c175806481af059460e4065807203b404f802f24ca345a017c065010201f41d38a85042a084c0b2802f21861bd46d58dbb1f0205ca04fc039010201f404f81a10572369a04fc0ed01ae00e403e8111000603b403f8081150a0b2c6d581e102fe3664238848f013e089c11987970f1e1e4c3cd85630025089e03f808100fa18446dd83c71b6a12ec3f387fd044e201a0f0c03900fa020454282cb1b56059407681e08467020403e8b7e822303b401c808100fa068454282cb02ca36ac08881e180fa020488484b31b7605ce69b8db8822317cc01c8a8502e60b2c0b48213042a0b340f088170222018462288d70d0d078603e8081003a078411288150b02))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc43b086cd0d3242945648101020611f4036825c80cf2c5403381130eae1c9c0118069002a072c8cc8b0e80d301a458a806702261d5c39e8211161d01a658a806709de2c5c03489ca80cf2c140598b15162e16fc01182990eae1aa406582bf1396258c0e580150222019c030839e81972c140598291141d02ce0028b15139602dc54b800d039615bc1118b170b9a0bb40118b0f0532258c2b187570ebe283c375873d0e3e17cc2828afb08f64b3458480cb0c662b2422091ef0206040486e805d04d602cc42a8319093206d41cd40cb962a2c5c0118b0f016e2a5c2b182990eae1cf49668b09000a15bc58a80b7001a072c4e58b170046258c50785f30a0a2bec54b81d703aa139406587630e420b442498817257e0bac63a8027159201741f5818306320dfc1e58b50819700142b78b15016e00340e589cb162e008c4b18a0f0be6141457d82990ebe1c7c5878a971002088c17685750af215ec16e90dd00ba09ac1f5844b016621544e6861109320be477580cf03e9021e2b385e914560b940434089863a0172034c96703ba2c12033c005091215b44b3809d06ae28cc507404b800a065a01fc10d0e3500de0e882fc801717a454b8b090cf22b22003c5612599001643980070016182c301803706ba00140a684d500cd001600585ab007e001c01b85c70b920014304835d0a96149c6a8860b0db20eac11f808505be0a940aa40378016182c2e58043007e002c2e485ab0b8e053464a851f1c55001e2e485c7111a0b8401b800b000e1db4034860b0c0618240254007807e017403485c90b8e223491a8007198e0cec66c406980d2022401f85c90b56171c2a58527054a3242044c5c90b8e02245cd888d01130cc401f8cdf000a31ec1238be7001617242d585c700d20d746608cb319aa034c2a5850d0a4e08c40c8822e80d3171c66e85c91c5600fc0028c7b19ba002c2d585211aa2310c102809c807f002c30585cb008600fc00585ad2095011e0118720807f00fc0238069001601c412840699922171c2e5813c80cf002c2e585ad00ce10e474e80eb2205019e0058c8519220d74646860b0c06172c30485ad182212f456a841d14260d02023c03f0016011c6438c8d00ba0ccc642404781ba162201fc03f0c16180c26a403f801617242d585c7006e0d7464a8163006e097c116879c806f17242e385510b8e17246bc4035868e0172019c89b00630404578400b848600d404480310b92171c0058cdd1886052c2a5400b807e02240188047006e002c19880690c7240c481e8067066200140198c73189631c418381f9022900ce198820323c600cc5fb8c56801700c4044800b007e011c01b8331054201a431c9031190e2fdc6424069800a199c6068c0704063fc2033c33118762fdc61b404781120d9428688da807f002c2d6843905462dba019c00518e6478c62d400b807e143401880890662002c5b18c3b188600dc61b813f000a30ac0658b7500ce309c09c8c31054a2f5a005c089066200fc286800500662dac5c38b7316f2015c5bb8307008e07dc0058b66808f00cc0448b8716ee00fc5bc800516d60cc4286804716ce49448f1404796f22ddc183805716e60cc4286800b8a3a2e2c1df8329210600145b5804700162d7a023c18716bd00ce0448331000a172430185c70066063c6398c9b0406032c03486410d4a0c040238c16831f00cc01f808902960cc4286800506ca063c6388203019601a431c9031207a478c62b851d0eca32e20c7c033066214340028307031e07f40fc8c4b0a3a32041df832920f2190c0d841fd80660cc4286800503fa18e4818903d065204541df8c4b0a3a32020fec331000a06c63338c0c831f0c1c01983310a1a080c06580690c7240c4195414b866214340028cdd170231ec66080330406032c6598069060e18e4818903d06520efc66f851d18c604560d8913c811317242e383fd00ba468402e834f068632ba025c413011100fe00288db18fe2e1c0188c470406032c6548cb7006e172430185c718460c0401f86410d4a011e1348223010900fe034804704a500de0c78b77007e2d8a018c031048600d629483648063090c0a583650b5a00c408a84388063172401881bb184100c62e385c90096152c2868243066200c45e38baf006a00145dd82a503fa2eda018c5c7009600143018031057a21cc15183008063171c2e4804b0a96143412183310b5a10e40188005054a00dc62b81fd18e100de0188005054a00dc63181fd18f500de01885c903b6088c002841d04aa3034023863b0c8e00dc6198b9e84ab172c15a82a5054607f45148c5305de30220a5c2430662012c2e485c716f22ddc5c383070a962e04286825516ae39ec2e485cb02960c2a12ac5c903b600142e5860908260cac5aa86df061630847d0812d06e61b740b88b5a8487223402e8243170e095412942438b92171c170404b990a00142e485c718d62dbc01a82a9192a15442a583310a1a321c648804b00222dd409fc63920622fda025c00518d6032c30586030c1215fc0258c9706820efc09f8c1483fb07f4121901916e90aa60028c6b0412027212ac359069e32da129ccb306a233720c7c035006630da025c04b031d08be65182a11921058e2918e2a800b094c00285ab0a46094c117812b000a17242d585c70b5a149c21a825525f6154491f8253000a) (ReplayFast.packedGroup 6 0x2e840898759017603dc00580590b7e346455540f79742044c3ab86b50d52008c02c848513b62aac1d78669016211f406140bb80b228f2058c059142d0266242816d05ae300202cd2bf01ee02ec08280590bd223c202cc0f7022e11d400581130eae02ec04c806108e20164082873d028a27f402c816d1c0a0b44215849305b602c20a2c9ff157608541248940822f02ec2778ba10721041608987570e4e008c0e185950b36041204cc5ef01ee044c3ac80bb09de16fc5d08117028a17340828ab70c52008c08987570e4e3ce418b8321233217343aa80bb02be06cc1438a2702261d8436687551eb2460c528884901320f040678189048e1fb4114410582261d5c18f821f0209051605d802301ee051455d847d03e1051605d802302261d5c39380f709de2e842f786a90b7e3ce48be86f1083e435c4d94117817613bc5d08059022e044c3ab801513ce01842ff411782261d5c39380230176066207bc0bb151602ec79e81130eb201642df8117042a03dc144848502da37ec16d818a822f02ec79e81130eae16fc28386f1137a3ae446181130eae1aa435a80590a0e20c456a8015145202ec79e85bf0de226f475c8471075e23da066c2830b4d02ee02c8fc101ca044c3ab80fb031a463a052c165029101661bc81130eae1c9c01187812332260a025c45508ea0cd200ac48b0c3e00542b78117016e216c0aa804b01760eb40528237216a0162052cfd30916005408b856f016e003402584bf02aa187c42d80bb22760eb444c82d905462d62025c61f002a216c05b848b022e15bc7e9804b19960034735819e8097005444e848b022e12fc59e8237014900560258c19019a005444483c507d20b8a066c015009630647b383e907c20b8a052c059216a3062025c0150916029432d84ad035500567e9848b097e363400a861f00960c0c33281030609012e00a848b097e363411d86650321005695f8fd3009612fc245861f036a00540bd82f71b1a22641708551032a356478682a3054a05140668c19080a09cc40f4017804a005a0a2c61f0916051408841c1a2c2002a0d1c6c50d861c247ac91e70e8105762e287668187007401cd2bf15b900760c292bf003a0cc401c8ad505d62b9427080c315de008c08985cf0eae1d743aa8af11d0a1cf439a8f59259a145c8c485630555030e95f82eb15ca152441c8af1016e07e40d14039a57e203c577830f257e2b9457781130eae2bc439e92cd19861d141b49058803b061495f856f0be620e4116815d03822b9401c8aef02261d5c05b801c8073030c01c8af103472a2c0d1800a83830c3c0e08aee82bb061495f822d0bd608bc0e08ad514520174572821515e23a142e8823110d611340d2826f001602dc0b6815c84630a2415c8a54845f2b5403085f315de008c089830f154e39b43aa8af11d0a18846618f59231231f4005422da57e3f4c5778113061e1d5c572854f15e21cf496688a11985061695f8ae8829b124404a91c7029103de68c800a81bb07442b3805d0a760c6c27e872f0d2e0e1474a822d00be393c0a7814d01ba083c0968dd90876387c72883ed030a033c25a80f6845b01740e8831b00ba348c75483431d5508460a79110814302841b0805c8407089c36d41fd8c1a08fa0fccdfb225d07d600585f1027d01fe03f90d683bb38140054005800a092a0dac005069906c600283d881e300140784197800a44e20c8c0050a09063e00286768317001459a4183800a29d20b7c0050e31058e002871682ab00141ab414b800a251a09fc0051ef503ce00280f2827b00145344139800a1e9a092c0051025046e002906a822b001492c4111800a448a081c0050479024e00285bc80db00142db84c680cf295c378404b800a122c30f857100963dec04a8c1d1e8e024c54c81df1075002e0058fd300cd018e1bd860d0249002e51889cb0016019c73a806318be14a404e842d00c21fac587400b80c621dc03681a500162c5c2f485c5078615a40818111091e074c44a86cf0d8d0446005822300da12d443b8b17034a074c14780c5118d040e25a85e900c22be4475406d80c62bec033848b0016074c277822310ee0bb4859852903b601b413b84eb1d1e1b1417a814122162e5468f40d3881e04041c0400b8016018c57d8877257e2c5c2f48ac907ba15845874037889a0172005c967162e17a443b80630016001402e80670c36122c85992bf0a522b2422383110c1e3dec01b855f01a613d2005c06300ce2c5c1ef8103216614a495f800a820702542b888cb07c60dc2069c8e311d5032e522809c81670b4c126406380c6259c0598b0500ce3624407861b1a1e160437483b681672c14033827100c6259c05b8a97158a018c0338967016e0cc41f58afb152e0f4458b85e90b8a0e8443b82b9257e2b2421f8f1680c7018c58b822305da01b404e81cd121a03145074063962e088c03382ed091639d45828877101e01b413b809d00ba0734031890d141e0eec6c68d1f0a0242ca034c1cd04ca17147b64067961e01a458a8067016e044c3ab85bf0bd62a5c2b186f1257e046a034c067162a044c3ab873d0e4e008c58b8b13161e2c1479c818b04222a5c1c68c3c80cf272c5898b150b7e4b2c08987570de21aa4011816f00ce03140308a0f1a220442033c96701722c5403381130eae1aa45188967053612d458985bf2596)) (q (ReplayFast.packedGroup 6 0x49d20c1c4771e4505de2fc895c82e7389c11f416f86be0cf402e416b99ea08046e9415f87a20172000c00116710556000889882a700040d4415180022d0a0a4c001114d05160008f20827300042cb412980020652092c00115bd048e0008e70823b00041c54117800218b2089c0011e510416000881c81fb000452340f980022a32079c001136103c60008abc81d3000455240e580022caa06bc001169d02ee0008a1e81630004577409b8202470a04cc2b51eb50236000808d25722ce2033c21301790166000834480a300045a4404d80022622025c2cb23b5011e0b5800a807701345984023892a2b5200fce270d66035a00ac97f04ca2902006c48902a9000695f80e501620004030801f002a0ad4011800d06aa003450e8050804f211435f883c801b17cc0628289241602dc10a816901360032011c01f002a0ad40008152802b000408987570d5202c400a8241151e017407e80bb0046101401380b7001a072c1cb8151071d009e03085bf07261bc2011c0b100020054120805d01fa02ec54781130eae1aa403085bf00464c1400681cb03ae009a011c00b0162000400a8a8f0482017407e80bb0076008c273840713ca10d41b482c50926011c24b403b82261d5c35480610b7e13a411c81cb03aa009e15d844100cd008e00a80b10002090402e80fd0032007c0f08f9f056212cc6c1812702a500660128019004e1d1a00ac0b1002a00ec02c80bb004500ee1468027003200942f8840d071203c2011ca1d002a000408987570d52018405885bf0096002c50e800102261d7c38f87570e12018405885bf00ce026456083f90b9a003411c856d09ae0ecc3a789d30502285200ac001003e0bb40588023002a002c02c80bb0076072c1f7405182261d5c354806100a102ee00f907514cd016600080b101fa016418780c480b3002c00f82ed000202c4011803b039602ec006403b81ca044c3ab86a905761afc510803b140d005600f800102261d5c35480610162027439b801509ca03f409c805d00b200341f581cb01ca0e5c2ff89fd140e07ac18c8f0880b30a2c24280b10ba615b405b840123c1005639b806100b2005204cd2d30de1005650e81130eaa3d643ab86a900c216fc07280150de20d549698d710b62492a02cc737143a044c3ab86a900a316fc025c0b7001a072c1cb86f08077110408987551eb21d5c38486f91bfe44c48c4867b0f11007e00080b1003e00ec2b785d30c42044c3ab86a90eb216fc42d80b7001600340e5804b00a60adc15d404b8ba6188442d8b13074900ee00f81130eae1aa400080b1007602dc00681cb072d00ee2e9862102261d547ac8059061e030c144803b0ac605bc42d853d157e2a8c948800a80772d2c42d800b0076072200fc5d30002007c02581e710860144062838280a3008c7dc404b8046007c000866900834afc030401f8002044c3ab86a9016202742df92d3003e03cc3788bb900c1007e96981130eae16fc00681cb03d200340e5877700a22a6a002c0af0be60a5a000c0b1008215b400280e9010612241f283e3003e0264000809d0ba6044c3ab869903ce012c13181ed18323d9c1e482e280974b4c4c581cd0455001602080b11772000404c92d30ada174c2df8005260a17c40918dc3032228740e581130eae1aa437889c104b227ba002c0410162174c6e181130ec21b3402080b11772000404c92d30ada02742e98feb158207644a787cb03720494005800515da012c1688961133228a2002c489000a12fc19740f38b3e17ac4c392c31ccd026602080b7016101065f8804080a3044c3ab86a90d7e0a6c07d91611441010600092bf08ba2afc0008f51066900564c18a331435000605885d300020034028801503aa075c020805d013217cc144830f03060a5422d8128813302c400681cb004603944b182990eae1aa41cb89fd01f24afc503404180a202c4000800d01322fc40208a5909fe279470c8054813301440588001001a2fc402084ff013201544f2840710ad02665cc80f280a30144000c0b117e2002c5dc80010e8a4aec1f183690dee011a000c0b1016e03945f8800b177215b41c2848b00460a643ab86a90b9a17a425a809d020a02640aa80bb053603ec08b800114ae05cc51440018512008c14c87610d9a1d7434a85cd0bb2012c0e488430aca127424d8dc104ca225416a8001041d045e00580b7177215b424585cd0ba6257c2ec88331b8613744e740bb8ba602ea082c0230162174c4b180bb8396370a04cc3830096281a028c0b101ca008c14c8759013a16fc00692af0396258c028800b013234644a8409980164abc01182990eb217342f485bf0a4a346408e864f0522289a028c0e5004602c400681cb12c60a643ac85e90b7e4afc04c89fd1de205dc49d404780460a643ab8709008e096c742400180a20002058c023013a016405d810505321d5c384811701620514905873702b6002c58d87890185051605880bb020a008c02c80e5142e0a643ab86b50d52258c03f829e8163027405d8105022e008c14c87570d52016406280b0822f008c14c87570d52016400a8291016302c44ed8a3312f1041602c8b3a81ef1f5c00540bb8ba6021405d80f70016044c3ab86b50d5201644ed807f0162030c23a8207088a3074052805c81ef044c3ab86b50d5201644ed807f07e602c205dc0591676) (q (ReplayFast.packedGroup 6 0x151c2c040918bca0002047c0010106023c78c854906961e0a047c92d0001022e95f895e803f007c0ed40839e223c5c07a8f0880ff01440f683a680fb0224153406d9c6e000202ac493092a067c02a406783d603b4705406580ca274a02cc1fb02d501467e98000809b057c4b8402b82da0b3a009c101021a0352007c001077604541f5400d9a923c2c1038f1280034afc0268013017617bc0068061009a02c42e180590bf61ac435d800100fe079a000c00d001e000405d806100b2079c0a481be801f016405885c3009a02ec0068061016e17bc02881e6801b0134015819b0c3e079c00780b70ada003405d81bd0cb63ebc7be85b5032a071416884ab0bc6029c7f580c6801f013400081e70056187c0cd80b1001e02ec32d81ab135a1e54044404d813a013411180b101e211f402c81e700da02ec04d91c302aa03ec04c802a809b079c05880f108fa170c02c80d70bd217ec358802b009a0734519829b0176066c062402b8056035a009c083002500ae0f380fd016200ac02c80670176054c03e80f10e92032c026407d8bd201f435886bb075d019e2f4806d0026020c078847d00cd01463148fb507460132010c1d710f2002a007c00f03ce4afc058802100261714062860d010a01442f5856d0c0a016423a87150e1e133c249827b01e102160cc81ab00ab05b4005404784c21dba017c563148500ae015802f0ac60142015c19f0bda11c42478a6d0ece1c1c015802f016209ec028402f892203c2015c48b033e041406b401784c2005a009c059005e02c42e1804708ea17b41448013059e0b44007920b01fa04747ab401380560a242f9813d002500ae0b4815b005e02c4023802109ae13944a7805100b2045c02a8c9f06d20242009c16902ca056c01780b10b86011c2f6800f004217cc04281bd0522188402c80130116124c1b480910056085c08c84cc810b056c02ac051008e00bc05883f90b861dec078402f83ce00bc05c806c805f01b40178bb9028900be00785f300aa00ba029c5ed0b8a17ec3ff8394805f011c5dc802f08ee03c2017c0530c42011c2f68cab01f623bc0f34021805e0084041808501ad00862f981910041022e23a8f76810b003c0428573008d021604280f300da003c0008267010a17a4245856903a6022a046c8ef083a08aa045c08b08ea429407c408b91de08ac07d841d086603e2042c05108ee0004036808b039e0212045c31f214a02c2042c4db0bd215a451540838c0a003c046406d801e0132033c0690139011e0b6804680ab06440624047801e011c2db85b90235011e0cf80470332075a023c02f008e067c007805500161e440bd82db1aca3ecc0ea87a10f5901560178047001e16ec0d4875b1f520df43b885090001011e0cf81c900a900be00780c48043003c042401783d22ffa007d2bf04260084000802f002e05b4089804700a205940ad85c10ef6003c23a80b0801f136c2e08cb506d203c408c800e808f0fe40584017a29230740178083002e08540364017805e020c010800100a2136c089804700ce005c0f3808b0e6217b4058847502b9020e24582da80cf0084033849305a2000402881b1022e0db406b4067a57e019a00bc48b0212005a033cc1d005e122c0bd817901f6019c04180210246011c000805109b6022c39f87430df61bbc11a80f908ee0e62045c1ef01e1019e01782e9004204a4173879d099901560cc800a808f00bc245817b005e122c047808b008e07240e18066808f011c00581a906cd00be017819f02da02f2017c0210002014426d802f024a03a42e080f106d632d2017c05501ca0084000802f0272035c2f484730b824a8209cc02f02b6035c09c8050805f4afc06b80f1029a02c423981e9005d04e61b58c8f14c2271a05ec21312ae066405e800a80ab124404a91c70ae2084c4ab8bfd0f821d2a011c16d183900862f98059016e060c02a802106ee035c0f385c500a204e40a88117004603c209cc0f100a202c41b582eb02720624082c49501c9008602a818303ce171402885eb016e016425a8021036603c423b85fb0e2a1b3437780d70af615e408280fd257e0bac05881e104c2184424e82c702b20bcc10f82328367079c07884770b8a17ac3b387310ab1008602a81e700a202dc02c8151022e06cc2f5802108ee34320d9c4e10b8a342c23a92bf01f101560c185f302da067c02a86550c42070c0e4817b0116019a0c1c18302da067c02a821312ae02f60d981b901790626130825b18aa05620c1d20b016e014402c818301e1008e1b58189004649aa0c1c15b0305078680380b080ab067c0b681e1008e002c2db830d0ade015428441e182da067c0f0422d88fa0324130842882ef13640bb82b28337196c07d861f045a0c0460d8889091605e40cd861f187e03643d1422d9836222406c861f091630fc171422b8b820bea074c47308ee03a2114c331064d01761ad805c843f0f4c02e420786720172100c33f00b907e629a805c83e314ec02e41eb866e01720f4c43f00b9002e235800a83c311b400541d788de002a0eac37500150726253800a838712a400541b9895e002a0d9c4b1001506ae252800a82db05b400541a98816002a0cfc48500150666202800a832b17c4005418d89220b0a036c5b300d902462b68090831711d42c3418989c217442f4802106d60fe439f8c9f0e52) (ReplayFast.packedGroup 6 0x3bc050401980da0064099808300ee053406c4019812214a403692bf00c200442f4812300b6174404e80bf018203d403f8019131e144c50b401981be02d430392bf003202ac677804b10e103d6060809d02460244294806d257e018400885e901ca144c04740c18246046c05f805b0022174409180df04c602d430392bf00fe03d450b801901560304438407f84c6004416988490d8601fc31b40f58ac202fc06f8263016a181c95f8011003202ac4388a1b0183056c677816d05a212540d182f0817f027409180910a5201b495f806113a60ab458d407f892612540cc843480b7027409180df1662037c048852900da4afc03089e10fd62cfa008c01100fe037c09c805b20ea01b495f8b2d0156226c2218af08157270c597811c80b701fc06f8b450022044c83a805a80ff030495f8af1015604dc03f8b3a815701b40088133010603040898077168a045402d40118022024406180b501da4afc09b8b3b01562bc403fc0891e1500465a290750122004405f806d257e018405d807f0a5202744f78b3b03a2025c39c80fe817f027405f8c8b01834afc03680aa817f389c350808300da02d40ce814e8023160404e8011018202fc28a915080ff076c0b0807e81df2adc55f85771561037e061809080c702d43028091018604dc0318ee31c4e007c74d823f01b71e0405440d981b60552057c0ed099d02ae59681e915e1028678e80351e1d024e130815f15a901e603c8d45049e3c1a03cc0f5062a350a03bc0af00c735241008f12805300a408c91bb00c500a6078816e801f003c00d80770141003e007801b004a01e40368127015500960798078801f4afc0db80290a9a06dc01480250036253c05080d9001e142407783eb18360414729400f812606dc05080df0a02003a06fc89f01da0312057c32302163512049c1b700521534056889f043900a6012801b044a00a43e580a101be036405790350126059c94240af803600a43e58025044a02bc548809317f24a120b3c0af2179041e0ed8106829f261459640ef8ada1532028c6070085002695f80a10012020c0a7910301de059a017c051005d00160288004802b014400a400187760002025c051009505a631a800082cb01440f6415980a2078a0aac051121d02a602880a882a701440e3415184ea00020a6c05111ad052602888e4828b0144470413980a2425a09bd2c7000104d646880008267014469c412f80a2210a094c0510c4504966c48000824726fc000411d80a216a208dc05113c504668488000822f01443d4411580a243f2089c0511f0904268858000820b39d4000410386de000207ec8cb000103e6669800081e70ae400040f18bba0002076c61b000103ae0288a2881d3014451340e580a228f2070c051108d035e028884a81ab014452140d180a22902063c5430001030e2a38000817b014413b40bb8a92000205acf89000102c6028882a8137014451c405980a22922027c05113e500f62ef80008013000401e80090a92013c02c834b03bd01660dd804f9bba013c04e8de900b2026c0288001007a00242a38f851c1a152401d40598002014401e80090a8e152495f80bb1f0a074401d8e0c809f02740008ddd007a00242a381f720ea3792024c051015207443c385388013035c00080511c1602740278de90bbe425c46b827700123f043a9912d00920162027c1ff041208146f28cff1aa2377201ecdfd1c1203d47014037807a0002005c00b15aa02ec01b804f014b1584574404f809e002c56a80bb006f0004028808305722b7404e886b101e060401b88e504ee257c69e81cd04323a3201bc0010c3600dc068404f80a200040058ad5010602ec04e805503a20ae443584ef0c3628a424580a5030202c40d6868f1a4a257c09f83d50206132c5458879009d029600083df15ca02043928731259a2ba202ac8fb000100de189868e801701440008a290176020c15c803705a221ac0d2800b1f9900de0008083057221ac0288037096a018405d8a290b8a069405a8c7923d60b4c39186cd1392027402888e5140e2ba42b080c2806f020c05d8001057221ac0288a29034a00dc0058a511392027402888e5140e45240528ae902b605b4661827d1515002e02884b500c228a4365871f18ce130c0cc819f09260154005815b1f86281a05dc9bd0002020c15c883d017a02ec2218f2f00a202ec05e84b500c226540008083057220f422182d318f21c6c384898f05120b3c0ad878902d902f604182a30002014406a80bb010602f451482b9107a069406340bd8002020c15c883d0886031c05e8e4081af000415c808281ab02ec06a80d7088626f206bc05101aa03ec05d80d7031628a40d28e7881af035406b819f017604b473c81a51cf221c402180e101d6359c43a8e4081af0144096819f010602ec0b88043167a359c7578e79026a069472088b5054a28fa06ac00101060ae441e40cb8b421312063ce171cf204cc09b8dce817b04bc70440bb8176274a02ec0c90112017205dc6fd000102e6859800081630004245861b118102660448ad0811f01444ca40838002020c0488549011e3a6404e80990162074459d40b1813227ba04dc1d113dd026600080830122151c04c85811e35026600080830122151c0478e99013a02640e884de8133000404180910a92151c04c803b1e35026600080830122)))) (q (q (ReplayFast.packedGroup 6 0x1b4c6ed402182ca005c00d80c3001e174405d835d0bd2017c95f80a900da02740ed8049048a098c00b85291caa377c9708eab1d5e3ab4067818702520c8418b841700ae0ec410685450416079407382268037007c012807b003602b410d4019803202740168e691b9602d4732401d88ea06ac0574017803e02e4011801d107a226c00b8833013a05640e6890d018a211200bd2bf0042007444d85e9110621ac030883d0046224c05b885f1ac602cc4228059006e005a011c01d01ad008695f801d107a226c435888b050a008442f890308fa021a010d2bf003a222c41e889b050a17a406b886b236600840ac80bd1a8e076c0a9805500c23d5c04692e080434afc00e888b107a226c14285e901ae15c40c68845000201847e080fb13aa23ba00ec0b9257e00bc2f480230042040407585c500c201940d2801d14ae01ca00ed2bf0042008c08080eb00ca0694030802f0bd200c456e80b7003a281c66180b280634afc04e80610bd203ac2e281d1051e281c144803111fe0b44167802b02b612540294031a57e0292017d2bf004600c401040238172274c02592bf137a008c017803d93de0484047402f8172274c221802305a20a24167807113dd008e95f80210172274c4de8443011e0694096803d00a239a403f813080434afc011809d13de26f40478021131e00bc0c080c900de19bc528402fa57e27bc04782d30bd220e405c806113a6069447f80371cc1008695f8023011e26f44f7802f051202e44e981a508862244010406f834a02e44e9402fa57e02e4030802313a64afc4f785e9011e20e4498809d06c62be2011c0b9005d00860cf8023004101660cf8289004317cc0cc816d03ae065c0104023a57e01841e38022805f4afc02c80eb00de110c03080bf025a027401780e503a23bec2788098805f4afc02c80eb00de110c03080bf012a00bc05b80e8812b4afc02c80eb00de110c030812f017d016695f80590bd202e403080950182027401b803f15ba074456988ee807f0694221803f1122043424981990cda050c21b40c1812a069405c809d00b74afc03580610302004c0a380cb0ce20f3c40486cb00b62ff45454095817201be02c85e90182025403740c1a57e027456a8061017e034c03581d1006e2c6a04ad2bf0172027456a8061012a030458d807d83e201f2060c0b9016e2a1a04ac0b9006e3bbc5924059a57e016405c8061025a02745788b2d0886069408680130d8a06044e480372446082404a40bf870e16742cf909e816b107495f81488157347c36c8b951b363a3474486d31d15026e00880a91f2e1cbc358829b00cf1e1c0474005803e019c04185290aee14342f489e7000a02ec04e80d5112600ec0e880a1130625a486a809a814306b4370813b02ed0016050857713ce001403385290a1a035404e8983030209940e6820f0d261a5435486c90536272407d8101126a32ac74240a1803e419a002c01f0a1a41a42868067000a02740c090750141001600f808300f61b645ca8219241200140fe865501f102860558515014234d2055cd5f01434afc064850d1d01026e95f8ae90cf204fc07740678136027405581f9257e15dc286801f15d2137c44981010302019c0e582190536340c357832f0dfe08b455b406795d2224c064809d030204040fc80a100ce34a40e69155130502ae01b809a807f0694221803f183d026e95f809d013615dc286803b15d2007c26f80b9112607440808935231e069422186c50e36307c3088fcc8137027495f80eb013607e4047809f003e04040c080c9014235a4033c0931c9e019c70040a19abe024c703409f803e035a04dc08f257e02e404d801f01ae03ac2218101006e039429781d101333ac404ac30b1c1d00a601b80c8801b00a40064025804a0032049c211001902465b0800c810703c4006407f8546003203cc9e70132276a03bc1810192355a00cc019001901ce075806d256901c60ad826d02d901b60758063813e257a005c00b10dd016e075895f013e0bd2026c1811a0233e40648148809706940474045801a03cc36c860d1279010e41e81a513a5007e079800c803303cc0ac401581da157c2458110802315f40d3400f802a0272006c00f001a037c83a400d8022006409b81db0019006683a800e801b004405a86070c0a024403680190106447c0064019826e02f4031810b1dc2036c74b40118022003c05a8605012241d4061800d022e35440b9401184ae003e0078a2f02563e52007d2bf016a181c008804302a2003c00892bf016a181c021807100e6303a008c00f0246006404e899307aa011400c809d13264afc0078123003e072c54080df012214a403680110bd2012c58d8add0886222a025c061006b123428984d913c1007e0078123003202744c983d5150202d400f860700da4afc02280351c7639bc2218f3d15b901167ee812702ae1f2a01ac0951679007e00781230032041a007c00f001b01e4006400f803202d430385fd0c0a0244713800f047e0dcc00f81af008a13fc0568221029604f4166817a801f02d430280910c0e01b488f8035008a003c0ec4035a57e01b405a86050122181c88f8083006a057c0268093013602741328ede806b01b405a86050122181c88f80831c4e06741da804b026e0274645832d006a3a52025c06d016a18140488607223e020c713819d0b02) (ReplayFast.packedGroup 6 0x160f9800b001a00140088101000d004600280130016000c0068b3b003222ac0084019803a0064555401d805a063450b4019870a2e840234011813a002c00881db017a3a3c06480068027002c238801d0081001604e800b001a005c294808902ea1b940e880130bf211c4020847509fa0e74084872f079e1ac4002829b01f6070400f88448027005c294807d0a56144a005c039001a0274010801709160424006809d03a214a4001801f001604d40c081ad0116006406e86750026292a010c0170a5201043f58184803300f495f81b4802700f409f400ba57e21aa004d2bf15c9001e00f888a800b060402e4003801a0394001809d002e00f4294818f009e21ec06a4003a57e0394075800d01d202740d08101013d0006000800501ca4afc00280eb013a00dc00180b701d2098400f809f062601da002c01f000a003400180010a1a005c0178581007600240038b3a801300f409f87390d3d001e5d08007007211f45554007966e05744f48b32800b4afc0018037000a001c00480b7155e0fac00581e9110500262b7803701461434092858120d21a7a003d2bf000a000c2b780370a1a032403580a3024a3a144544005800615bc01b8007013a00dc0068003003206042868013000a00dc189800880274afc030803703022cb40d2801315e1006644d92bf007a0084030803710d6220c05b83110caa217c557819f04c20062010c56f006e001e051869b0249000e001898b001a0004001809d003e05940e692bf002e14a40198b3b00460a6c01b86ad030238a2001c09d007a001c00285e90a1a00340108025006e007c001817d05a20b4c01388452572077479a847500d220ca013c0c90069000e01b850d028a000c01481810011009601080070002003400f80a9004e040401240278002222a012c017017a007c0ed800d00220a6c74786a901561b140a082f4804300840038005001a007c012810101ad009695f80bd006e143400680250396073405880c9030200c4001804d1ad635fc72989f0804b035c95f80bd006e143406481810062000c0268d271ca62b043b4402180020392003c09d257e00840038a07007a4afc07580050002143495c81db120a02f40318a9e80434afc075800d05a629144af4007801a292c0108007257e21b2010d2bf0a620032003d2bf01d600142e88b0d0bd2018c0be82d1140e257c144806908ee00aa000d2bf0002009479e92bf000203ac0108005001a174404e81d1161a14bc01285e90102144c39283b90e6209fc01380071511009e95f8ef10ace001404b829d08ee03da012c09d007a4afc00080eb004200142e8800d0a5e07445868025031e04fc50285110aaa0b441b480a6804b00f495f800101d60084002800d0ba2074458685e9031e4afc29780eb1272007c05088448043000495f8af08003003404e802101f6040400f8001004e20d40128fc110c10096006809d03a214bc23e8024804f00f400f81d10a5e15a46098d130e5e2114358818f05260b044304001807a007c00680210202027429785e90002063c33c885e8003000400285d1003e00340108101013a07444228027161a1ab493480b08003008407d8fc1000a174400f800d0042040404e81d10a5e00044228027161a1ab4070872b0a7d000600285e9001a0084080809d03a214bc14480430002157c14e807505a211d40154043a57e01842f4801f0cf2327442e403d8106005a012c567012d008e00f889a8043003404e803d0a5e07448c784d90b8a00840118043010213e48cc85f5062e0c84208829b0d4e2d2c2e880cd0049010e0068309013900f60e8817e8047008429781d1231e136401184f923320c5c190910505361abc37f842307f62d2c012c7790e66001430985170a320ef402b81e5040608a2011c72d0e5e1bfc358921a804314bc26c80890325003604e800d002e008c06389e0801b0084006803713b50036006800513dd003695f80250a1a00844ed89bd00ce007c006883c804b143401289ef000a007c41e8035830200c60188113241235aa018cefd0b0a34fa017c54d002d009600b8023257e02ec00f8bc91079008e4ed802193de0d4c01080bd09de076c04780e3002e020c008802302d202247444023802e023c01080e3017a13bc0ed80111d1e17a41a982c90a5200d420c8e8880434afc4f78017010626f4010800513c20094011847503e9008e95f89bd002e020c0b480890a52008a016c0170106058a012d2bf137a005c041800513c205a40448529135e11f4011cad113cd008695f89bd13de17a400b80830a5217042778021007a008c0b48089004a047c4d7847d0691009695f89bd0112005c29484ef004a274c24480af092618643bc8727021d009695f89bd002e14a423c807880474afc4f78021131e26f404785e9002e14a4277854d13c2174433c83f7135e040c00f80428043279c95f89bd002e020c0c789af063e14a43c6401b8186005a00cc4951375003600b80bb0ade060406480a3001316046b5400380064afc00b80930186003c05d809101f60274294804507ca2aa404d400382ca000c00f92bf013a019c036801702b22e54080807f0012076c008832480134afc03680170176031c00680c9001e2da40028e108007005c00c801b06ba008400f81590db24afc00b80bb03b601b404e80670022040400480031bb2)) (q (ReplayFast.packedGroup 3 0x4c4ba401f803a0034080801e80430014245847508fa06ac04280fd13f1007e00280070916040c0578ba1035611d405f401d800200240008b1f000e000c00e804100320034080803e803b0004007401980022d12008c005003600045a28005000e000c00680010036004400740139c360012008c007000a005c04e8529003600245988101035a06844bf8ab1031a00b450c400f803e223a005c2791689001e01b8005803e001400b80c70002223c0038005002e031c04e800103020024064848b062204d4092800f017a34fa003c005002e031c0008b1f000a007c00b80c7001a027400080d10012223c08081a500b5) (q (ReplayFast.packedGroup 1 0x170c00e8017013a14a400c85e9002200340018101003e050467d802100261b14179800b166200542894013800e003404e86a90de20a6c5d081d1039a) (ReplayFast.packedGroup 0 0x2801b0002002400780070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32742 : (runProg 6 (evenMask 217) (s32742,get4 s32742 0) p32742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h78 h80 h84 h85 h90 h91 h94 h98 h99 h107 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u21 := (R u85 Z1023 85)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s32742 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4637 u56 56) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z980,Z5544,Z980,Z980⟩,⟨(R u121 Z2117 121),(R Z6280 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3198 126),(R Z7150 u98 98),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4885 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5707 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2380 126),Z6530,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3471,(R Z7497 u108 108),Z3471,Z3471⟩⟩,⟨⟨Z456,(R (R (R Z5169 u56 56) u84 84) u120 120),Z456,Z456⟩,⟨(R (R Z1656 u80 80) u94 94),Z5823,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2599,(R Z6744 u108 108),Z2599,Z2599⟩,⟨Z3715,(R (R Z7734 u28 28) u99 99),Z3715,Z3715⟩⟩,⟨⟨Z705,Z5305,Z705,Z705⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6014 u108 108),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6894 u99 99),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z3895⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4723 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u85 (R Z1075 u69 69) 85) u117 117),(R (R (R Z5585 u56 56) u120 120) u127 127),(R (R u85 (R Z1075 u69 69) 85) u117 117),(R (R u85 (R Z1075 u69 69) 85) u117 117)⟩,⟨Z2157,(R Z6340 u80 80),Z2157,Z2157⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7211 u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z314 7),(R Z5060 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u91 Z1372 91),(R Z5734 u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2425,Z6584,Z2425,Z2425⟩,⟨Z3546,(R Z7532 u99 99),Z3546,Z3546⟩⟩,⟨⟨(R u107 Z523 107),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1732,Z5845,Z1732,Z1732⟩,⟨(R Z2661 u123 123),(R Z6796 u28 28),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3763,(R (R Z7769 u98 98) u99 99),Z3763,Z3763⟩⟩,⟨⟨(R u71 Z751 71),(R Z5361 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1965,Z6060,Z1965,Z1965⟩,⟨(R u57 Z2945 57),Z6965,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4819,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1129,(R (R Z5644 u56 56) u120 120),Z1129,Z1129⟩,⟨Z2254,Z6384,Z2254,Z2254⟩,⟨Z3357,(R Z7283 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z5752 u127 127),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R Z2477 u64 64),(R (R Z6638 u99 99) u108 108),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3613,(R Z7591 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z564,Z5250,Z564,Z564⟩,⟨Z1826,(R (R Z5865 u117 117) u127 127),Z1826,Z1826⟩,⟨(R Z2691 u56 56),Z6837,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3806,(R Z7811 u98 98),Z3806,Z3806⟩⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R (R Z5381 u90 90) u127 127),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R u7 Z1997 7),(R Z6132 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7040,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4230⟩⟩,⟨⟨⟨Z160,(R Z4858 u127 127),Z160,Z160⟩,⟨(R u71 Z1175 71),Z5680,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2332,Z6432,Z2332,Z2332⟩,⟨Z3422,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3422,Z3422⟩⟩,⟨⟨Z387,(R Z5140 u84 84),Z387,Z387⟩,⟨Z1582,(R Z5778 u127 127),Z1582,Z1582⟩,⟨(R u57 Z2518 57),(R Z6700 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3649,(R (R Z7690 u28 28) u99 99),Z3649,Z3649⟩⟩,⟨⟨(R Z621 u14 14),(R Z5276 u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R (R Z1866 u98 98) u99 99) u108 108),(R Z5972 u80 80),(R (R (R Z1866 u98 98) u99 99) u108 108),(R (R (R Z1866 u98 98) u99 99) u108 108)⟩,⟨(R u62 Z2777 62),(R Z6867 u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3864⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5409 u56 56) u90 90) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2061,(R Z6206 u99 99),Z2061,Z2061⟩,⟨(R Z3119 u123 123),(R Z7097 u28 28),(R Z3119 u123 123),(R Z3119 u123 123)⟩,(R (R Z4501 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4662 u56 56) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z989,(R Z5550 u127 127),Z989,Z989⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6298 u80 80),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3204 126),(R Z7163 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z270,(R Z4890 u117 117),Z270,Z270⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5713 u117 117),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u126 Z2388 126),(R (R Z6544 u28 28) u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3500,(R Z7514 u98 98),Z3500,Z3500⟩⟩,⟨⟨(R u78 Z473 78),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u1 Z1666 1),(R (R Z5829 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2611 u98 98),Z6751,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3735,(R (R Z7743 u28 28) u98 98),Z3735,Z3735⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5310 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1927,Z6024,Z1927,Z1927⟩,⟨(R (R Z2876 u120 120) u127 127),Z6898,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z3979 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4768 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1101 u21 21) u30 30),(R (R Z5614 u56 56) u120 120),(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,⟨Z2162,Z6352,Z2162,Z2162⟩,⟨Z3321,(R Z7223 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z319 71),(R Z5066 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 Z1384 91),(R Z5739 u117 117),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2431,Z6594,Z2431,Z2431⟩,⟨Z3564,(R (R Z7539 u98 98) u99 99),Z3564,Z3564⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z5198 u90 90),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨Z1788,(R (R Z5849 u117 117) u127 127),Z1788,Z1788⟩,⟨Z2666,Z6804,Z2666,Z2666⟩,⟨Z3778,(R Z7777 u99 99),Z3778,Z3778⟩⟩,⟨⟨(R Z780 u14 14),(R Z5366 u90 90),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1975 u98 98),(R Z6076 u99 99),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u121 Z2950 121),(R (R Z6997 u28 28) u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4834 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2258,Z6400,Z2258,Z2258⟩,⟨Z3375,Z7368,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z339 7),(R Z5108 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1485,(R (R Z5765 u56 56) u120 120),Z1485,Z1485⟩,⟨Z2488,(R Z6652 u99 99),Z2488,Z2488⟩,⟨Z3617,(R Z7595 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z574,Z5258,Z574,Z574⟩,⟨Z1830,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1830,Z1830⟩,⟨Z2706,(R (R Z6844 u28 28) u108 108),Z2706,Z2706⟩,⟨Z3824,(R (R Z7823 u99 99) u108 108),Z3824,Z3824⟩⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R (R Z5393 u90 90) u117 117),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R u71 Z2018 71),(R Z6144 u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7068 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨Z164,(R Z4864 u117 117),Z164,Z164⟩,⟨Z1203,(R Z5689 u117 117),Z1203,Z1203⟩,⟨Z2342,Z6448,Z2342,Z2342⟩,⟨Z3428,(R (R Z7457 u80 80) u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1591 91),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2542 121),(R Z6723 u98 98),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,(R Z7698 u99 99),Z3663,Z3663⟩⟩,⟨⟨(R u78 Z631 78),Z5290,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1871,Z5980,Z1871,Z1871⟩,⟨(R u62 Z2790 62),(R Z6879 u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3874⟩,⟨⟨Z940,(R (R Z5413 u90 90) u117 117),Z940,Z940⟩,⟨Z2074,(R Z6220 u108 108),Z2074,Z2074⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7123,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4537 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4683 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 Z1050 85),Z5566,(R u85 Z1050 85),(R u85 Z1050 85)⟩,⟨Z2138,(R (R Z6310 u28 28) u80 80),Z2138,Z2138⟩,⟨Z3231,(R Z7169 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u78 Z291 78),(R Z4897 u127 127),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u121 Z1280 121),Z5725,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R (R Z6554 u28 28) u108 108),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3506,Z7520,Z3506,Z3506⟩⟩,⟨⟨(R u78 Z484 78),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R (R Z1706 u98 98) u99 99),(R Z5833 u117 117),(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,⟨Z2620,(R Z6760 u108 108),Z2620,Z2620⟩,⟨Z3741,(R (R Z7749 u28 28) u99 99),Z3741,Z3741⟩⟩,⟨⟨(R u7 Z722 7),(R Z5346 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1937,Z6030,Z1937,Z1937⟩,⟨(R u57 Z2936 57),Z6926,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4010⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4780 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 Z1106 85),(R (R Z5629 u56 56) u120 120),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R Z2187 u98 98),(R Z6362 u28 28),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3331,(R Z7261 u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u71 Z327 71),(R Z5071 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z5744 u56 56) u120 120),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u107 Z2440 107),(R (R Z6604 u98 98) u99 99),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3570,(R Z7562 u108 108),Z3570,Z3570⟩⟩,⟨⟨Z548,(R (R (R Z5205 u56 56) u90 90) u120 120),Z548,Z548⟩,⟨Z1818,(R (R Z5854 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2674,(R Z6810 u98 98),Z2674,Z2674⟩,⟨Z3784,Z7789,Z3784,Z3784⟩⟩,⟨⟨(R u1 Z814 1),(R Z5371 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1984 7),Z6104,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2958 121),(R (R Z7012 u98 98) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4845 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1161 71),Z5661,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2262,(R Z6412 u28 28),Z2262,Z2262⟩,⟨Z3385,(R (R Z7403 u80 80) u98 98),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z343 7),(R Z5119 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1553,Z5769,Z1553,Z1553⟩,⟨(R Z2504 u80 80),Z6669,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3632,(R (R Z7605 u98 98) u99 99),Z3632,Z3632⟩⟩,⟨⟨(R Z593 u80 80),(R (R Z5265 u56 56) u120 120),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1834,Z5890,Z1834,Z1834⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6856 u98 98) u99 99),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3837,(R Z7843 u108 108),Z3837,Z3837⟩⟩,⟨⟨Z879,(R Z5397 u90 90),Z879,Z879⟩,⟨Z2041,Z6164,Z2041,Z2041⟩,⟨(R u57 Z3029 57),(R (R Z7078 u80 80) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4371⟩⟩,⟨⟨⟨Z185,Z4876,Z185,Z185⟩,⟨Z1210,Z5693,Z1210,Z1210⟩,⟨Z2348,(R Z6502 u98 98),Z2348,Z2348⟩,⟨Z3437,(R (R Z7467 u80 80) u98 98),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z424 65),(R Z5152 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5787 u56 56) u120 120) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2572,Z6731,Z2572,Z2572⟩,⟨Z3689,(R (R Z7708 u98 98) u108 108),Z3689,Z3689⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z5295 u56 56) u120 120),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1898,(R Z5992 u28 28),Z1898,Z1898⟩,⟨(R u126 Z2818 126),Z6885,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3878⟩,⟨⟨(R u91 Z958 91),(R (R Z5417 u90 90) u127 127),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2080 u120 120),Z6244,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7138 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4551 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R (R Z5578 u56 56) u120 120),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨Z2147,(R (R Z6324 u80 80) u99 99),Z2147,Z2147⟩,⟨(R Z3235 u64 64),(R (R Z7198 u80 80) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4901 u56 56) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1313 u30 30),Z5730,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2411,(R Z6568 u28 28),Z2411,Z2411⟩,⟨Z3528,(R Z7526 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R Z515 u43 43),(R (R (R Z5184 u56 56) u84 84) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1723,(R Z5837 u127 127),Z1723,Z1723⟩,⟨Z2635,(R (R Z6785 u80 80) u98 98),Z2635,Z2635⟩,⟨Z3758,(R Z7761 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u71 Z745 71),(R Z5353 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1949,(R Z6044 u80 80),Z1949,Z1949⟩,⟨(R u57 Z2941 57),(R Z6940 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4792 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1115,(R (R Z5635 u56 56) u120 120),Z1115,Z1115⟩,⟨(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123),(R Z6372 u98 98),(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123)⟩,⟨Z3351,(R Z7270 u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5080 u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1430 91),(R Z5748 u117 117),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2461,(R Z6626 u98 98),Z2461,Z2461⟩,⟨Z3595,Z7586,Z3595,Z3595⟩⟩,⟨⟨Z555,Z5225,Z555,Z555⟩,⟨Z1822,(R (R Z5860 u56 56) u120 120),Z1822,Z1822⟩,⟨Z2681,Z6817,Z2681,Z2681⟩,⟨Z3799,(R (R Z7800 u98 98) u99 99),Z3799,Z3799⟩⟩,⟨⟨(R u65 Z840 65),(R Z5376 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1992 7),Z6120,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),Z7024,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4199⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4852,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R Z5668 u117 117),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨Z2316,(R Z6420 u98 98),Z2316,Z2316⟩,⟨Z3412,(R (R Z7413 u28 28) u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z364 71),(R Z5128 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1569,(R Z5773 u127 127),Z1569,Z1569⟩,⟨(R u57 Z2509 57),Z6682,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,(R Z7623 u108 108),Z3642,Z3642⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z5270,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1838,Z5964,Z1838,Z1838⟩,⟨(R Z2743 u21 21),(R Z6861 u98 98),(R Z2743 u21 21),(R Z2743 u21 21)⟩,Z3860⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5404 u90 90) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2053 u56 56),Z6182,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7087 u98 98),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R Z4459 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4881,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5701 u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u62 Z2360 62),Z6516,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3445,(R (R Z7479 u80 80) u108 108),Z3445,Z3445⟩⟩,⟨⟨Z436,(R Z5165 u84 84),Z436,Z436⟩,⟨Z1650,(R Z5819 u117 117),Z1650,Z1650⟩,⟨Z2584,Z6737,Z2584,Z2584⟩,⟨Z3708,(R Z7723 u108 108),Z3708,Z3708⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),(R (R Z5300 u56 56) u120 120),(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R Z1918 u117 117),(R Z6002 u99 99),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2839,Z6890,Z2839,Z2839⟩,Z3882⟩,⟨⟨Z973,Z5537,Z973,Z973⟩,⟨(R u57 Z2089 57),(R Z6264 u98 98),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3191 62),Z7144,(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R Z4579 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4639 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z982,Z5545,Z982,Z982⟩,⟨(R u121 Z2119 121),Z6284,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3200 126),(R Z7153 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z247,(R (R Z4886 u56 56) u120 120),Z247,Z247⟩,⟨(R u57 Z1245 57),Z5709,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 Z2382 126),Z6532,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3472,Z7499,Z3472,Z3472⟩⟩,⟨⟨Z460,(R (R Z5171 u84 84) u127 127),Z460,Z460⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5824 u117 117),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R Z2607 u98 98),Z6746,(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3725,(R Z7736 u28 28),Z3725,Z3725⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6016 u108 108),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6895,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,(R (R Z5595 u56 56) u120 120),Z1076,Z1076⟩,⟨Z2159,(R Z6342 u80 80),Z2159,Z2159⟩,⟨Z3317,Z7216,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z315 7),(R Z5062 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u91 Z1373 91),(R (R Z5735 u56 56) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2427 u43 43),(R Z6586 u108 108),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3547,Z7534,Z3547,Z3547⟩⟩,⟨⟨(R u91 Z525 91),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1734,(R Z5846 u127 127),Z1734,Z1734⟩,⟨(R (R Z2663 u99 99) u123 123),(R Z6798 u98 98),(R (R Z2663 u99 99) u123 123),(R (R Z2663 u99 99) u123 123)⟩,⟨Z3764,(R Z7771 u98 98),Z3764,Z3764⟩⟩,⟨⟨Z775,(R (R Z5362 u90 90) u127 127),Z775,Z775⟩,⟨Z1966,(R Z6062 u28 28),Z1966,Z1966⟩,⟨(R u57 Z2946 57),Z6983,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4046 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4822 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2255,(R Z6386 u108 108),Z2255,Z2255⟩,⟨Z3359,(R Z7322 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z336 7),(R Z5104 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1470 u30 30),Z5761,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2478 u64 64),(R (R Z6640 u99 99) u108 108),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3614,(R Z7592 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R Z569 u28 28),(R Z5254 u117 117),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1827,(R (R Z5866 u56 56) u120 120),Z1827,Z1827⟩,⟨Z2694,(R (R Z6840 u28 28) u98 98),Z2694,Z2694⟩,⟨Z3808,(R (R Z7812 u98 98) u108 108),Z3808,Z3808⟩⟩,⟨⟨(R u65 Z851 65),(R Z5390 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2007 71),Z6134,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7042,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4242 u56 56) u120 120)⟩⟩,⟨⟨⟨Z161,Z4861,Z161,Z161⟩,⟨Z1182,(R (R Z5684 u56 56) u120 120),Z1182,Z1182⟩,⟨Z2334,(R Z6434 u108 108),Z2334,Z2334⟩,⟨Z3424,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z389 1),(R Z5141 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1584 91),(R Z5779 u117 117),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2522 57),Z6708,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3651,(R (R Z7693 u28 28) u108 108),Z3651,Z3651⟩⟩,⟨⟨Z625,Z5286,Z625,Z625⟩,⟨(R (R Z1867 u98 98) u99 99),Z5974,(R (R Z1867 u98 98) u99 99),(R (R Z1867 u98 98) u99 99)⟩,⟨(R u62 Z2780 62),Z6869,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3866⟩,⟨⟨Z917,(R Z5410 u90 90),Z917,Z917⟩,⟨Z2067,(R Z6208 u99 99),Z2067,Z2067⟩,⟨(R (R Z3120 u108 108) u123 123),Z7098,(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩,(R (R Z4502 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4663 u56 56) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z992 u28 28),Z5559,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u121 Z2126 121),(R Z6300 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3205 126),Z7165,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4891 u56 56) u120 120),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5714 u56 56) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6548 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3501,(R Z7515 u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u78 Z477 78),(R (R Z5177 u84 84) u127 127),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u1 Z1672 1),Z5830,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2612 u98 98),Z6753,(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3737,(R (R (R Z7744 u28 28) u98 98) u108 108),Z3737,Z3737⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1928,Z6026,Z1928,Z1928⟩,⟨(R (R Z2877 u117 117) u127 127),Z6899,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z3983⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4771,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1102 u30 30),Z5625,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2183 u98 98) u108 108),Z6358,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3322,(R Z7244 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z320 71),(R Z5067 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5740 u56 56) u120 120),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u107 Z2432 107),Z6596,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3566,(R (R Z7542 u98 98) u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R Z5200 u90 90),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R Z1789 u43 43),(R (R Z5850 u56 56) u120 120),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2668,Z6805,Z2668,Z2668⟩,⟨Z3780,(R (R Z7778 u99 99) u108 108),Z3780,Z3780⟩⟩,⟨⟨(R Z782 u14 14),(R Z5367 u90 90),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R Z1976 u98 98),Z6080,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u121 Z2951 121),Z7003,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4835 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1148 7),Z5653,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2259,Z6406,Z2259,Z2259⟩,⟨Z3380,Z7383,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z340 7),(R Z5110 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u85 Z1487 85),Z5766,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2501 u108 108),Z6656,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3618,(R Z7596 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z575,Z5261,Z575,Z575⟩,⟨Z1831,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z1831,Z1831⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6846 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3830,(R Z7825 u99 99),Z3830,Z3830⟩⟩,⟨⟨Z864,(R (R (R Z5394 u56 56) u90 90) u120 120),Z864,Z864⟩,⟨(R u71 Z2019 71),Z6148,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7073 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R (R Z4302 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨Z166,(R (R Z4865 u56 56) u120 120),Z166,Z166⟩,⟨(R Z1205 u56 56),(R (R Z5690 u56 56) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2344,(R Z6494 u28 28),Z2344,Z2344⟩,⟨Z3430,(R (R (R Z7461 u80 80) u98 98) u99 99),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z415 65),(R Z5149 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1603 u127 127),(R Z5784 u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2547 121),Z6725,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3672,Z7700,Z3672,Z3672⟩⟩,⟨⟨(R u78 Z632 78),(R Z5291 u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1879,Z5986,Z1879,Z1879⟩,⟨(R u62 Z2792 62),(R Z6880 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3875⟩,⟨⟨(R Z941 u27 27),(R (R (R Z5414 u90 90) u117 117) u127 127),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z2077 u120 120),Z6224,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7128 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4698 u56 56) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u85 Z1051 85),(R Z5568 u117 117),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z2140,(R (R Z6312 u28 28) u80 80),Z2140,Z2140⟩,⟨(R Z3232 u64 64),Z7172,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z292,(R (R (R Z4898 u56 56) u117 117) u120 120),Z292,Z292⟩,⟨(R (R Z1310 u28 28) u30 30),Z5726,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2401,(R Z6560 u28 28),Z2401,Z2401⟩,⟨Z3509,Z7521,Z3509,Z3509⟩⟩,⟨⟨(R Z490 u90 90),(R Z5181 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1713,(R (R Z5834 u117 117) u127 127),Z1713,Z1713⟩,⟨Z2623,(R Z6779 u80 80),Z2623,Z2623⟩,⟨Z3750,(R (R (R Z7750 u28 28) u99 99) u108 108),Z3750,Z3750⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5348 u90 90) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1942,Z6031,Z1942,Z1942⟩,⟨(R u57 Z2938 57),Z6929,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4011⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4781 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1108 85),Z5630,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z6364 u28 28),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3333,Z7263,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5072 u84 84) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5745,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R Z2451 u127 127),(R (R Z6614 u98 98) u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3589,Z7566,Z3589,Z3589⟩⟩,⟨⟨Z550,(R Z5206 u90 90),Z550,Z550⟩,⟨Z1819,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1819,Z1819⟩,⟨Z2675,(R Z6811 u99 99),Z2675,Z2675⟩,⟨Z3786,(R Z7792 u108 108),Z3786,Z3786⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5372 u90 90) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u7 Z1986 7),Z6108,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2959 121),(R Z7016 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4186 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4846 u56 56) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1163 71),Z5664,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2264 u43 43),Z6414,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3386,(R (R Z7404 u80 80) u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z344 7),(R Z5121 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1557,(R Z5770 u117 117),Z1557,Z1557⟩,⟨(R (R Z2505 u80 80) u108 108),Z6672,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3633,(R Z7613 u99 99),Z3633,Z3633⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z5266,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1835,Z5956,Z1835,Z1835⟩,⟨Z2722,(R Z6857 u98 98),Z2722,Z2722⟩,⟨Z3854,(R Z7844 u108 108),Z3854,Z3854⟩⟩,⟨⟨Z882,(R (R (R Z5400 u56 56) u90 90) u120 120),Z882,Z882⟩,⟨Z2043,Z6172,Z2043,Z2043⟩,⟨Z3071,Z7082,Z3071,Z3071⟩,(R (R Z4411 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4877,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1222,(R (R Z5695 u56 56) u120 120),Z1222,Z1222⟩,⟨(R u62 Z2351 62),(R Z6506 u99 99),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3439,(R (R Z7468 u80 80) u99 99),Z3439,Z3439⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5788 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2576,(R Z6733 u80 80),Z2576,Z2576⟩,⟨Z3691,(R Z7713 u99 99),Z3691,Z3691⟩⟩,⟨⟨(R u78 Z685 78),(R Z5297 u127 127),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1899,Z5994,Z1899,Z1899⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6886 u80 80),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3879⟩,⟨⟨(R u91 Z961 91),(R (R Z5518 u56 56) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z2081 u120 120),Z6252,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7140,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4719 u117 117) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u85 (R Z1072 u69 69) 85) u117 117),(R (R (R Z5581 u56 56) u117 117) u120 120),(R (R u85 (R Z1072 u69 69) 85) u117 117),(R (R u85 (R Z1072 u69 69) 85) u117 117)⟩,⟨Z2149,(R Z6328 u80 80),Z2149,Z2149⟩,⟨(R u126 Z3302 126),Z7204,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4902 u56 56) u120 120) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5731 u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2415,(R Z6574 u99 99),Z2415,Z2415⟩,⟨Z3531,(R (R Z7527 u28 28) u108 108),Z3531,Z3531⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R (R Z5186 u84 84) u127 127),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1724,(R (R Z5840 u56 56) u120 120),Z1724,Z1724⟩,⟨Z2643,(R (R Z6789 u80 80) u108 108),Z2643,Z2643⟩,⟨Z3759,(R Z7762 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u71 Z746 71),(R Z5355 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1950,Z6048,Z1950,Z1950⟩,⟨(R u57 Z2942 57),Z6948,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4035 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4795 u90 90) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1118,(R Z5639 u117 117),Z1118,Z1118⟩,⟨(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123),(R Z6374 u99 99),(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123)⟩,⟨Z3352,(R Z7273 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5081 u84 84) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1439,(R (R Z5749 u117 117) u127 127),Z1439,Z1439⟩,⟨Z2463,(R Z6628 u98 98),Z2463,Z2463⟩,⟨Z3596,(R Z7588 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z557,(R (R Z5232 u56 56) u120 120),Z557,Z557⟩,⟨Z1823,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1823,Z1823⟩,⟨Z2682,(R Z6829 u28 28),Z2682,Z2682⟩,⟨Z3801,(R (R Z7801 u98 98) u99 99),Z3801,Z3801⟩⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R (R Z5378 u90 90) u117 117),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨(R u7 Z1993 7),Z6126,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),Z7026,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4203⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4853,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R (R Z5669 u56 56) u120 120),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨Z2318,(R Z6422 u99 99),Z2318,Z2318⟩,⟨Z3413,(R (R Z7416 u80 80) u99 99),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z366 71),(R Z5132 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1574 u27 27),(R Z5775 u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u57 Z2512 57),Z6688,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3644,(R Z7627 u108 108),Z3644,Z3644⟩⟩,⟨⟨Z599,Z5271,Z599,Z599⟩,⟨Z1844,Z5966,Z1844,Z1844⟩,⟨(R Z2744 u21 21),(R Z6862 u98 98),(R Z2744 u21 21),(R Z2744 u21 21)⟩,Z3861⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5405 u56 56) u90 90) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2055 u56 56),Z6184,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7088 u99 99),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4882 u127 127),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5702 u56 56) u117 117) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u62 Z2362 62),(R Z6518 u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3447,Z7490,Z3447,Z3447⟩⟩,⟨⟨Z440,(R Z5166 u84 84),Z440,Z440⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5820 u56 56) u120 120),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2585,(R Z6740 u98 98),Z2585,Z2585⟩,⟨Z3710,(R Z7727 u108 108),Z3710,Z3710⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z5301,(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨(R Z1919 u69 69),(R Z6004 u99 99),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2840,(R Z6891 u28 28),Z2840,Z2840⟩,Z3883⟩,⟨⟨Z974,(R Z5538 u117 117),Z974,Z974⟩,⟨(R u57 Z2093 57),(R Z6268 u99 99),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z7145 u98 98) u99 99),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R Z4587 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4647 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z983,(R Z5547 u117 117),Z983,Z983⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6292,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3201 126),(R (R Z7154 u99 99) u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z268 u14 14),Z4887,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u57 Z1253 57),Z5710,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R Z6538 u28 28) u98 98),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3475,Z7500,Z3475,Z3475⟩⟩,⟨⟨(R Z462 u14 14),(R Z5172 u84 84),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1659,(R (R Z5825 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2608,(R Z6749 u80 80),Z2608,Z2608⟩,⟨Z3727,(R (R Z7737 u28 28) u108 108),Z3727,Z3727⟩⟩,⟨⟨(R u7 Z710 7),(R Z5308 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1924,Z6020,Z1924,Z1924⟩,⟨(R (R Z2874 u117 117) u120 120),Z6896,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z3931⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4761 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,Z5602,Z1088,Z1088⟩,⟨Z2160,(R Z6348 u80 80),Z2160,Z2160⟩,⟨Z3318,(R Z7217 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z316 7),(R Z5063 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u91 Z1375 91),Z5736,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u107 Z2428 107),(R Z6588 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3550,(R Z7535 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u107 Z526 107),(R Z5195 u90 90),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1736,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1736,Z1736⟩,⟨(R (R Z2664 u99 99) u123 123),Z6801,(R (R Z2664 u99 99) u123 123),(R (R Z2664 u99 99) u123 123)⟩,⟨Z3775,(R (R Z7772 u98 98) u108 108),Z3775,Z3775⟩⟩,⟨⟨Z777,(R Z5363 u90 90),Z777,Z777⟩,⟨(R Z1971 u98 98),(R Z6064 u28 28),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u57 Z2947 57),(R Z6992 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4823 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1137 7),(R Z5648 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2256,Z6392,Z2256,Z2256⟩,⟨Z3372,(R (R Z7358 u28 28) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z337 7),(R Z5105 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1471 u21 21) u30 30),Z5762,(R (R Z1471 u21 21) u30 30),(R (R Z1471 u21 21) u30 30)⟩,⟨(R Z2480 u64 64),(R Z6644 u99 99),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3615,(R (R Z7593 u28 28) u108 108),Z3615,Z3615⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z5255 u56 56) u120 120),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1828,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1828,Z1828⟩,⟨Z2695,(R (R Z6841 u28 28) u99 99),Z2695,Z2695⟩,⟨Z3821,(R (R Z7813 u98 98) u108 108),Z3821,Z3821⟩⟩,⟨⟨(R u65 Z853 65),(R Z5391 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2012 71),Z6136,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7044,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4243 u56 56) u120 120)⟩⟩,⟨⟨⟨Z162,Z4862,Z162,Z162⟩,⟨Z1193,Z5685,Z1193,Z1193⟩,⟨Z2336,(R Z6436 u108 108),Z2336,Z2336⟩,⟨Z3425,(R (R Z7453 u80 80) u98 98),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z392 1),(R Z5142 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1585 91),(R (R Z5780 u56 56) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2535 121),Z6710,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3653,(R Z7696 u28 28),Z3653,Z3653⟩⟩,⟨⟨(R u78 Z628 78),(R Z5288 u117 117),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R (R (R Z1868 u98 98) u99 99) u108 108),Z5976,(R (R (R Z1868 u98 98) u99 99) u108 108),(R (R (R Z1868 u98 98) u99 99) u108 108)⟩,⟨(R u62 Z2781 62),(R Z6870 u108 108),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3868⟩,⟨⟨Z921,(R (R Z5411 u90 90) u127 127),Z921,Z921⟩,⟨Z2069,Z6212,Z2069,Z2069⟩,⟨(R (R Z3121 u108 108) u123 123),Z7102,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩,(R (R Z4503 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4681 u56 56) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z994 u28 28),(R Z5562 u117 117),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u121 Z2128 121),(R Z6306 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3207 126),Z7166,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4893 u127 127),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5715,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u126 Z2391 126),(R Z6550 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3503,Z7517,Z3503,Z3503⟩⟩,⟨⟨(R u78 Z479 78),(R Z5178 u84 84),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u65 Z1703 65),(R Z5831 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R Z6756 u98 98),Z2613,Z2613⟩,⟨Z3738,(R (R Z7746 u28 28) u98 98),Z3738,Z3738⟩⟩,⟨⟨(R u7 Z719 7),(R Z5312 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1929,Z6028,Z1929,Z1929⟩,⟨(R u57 Z2933 57),Z6900,(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4006⟩⟩,⟨⟨⟨Z35,Z4774,Z35,Z35⟩,⟨(R u85 Z1103 85),Z5626,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R Z2185 u108 108),Z6359,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3326,(R Z7248 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z5069 u84 84) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5741,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u107 Z2434 107),Z6600,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3568,(R (R Z7548 u99 99) u108 108),Z3568,Z3568⟩⟩,⟨⟨Z546,(R Z5201 u90 90),Z546,Z546⟩,⟨(R Z1790 u43 43),(R (R (R Z5851 u56 56) u120 120) u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2669,Z6807,Z2669,Z2669⟩,⟨Z3782,(R Z7780 u99 99),Z3782,Z3782⟩⟩,⟨⟨Z783,(R (R Z5369 u90 90) u117 117),Z783,Z783⟩,⟨Z1977,Z6100,Z1977,Z1977⟩,⟨(R u121 Z2952 121),(R Z7005 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R (R Z4178 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4839,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u7 Z1149 7),Z5656,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2260,Z6408,Z2260,Z2260⟩,⟨Z3382,(R Z7398 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u85 Z1490 85),(R Z5767 u127 127),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z6660 u108 108),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3619,(R Z7601 u108 108),Z3619,Z3619⟩⟩,⟨⟨Z580,Z5262,Z580,Z580⟩,⟨Z1832,(R (R Z5871 u117 117) u127 127),Z1832,Z1832⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6847 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3833,(R (R Z7827 u99 99) u108 108),Z3833,Z3833⟩⟩,⟨⟨Z875,(R Z5395 u90 90),Z875,Z875⟩,⟨(R u71 Z2023 71),(R Z6156 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3019 57),(R (R Z7075 u80 80) u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R (R Z4303 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨Z180,Z4866,Z180,Z180⟩,⟨(R Z1206 u56 56),Z5691,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2345,(R Z6496 u28 28),Z2345,Z2345⟩,⟨Z3433,(R (R Z7463 u80 80) u98 98),Z3433,Z3433⟩⟩,⟨⟨(R u65 Z418 65),(R Z5150 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1606,(R (R Z5785 u117 117) u127 127),Z1606,Z1606⟩,⟨(R u121 Z2548 121),Z6726,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3675,(R Z7701 u108 108),Z3675,Z3675⟩⟩,⟨⟨(R u78 Z635 78),Z5292,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1885,Z5988,Z1885,Z1885⟩,⟨(R u126 Z2815 126),Z6883,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3876⟩,⟨⟨(R Z942 u27 27),(R (R (R Z5415 u56 56) u90 90) u120 120),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2078,(R Z6236 u80 80),Z2078,Z2078⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7133 u28 28) u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4541 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4699 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 Z1054 85),(R (R Z5569 u56 56) u120 120),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨Z2141,(R Z6316 u80 80),Z2141,Z2141⟩,⟨(R Z3233 u64 64),(R (R Z7195 u80 80) u99 99),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4899 u117 117),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5728 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2404,(R Z6562 u28 28),Z2404,Z2404⟩,⟨Z3512,(R (R Z7523 u28 28) u98 98),Z3512,Z3512⟩⟩,⟨⟨Z493,(R (R Z5182 u84 84) u127 127),Z493,Z493⟩,⟨Z1714,(R (R Z5835 u56 56) u120 120),Z1714,Z1714⟩,⟨Z2632,(R Z6780 u80 80),Z2632,Z2632⟩,⟨Z3754,(R (R Z7755 u28 28) u108 108),Z3754,Z3754⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1945,Z6032,Z1945,Z1945⟩,⟨(R u57 Z2939 57),Z6931,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4018⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4783 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1112 85),(R Z5631 u127 127),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123),Z6368,(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123),(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123)⟩,⟨Z3337,(R (R Z7265 u98 98) u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5075 u84 84) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1426 91),(R Z5746 u127 127),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2454,(R (R Z6616 u98 98) u108 108),Z2454,Z2454⟩,⟨Z3591,(R Z7578 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z551,(R (R Z5207 u90 90) u127 127),Z551,Z551⟩,⟨Z1820,(R Z5858 u117 117),Z1820,Z1820⟩,⟨Z2676,(R Z6814 u108 108),Z2676,Z2676⟩,⟨Z3789,(R (R Z7798 u98 98) u99 99),Z3789,Z3789⟩⟩,⟨⟨(R u1 Z825 1),(R Z5374 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1987 7),(R Z6112 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2960 121),Z7022,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4187 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4847,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1165 71),Z5665,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2295,Z6416,Z2295,Z2295⟩,⟨Z3388,(R (R Z7407 u80 80) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1562,(R (R Z5771 u56 56) u120 120),Z1562,Z1562⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z6674 u108 108),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3635,(R (R Z7614 u99 99) u108 108),Z3635,Z3635⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z5267 u127 127),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1836,Z5958,Z1836,Z1836⟩,⟨Z2740,(R Z6858 u98 98),Z2740,Z2740⟩,Z3858⟩,⟨⟨Z897,(R Z5401 u90 90),Z897,Z897⟩,⟨Z2045,(R Z6176 u80 80),Z2045,Z2045⟩,⟨(R Z3092 u64 64),Z7084,(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z4419 u127 127)⟩⟩,⟨⟨⟨Z189,(R Z4879 u117 117),Z189,Z189⟩,⟨(R Z1229 u84 84),Z5696,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2354 62),(R Z6508 u99 99),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3441,(R (R Z7469 u80 80) u99 99),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z430 65),(R Z5155 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5817,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2581,Z6734,Z2581,Z2581⟩,⟨Z3696,(R (R Z7714 u99 99) u108 108),Z3696,Z3696⟩⟩,⟨⟨(R u78 Z696 78),Z5298,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1902,Z5996,Z1902,Z1902⟩,⟨Z2825,Z6887,Z2825,Z2825⟩,Z3880⟩,⟨⟨(R Z966 u84 84),(R (R Z5529 u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2082 u120 120),(R Z6256 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 Z3181 62),(R Z7141 u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4567⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4721 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u85 (R Z1073 u69 69) 85) u117 117),(R (R Z5583 u117 117) u127 127),(R (R u85 (R Z1073 u69 69) 85) u117 117),(R (R u85 (R Z1073 u69 69) 85) u117 117)⟩,⟨Z2151,(R Z6332 u80 80),Z2151,Z2151⟩,⟨(R u126 Z3303 126),Z7206,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4903 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u91 Z1369 91),Z5732,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2417,(R Z6576 u99 99),Z2417,Z2417⟩,⟨Z3534,(R Z7529 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1726,(R Z5842 u127 127),Z1726,Z1726⟩,⟨Z2646,Z6793,Z2646,Z2646⟩,⟨Z3760,(R (R Z7765 u28 28) u108 108),Z3760,Z3760⟩⟩,⟨⟨(R u71 Z748 71),(R Z5356 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1952,Z6052,Z1952,Z1952⟩,⟨(R u57 Z2943 57),Z6950,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4038 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4796 u56 56) u90 90) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1121,(R (R Z5640 u56 56) u120 120),Z1121,Z1121⟩,⟨(R (R u107 (R Z2241 u99 99) 107) u123 123),(R Z6376 u99 99),(R (R u107 (R Z2241 u99 99) 107) u123 123),(R (R u107 (R Z2241 u99 99) 107) u123 123)⟩,⟨Z3353,(R (R Z7274 u99 99) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5750 u56 56) u120 120),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2472,(R Z6632 u99 99),Z2472,Z2472⟩,⟨Z3606,(R (R Z7589 u28 28) u98 98),Z3606,Z3606⟩⟩,⟨⟨Z559,Z5241,Z559,Z559⟩,⟨Z1824,(R Z5862 u127 127),Z1824,Z1824⟩,⟨Z2686,Z6834,Z2686,Z2686⟩,⟨Z3803,(R (R Z7808 u98 98) u108 108),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1995 7),Z6128,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u121 Z2964 121) u123 123),(R Z7038 u80 80),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩,Z4215⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4855 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1172 71),Z5670,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2319,(R Z6424 u99 99),Z2319,Z2319⟩,⟨Z3415,(R (R Z7419 u80 80) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z367 71),(R Z5133 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1580 91),(R (R Z5776 u56 56) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u57 Z2515 57),(R Z6694 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3645,Z7632,Z3645,Z3645⟩⟩,⟨⟨Z615,(R Z5273 u117 117),Z615,Z615⟩,⟨Z1863,Z5968,Z1863,Z1863⟩,⟨(R Z2745 u21 21),(R Z6864 u99 99),(R Z2745 u21 21),(R Z2745 u21 21)⟩,Z3862⟩,⟨⟨(R Z913 u84 84),(R Z5406 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2057,Z6192,Z2057,Z2057⟩,⟨Z3115,Z7090,Z3115,Z3115⟩,Z4474⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4883,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5705 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u62 Z2365 62),Z6524,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3469,(R Z7491 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z444,(R Z5167 u84 84),Z444,Z444⟩,⟨(R Z1654 u94 94),Z5821,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2586,(R Z6741 u99 99),Z2586,Z2586⟩,⟨Z3712,(R Z7729 u108 108),Z3712,Z3712⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5302 u127 127),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6008,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R Z2848 u56 56),Z6892,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3885⟩,⟨⟨Z976,(R (R Z5539 u56 56) u120 120),Z976,Z976⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6272,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3195 126),(R Z7147 u98 98),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4623⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4659 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z986,(R (R Z5548 u56 56) u120 120),Z986,Z986⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6294 u80 80),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3202 126),(R Z7156 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4888 u127 127),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u57 Z1254 57),Z5711,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u126 Z2386 126),(R (R Z6542 u28 28) u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3498,(R Z7512 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z5174 u84 84) u117 117),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u1 Z1663 1),(R Z5827 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2610 u98 98),Z6750,(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3733,(R (R (R Z7741 u28 28) u98 98) u99 99),Z3733,Z3733⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5309 u117 117) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1925,Z6022,Z1925,Z1925⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6897 u108 108),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z3978 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1098 u21 21) u30 30),(R (R Z5605 u56 56) u120 120),(R (R Z1098 u21 21) u30 30),(R (R Z1098 u21 21) u30 30)⟩,⟨Z2161,Z6350,Z2161,Z2161⟩,⟨Z3319,(R Z7220 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z317 7),(R Z5065 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1381 91),(R Z5737 u127 127),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2429,Z6592,Z2429,Z2429⟩,⟨Z3563,Z7537,Z3563,Z3563⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R Z5197 u90 90),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R Z1787 u43 43),(R Z5848 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2665 u99 99) u123 123),(R Z6802 u108 108),(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,⟨Z3776,(R Z7774 u98 98),Z3776,Z3776⟩⟩,⟨⟨(R Z779 u14 14),(R Z5365 u90 90),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1974,Z6068,Z1974,Z1974⟩,⟨(R u57 Z2948 57),(R Z6995 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4146 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4827,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1139 7),(R (R Z5650 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2257,Z6394,Z2257,Z2257⟩,⟨Z3373,Z7365,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z338 7),(R Z5107 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1472 u21 21) u30 30),(R Z5764 u117 117),(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨Z2482,(R Z6646 u99 99),Z2482,Z2482⟩,⟨Z3616,(R Z7594 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R Z572 u28 28),(R Z5257 u127 127),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1829,(R Z5868 u127 127),Z1829,Z1829⟩,⟨Z2700,(R Z6843 u28 28),Z2700,Z2700⟩,⟨Z3823,(R Z7816 u98 98),Z3823,Z3823⟩⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R Z5392 u90 90),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨(R u71 Z2013 71),(R Z6138 u98 98),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7049 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨Z163,Z4863,Z163,Z163⟩,⟨Z1196,Z5688,Z1196,Z1196⟩,⟨Z2339,Z6440,Z2339,Z2339⟩,⟨Z3427,(R (R Z7454 u80 80) u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z5144 u84 84) u117 117),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u91 Z1590 91),(R Z5782 u127 127),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2541 121),Z6713,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3661,(R Z7697 u98 98),Z3661,Z3661⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z5289 u56 56) u120 120),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1869 u99 99) u108 108),Z5978,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u62 Z2789 62),(R Z6874 u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3873⟩,⟨⟨(R Z938 u27 27),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2071,(R Z6218 u108 108),Z2071,Z2071⟩,⟨Z3124,Z7119,Z3124,Z3124⟩,Z4527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4682 u56 56) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z996 u28 28),(R (R Z5563 u56 56) u120 120),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2136,(R Z6308 u80 80),Z2136,Z2136⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7168 u108 108),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4895 u56 56) u120 120),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u121 Z1279 121),(R Z5716 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6552 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3505,(R Z7518 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z481,(R (R Z5179 u84 84) u117 117),Z481,Z481⟩,⟨(R u65 Z1704 65),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,(R Z6757 u99 99),Z2619,Z2619⟩,⟨Z3739,(R (R Z7747 u28 28) u98 98),Z3739,Z3739⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1931,Z6029,Z1931,Z1931⟩,⟨(R u57 Z2935 57),Z6923,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4007⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4778,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1105 85),(R Z5628 u117 117),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R (R Z2186 u98 98) u108 108),Z6360,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3328,(R (R Z7253 u28 28) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5742 u127 127),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u107 Z2438 107),(R (R Z6602 u98 98) u99 99),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3569,(R Z7557 u108 108),Z3569,Z3569⟩⟩,⟨⟨Z547,(R (R Z5204 u90 90) u117 117),Z547,Z547⟩,⟨(R Z1791 u43 43),(R Z5852 u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2670,(R Z6808 u28 28),Z2670,Z2670⟩,⟨Z3783,(R Z7787 u108 108),Z3783,Z3783⟩⟩,⟨⟨Z811,(R (R (R Z5370 u56 56) u90 90) u120 120),Z811,Z811⟩,⟨(R u7 Z1981 7),Z6102,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),Z7007,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z88,Z4842,Z88,Z88⟩,⟨(R u85 (R u71 Z1158 71) 85),(R (R Z5660 u56 56) u120 120),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨Z2261,(R Z6410 u28 28),Z2261,Z2261⟩,⟨Z3384,(R Z7400 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5114 u84 84) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1496 u94 94),Z5768,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6664,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3620,Z7603,Z3620,Z3620⟩⟩,⟨⟨Z586,(R Z5264 u117 117),Z586,Z586⟩,⟨Z1833,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1833,Z1833⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6852 u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3835,(R (R Z7828 u99 99) u108 108),Z3835,Z3835⟩⟩,⟨⟨Z877,(R (R Z5396 u90 90) u127 127),Z877,Z877⟩,⟨Z2030,Z6162,Z2030,Z2030⟩,⟨(R u57 Z3020 57),(R Z7077 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨⟨Z182,(R Z4867 u127 127),Z182,Z182⟩,⟨(R Z1207 u56 56),(R Z5692 u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2346,Z6500,Z2346,Z2346⟩,⟨Z3434,(R (R Z7466 u80 80) u98 98),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z422 65),(R Z5151 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1614,(R (R Z5786 u56 56) u120 120),Z1614,Z1614⟩,⟨Z2560,(R Z6727 u108 108),Z2560,Z2560⟩,⟨Z3677,(R (R Z7705 u98 98) u99 99),Z3677,Z3677⟩⟩,⟨⟨(R Z651 u69 69),(R Z5294 u117 117),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1893,(R Z5990 u28 28),Z1893,Z1893⟩,⟨(R u126 Z2816 126),Z6884,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3877⟩,⟨⟨(R Z943 u27 27),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z2079 u120 120),Z6240,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7137 u98 98),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4543 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4710 u56 56) u117 117) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1060 85),(R (R Z5574 u56 56) u120 120),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z2145,(R (R Z6322 u80 80) u99 99),Z2145,Z2145⟩,⟨(R Z3234 u64 64),(R Z7197 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4900 u117 117) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1312 u28 28),(R (R Z5729 u56 56) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2409,(R Z6566 u28 28),Z2409,Z2409⟩,⟨Z3515,(R (R Z7524 u28 28) u99 99),Z3515,Z3515⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z5183 u84 84) u117 117),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1720,(R (R (R Z5836 u56 56) u120 120) u127 127),Z1720,Z1720⟩,⟨Z2634,(R Z6782 u80 80),Z2634,Z2634⟩,⟨Z3756,(R (R Z7759 u28 28) u108 108),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z742 71),(R Z5352 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1948,Z6040,Z1948,Z1948⟩,⟨(R u57 Z2940 57),(R (R Z6939 u80 80) u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4019⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4789 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,(R Z5634 u117 117),Z1114,Z1114⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z6370 u98 98),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3341,(R (R Z7268 u98 98) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5078 u84 84) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1427 91),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2459,(R Z6622 u98 98),Z2459,Z2459⟩,⟨Z3593,(R Z7584 u108 108),Z3593,Z3593⟩⟩,⟨⟨Z553,Z5224,Z553,Z553⟩,⟨Z1821,(R (R Z5859 u117 117) u127 127),Z1821,Z1821⟩,⟨Z2680,Z6816,Z2680,Z2680⟩,⟨Z3794,(R (R (R Z7799 u98 98) u99 99) u108 108),Z3794,Z3794⟩⟩,⟨⟨(R u1 Z827 1),(R Z5375 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1990 7),Z6118,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),(R Z7023 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4848 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u85 (R u71 Z1167 71) 85),Z5667,(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨Z2310,(R Z6418 u98 98),Z2310,Z2310⟩,⟨Z3390,(R Z7412 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z363 71),(R Z5127 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1563,Z5772,Z1563,Z1563⟩,⟨Z2507,Z6680,Z2507,Z2507⟩,⟨Z3641,(R Z7615 u99 99),Z3641,Z3641⟩⟩,⟨⟨(R Z596 u108 108),Z5269,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1837,Z5962,Z1837,Z1837⟩,⟨(R Z2741 u21 21),(R (R Z6859 u98 98) u108 108),(R Z2741 u21 21),(R Z2741 u21 21)⟩,Z3859⟩,⟨⟨Z909,(R (R Z5402 u90 90) u127 127),Z909,Z909⟩,⟨Z2052,Z6178,Z2052,Z2052⟩,⟨(R (R Z3093 u28 28) u64 64),Z7086,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4458 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4880 u56 56) u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5699 u56 56) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u62 Z2356 62),Z6512,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3443,(R (R (R Z7470 u80 80) u99 99) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5156 u84 84) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1637,Z5818,Z1637,Z1637⟩,⟨Z2582,Z6735,Z2582,Z2582⟩,⟨Z3707,(R Z7715 u99 99),Z3707,Z3707⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R Z5299 u117 117),(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨Z1908,(R Z5998 u98 98),Z1908,Z1908⟩,⟨Z2836,Z6888,Z2836,Z2836⟩,Z3881⟩,⟨⟨Z971,Z5536,Z971,Z971⟩,⟨Z2083,Z6260,Z2083,Z2083⟩,⟨(R u62 Z3182 62),Z7143,(R u62 Z3182 62),(R u62 Z3182 62)⟩,(R (R Z4577 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4722 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u85 (R Z1074 u69 69) 85) u117 117),(R (R Z5584 u56 56) u120 120),(R (R u85 (R Z1074 u69 69) 85) u117 117),(R (R u85 (R Z1074 u69 69) 85) u117 117)⟩,⟨Z2154,(R (R Z6336 u80 80) u108 108),Z2154,Z2154⟩,⟨(R u126 Z3306 126),(R Z7207 u98 98),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z5057 u84 84) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u91 Z1370 91),Z5733,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2423 u43 43),Z6580,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3545,(R Z7531 u98 98),Z3545,Z3545⟩⟩,⟨⟨(R u91 Z522 91),(R (R Z5188 u84 84) u117 117),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1729,(R (R Z5844 u56 56) u120 120),Z1729,Z1729⟩,⟨(R (R Z2660 u99 99) u123 123),Z6795,(R (R Z2660 u99 99) u123 123),(R (R Z2660 u99 99) u123 123)⟩,⟨Z3762,(R Z7768 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1954,Z6058,Z1954,Z1954⟩,⟨(R u57 Z2944 57),(R Z6961 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4039 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4816,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1128 u94 94),(R Z5642 u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2253,Z6380,Z2253,Z2253⟩,⟨Z3355,(R Z7275 u99 99),Z3355,Z3355⟩⟩,⟨⟨Z334,(R (R Z5086 u84 84) u90 90),Z334,Z334⟩,⟨Z1447,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1447,Z1447⟩,⟨(R Z2475 u64 64),(R Z6636 u99 99),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3611,(R (R Z7590 u28 28) u99 99),Z3611,Z3611⟩⟩,⟨⟨Z561,(R (R Z5244 u56 56) u120 120),Z561,Z561⟩,⟨Z1825,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1825,Z1825⟩,⟨(R Z2689 u56 56),(R Z6835 u108 108),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3805,(R Z7810 u98 98),Z3805,Z3805⟩⟩,⟨⟨(R u65 Z847 65),(R Z5380 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1996 7),(R Z6130 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7039,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4227⟩⟩,⟨⟨⟨Z141,(R (R Z4856 u56 56) u120 120),Z141,Z141⟩,⟨(R u71 Z1174 71),(R Z5671 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2320,Z6428,Z2320,Z2320⟩,⟨Z3420,(R (R Z7437 u80 80) u99 99),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1581,Z5777,Z1581,Z1581⟩,⟨(R u57 Z2516 57),(R Z6698 u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3647,(R (R Z7689 u28 28) u98 98),Z3647,Z3647⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z5274 u56 56) u120 120),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R (R Z1865 u98 98) u99 99) u108 108),(R Z5970 u80 80),(R (R (R Z1865 u98 98) u99 99) u108 108),(R (R (R Z1865 u98 98) u99 99) u108 108)⟩,⟨Z2772,(R (R Z6865 u99 99) u108 108),Z2772,Z2772⟩,Z3863⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5407 u90 90) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2058,Z6200,Z2058,Z2058⟩,⟨(R (R Z3118 u108 108) u123 123),(R Z7091 u108 108),(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩,Z4475⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4884,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1235,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1235,Z1235⟩,⟨(R u126 Z2377 126),Z6526,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3470,Z7492,Z3470,Z3470⟩⟩,⟨⟨Z450,(R (R Z5168 u84 84) u117 117),Z450,Z450⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5822 u127 127),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2590,Z6743,Z2590,Z2590⟩,⟨Z3713,(R (R Z7733 u28 28) u98 98),Z3713,Z3713⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),(R (R Z5304 u56 56) u120 120),(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6012,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R Z2850 u56 56),(R Z6893 u98 98),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3886⟩,⟨⟨Z977,(R Z5541 u127 127),Z977,Z977⟩,⟨(R u121 Z2115 121),Z6276,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3197 126),(R (R Z7148 u98 98) u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4626⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32742 ok32742)
