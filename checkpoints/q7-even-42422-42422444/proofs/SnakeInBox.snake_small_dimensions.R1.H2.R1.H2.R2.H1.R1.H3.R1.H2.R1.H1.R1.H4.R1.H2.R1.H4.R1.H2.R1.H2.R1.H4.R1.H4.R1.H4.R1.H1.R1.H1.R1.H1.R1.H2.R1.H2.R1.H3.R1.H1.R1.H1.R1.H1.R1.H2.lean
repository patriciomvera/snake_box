import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s37512 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100064886702108) (lf 747682206444732442) (lf 57349)) (node (lf 29140078338053) (lf 13422362676) (lf 29140078338053) (lf 29140078338053)) (node (lf 128107132035209) (lf 8412670166292385923136) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826438324303) (lf 1130531061228175402) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 614411) (lf 1117021359777448042) (lf 999890383050309670) (lf 614411)) (node (lf 8707709974640019669132) (lf 126458870415456) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223437) (lf 1008922873220038740) (lf 6510223437) (lf 6510223437)) (node (lf 2105595) (lf 6493884492663606050824) (lf 2105595) (lf 2105595))) (node (node (lf 12013756563) (lf 8412724187497681911832) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 954865381221548084) (lf 34638576050203) (lf 34638576050203)) (node (lf 630813) (lf 138001058463756) (lf 630813) (lf 630813)) (node (lf 3162395) (lf 7453178237092054122508) (lf 3162395) (lf 3162395))) (node (node (lf 15944730714125) (lf 900825483422728220) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 8412634131997808754742) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 1130525562596212762) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293515) (lf 792714904183635988) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1204363) (lf 13690830855) (lf 828753601639006240) (lf 1204363)) (node (lf 10847144912192639614982) (lf 125356540198966) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8634004080183119200394) (lf 918844281186779208) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 202317119488048) (lf 134702926594110) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 7527046280383705464964) (lf 105563317338136) (lf 1044936280431722544) (lf 7527046280383705464964)) (node (lf 4362477613) (lf 94566456131628) (lf 4362477613) (lf 4362477613)) (node (lf 14295916739) (lf 136347898544218) (lf 14295916739) (lf 14295916739)) (node (lf 17249018081) (lf 828750301493461000) (lf 17249018081) (lf 17249018081))) (node (node (lf 954846693886673028) (lf 15704342556) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953559213) (lf 1035937872303685684) (lf 12953559213) (lf 12953559213)) (node (lf 53332690018337) (lf 1103475377126588436) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227943) (lf 828755799320117260) (lf 3227943) (lf 3227943))) (node (node (lf 4228112407) (lf 109959619084316) (lf 4228112407) (lf 4228112407)) (node (lf 97926681115941660810297348) (lf 1026920779055136822) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8121032807) (lf 1130525562998865952) (lf 8121032807) (lf 8121032807)) (node (lf 3318163) (lf 936830092259754004) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 102263909990452) (lf 8781695102167609573408) (lf 4630683653)) (node (lf 102815948431523) (lf 128655746220096) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713566560397) (lf 8486529204579442917448) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056403) (lf 1103509464806129726) (lf 2056403) (lf 2056403))) (node (node (lf 1695903) (lf 1053925882802372632) (lf 909831584239665214) (lf 1695903)) (node (lf 12282388627) (lf 864785692495446060) (lf 12282388627) (lf 12282388627)) (node (lf 1827027) (lf 1130493675550572552) (lf 1827027) (lf 1827027)) (node (lf 3514795) (lf 855758701897170952) (lf 3514795) (lf 3514795))) (node (node (lf 18143619751945) (lf 102258474123292) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911309471) (lf 8456454196) (lf 105015911309471) (lf 105015911309471)) (node (lf 6778806307) (lf 1103509461987557396) (lf 6778806307) (lf 6778806307)) (node (lf 3391797) (lf 8781559983183671934988) (lf 3391797) (lf 3391797))) (node (node (lf 87045020344130017658339344) (lf 126450683035676) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8412634141899923931268) (lf 8265042167208377647162) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136355080077512) (lf 1130525563267301412) (lf 136355080077512) (lf 136355080077512)) (node (lf 3539313) (lf 1044925280483049494) (lf 3539313) (lf 3539313)))) (node (node (node (lf 9739988966106397196292) (lf 1053944574500093959) (lf 855774095059959844) (lf 9739988966106397196292)) (node (lf 97318390292645) (lf 128656551526476) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 112158642487372) (lf 7449862223) (lf 7449862223)) (node (lf 2040055) (lf 134704133767248) (lf 2040055) (lf 2040055))) (node (node (lf 14026940557) (lf 864774699795087384) (lf 1071978764487606360) (lf 14026940557)) (node (lf 135802102669479) (lf 1008900880974168108) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376087627) (lf 1103512759717183496) (lf 6376087627) (lf 6376087627)) (node (lf 3244303) (lf 7231790286609372577804) (lf 3244303) (lf 3244303))) (node (node (lf 32437673631771) (lf 100061598367772) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115691323553) (lf 864791190053584950) (lf 106115691323553) (lf 106115691323553)) (node (lf 1603338648727339044) (lf 16845045782) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3350935) (lf 8781343814799604269076) (lf 3350935) (lf 3350935))) (node (node (lf 2617548835) (lf 100067101294636) (lf 2617548835) (lf 2617548835)) (node (lf 48933166948361) (lf 1053944574500356154) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726093) (lf 1130525563401519142) (lf 15906726093) (lf 15906726093)) (node (lf 3408255) (lf 122052099637270) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548869) (lf 116553869918215) (lf 855785094605422618) (lf 548869)) (node (lf 10773348923200854310916) (lf 15033172020) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829174317131) (lf 1008911876090445888) (lf 58829174317131) (lf 58829174317131)) (node (lf 131407344877774) (lf 1130507971886301232) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1663115) (lf 837753097467166744) (lf 792726998811541546) (lf 1663115)) (node (lf 4228259887) (lf 136354743648356) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573321) (lf 1035944470984310868) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105581) (lf 666607517547266056) (lf 2105581) (lf 2105581))) (node (node (lf 29139004465171) (lf 11543085084) (lf 29139004465171) (lf 29139004465171)) (node (lf 103916399583387) (lf 102263037575220) (lf 103916399583387) (lf 103916399583387)) (node (lf 12913153249393756454942) (lf 1130517865075179532) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293467) (lf 7010483400919983849484) (lf 3293467) (lf 3293467))) (node (node (lf 2214830101) (lf 1026926274868150300) (lf 2214830101) (lf 2214830101)) (node (lf 1728707) (lf 8412670160794827784246) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 1103472079396962336) (lf 16577798375) (lf 16577798375)) (node (lf 3244369) (lf 909828289731313684) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597587) (lf 737291) (lf 792721501253402656) (lf 1597587)) (node (lf 12215181474) (lf 112162668904506) (lf 12215181474) (lf 12215181474)) (node (lf 1679437) (lf 8265096218100487585864) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 134704134553680) (lf 679987) (lf 679987))) (node (node (lf 385041) (lf 123155503644696) (lf 936845485422542896) (lf 385041)) (node (lf 105564995944592) (lf 819749696221659180) (lf 105564995944592) (lf 105564995944592)) (node (lf 1744981) (lf 9150621013826612281444) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 6493992579054663139336) (lf 3187075) (lf 3187075))) (node (node (lf 84022336846697872777953286) (lf 819749693805658140) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823350956091) (lf 112156226453556) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332287299617) (lf 134702523645972) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195179) (lf 828759097855049740) (lf 3195179) (lf 3195179))) (node (node (lf 12819112095) (lf 1026932871938015260) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311491) (lf 1116992771602710582) (lf 125907840311491) (lf 125907840311491)) (node (lf 7047258185) (lf 1103475378200330276) (lf 7047258185) (lf 7047258185)) (node (lf 3457381) (lf 8560289130689348747284) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074084997) (lf 864791188308672523) (lf 7231889378995314442276) (lf 11074084997)) (node (lf 837764100167843978) (lf 13422510152) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306155323533) (lf 9150620998433449492552) (lf 130306155323533) (lf 130306155323533)) (node (lf 1728691) (lf 1103496271069052996) (lf 1728691) (lf 1728691))) (node (node (lf 2214731789) (lf 7084369463003828371480) (lf 1044939574134636606) (lf 2214731789)) (node (lf 169328347856932) (lf 7822320301741961707564) (lf 169328347856932) (lf 169328347856932)) (node (lf 66526963769429) (lf 1130500272620437512) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227913) (lf 936823495189987336) (lf 3227913) (lf 3227913))) (node (node (lf 10330573015638421454868) (lf 116553870114844) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105565935550622) (lf 7084387493895012302902) (lf 105565935550622) (lf 105565935550622)) (node (lf 15369789635) (lf 137999044263958) (lf 15369789635) (lf 15369789635)) (node (lf 3522869) (lf 1044912086343942156) (lf 3522869) (lf 3522869))) (node (node (lf 87046201075363972785569808) (lf 1117015860944044060) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1646787) (lf 8486421110491804434490) (lf 1646787) (lf 1646787)) (node (lf 1630363545429098538) (lf 1130496976098770982) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3375481) (lf 96762929217558) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9740205143287027277830) (lf 900825483422728199) (lf 999889283538681892) (lf 9740205143287027277830)) (node (lf 95119232770189) (lf 123159530176596) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730831) (lf 9150611993433217990732) (lf 16040730831) (lf 16040730831)) (node (lf 2023607) (lf 1130534362313244752) (lf 2023607) (lf 2023607))) (node (node (lf 11879587985) (lf 8633977029991542095896) (lf 11879587985) (lf 11879587985)) (node (lf 1107986675685277862) (lf 8486511174787770613804) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6107521051) (lf 137998104707084) (lf 6107521051) (lf 6107521051)) (node (lf 3178773) (lf 8191020978444014092300) (lf 3178773) (lf 3178773))) (node (node (lf 50031738707987) (lf 100064014286876) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115288670369) (lf 864791192469504054) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108474425541) (lf 1103469879971020826) (lf 128108474425541) (lf 128108474425541)) (node (lf 3473729) (lf 7453205263087864905748) (lf 3473729) (lf 3473729))) (node (node (lf 11208532131) (lf 112161729380396) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874249) (lf 1026922978078392378) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906480301) (lf 1130534359494672422) (lf 15906480301) (lf 15906480301)) (node (lf 83572212072472) (lf 6272613645666841002010) (lf 83572212072472) (lf 83572212072472))))) (node (node (node (node (lf 286739) (lf 128652189450268) (lf 8191210137324945391642) (lf 286739)) (node (lf 125355869642914) (lf 16643981364) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829979607107) (lf 1116998268757950528) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040902862) (lf 1103496269726875696) (lf 16040902862) (lf 16040902862))) (node (node (lf 80999653353768227677749252) (lf 83568923738136) (lf 855777393594843178) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 15704506474) (lf 7449468971) (lf 7449468971)) (node (lf 8265082710607389065360) (lf 1035951066443415642) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1941693) (lf 792708304429301768) (lf 1941693) (lf 1941693))) (node (node (lf 46732801187861) (lf 12885426204) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816351084699) (lf 1026926274868150324) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101321423) (lf 1103512759985618956) (lf 15101321423) (lf 15101321423)) (node (lf 3211553) (lf 828752500785184780) (lf 3211553) (lf 3211553))) (node (node (lf 1302559) (lf 918844280247222300) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 1026920777310224438) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 1130500274231050272) (lf 16577847527) (lf 16577847527)) (node (lf 3342675) (lf 1071957876316946452) (lf 3342675) (lf 3342675)))) (node (node (node (lf 872488965) (lf 15435874315) (lf 855771896036704288) (lf 872488965)) (node (lf 126456052375714) (lf 126456320278586) (lf 126456052375714) (lf 126456052375714)) (node (lf 5167996997) (lf 954873080621727816) (lf 5167996997) (lf 5167996997)) (node (lf 2007267) (lf 134706147819630) (lf 2007267) (lf 2007267))) (node (node (lf 647199) (lf 7822194189957278826520) (lf 1044939579503476798) (lf 647199)) (node (lf 1466419) (lf 7084387488397454164012) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 1117019159881777254) (lf 48933972254741) (lf 48933972254741)) (node (lf 3252619) (lf 6494019600652427411464) (lf 3252619) (lf 3252619))) (node (node (lf 10256632915856606773254) (lf 918828887084204060) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576148527) (lf 1026937269984591924) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709957996704) (lf 1103489670777962516) (lf 123709957996704) (lf 123709957996704)) (node (lf 3326251) (lf 936849886958714892) (lf 3326251) (lf 3326251))) (node (node (lf 14966841503) (lf 116554273030172) (lf 14966841503) (lf 14966841503)) (node (lf 125908377215173) (lf 864793389076840506) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608659657) (lf 134702523777060) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391851) (lf 999883785980035094) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221601413) (lf 100064886997046) (lf 828759099465662500) (lf 13221601413)) (node (lf 1053944578863022218) (lf 128656283091016) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1062962225558880396) (lf 954875277229064268) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007253) (lf 1103512763743715396) (lf 2007253) (lf 2007253))) (node (node (lf 3288473609) (lf 8633895965198249279512) (lf 936859779073704010) (lf 3288473609)) (node (lf 1499191) (lf 900814491930394668) (lf 1499191) (lf 1499191)) (node (lf 66526426865689) (lf 1130511267736879112) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178765) (lf 5682263784414951669772) (lf 3178765) (lf 3178765))) (node (node (lf 101715631349909) (lf 126450682724380) (lf 101715631349909) (lf 101715631349909)) (node (lf 175926223028272) (lf 837769592289312822) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007331) (lf 137999715434518) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 101165002047508) (lf 3391803) (lf 3391803))) (node (node (lf 123708011454617) (lf 125352782102556) (lf 123708011454617) (lf 123708011454617)) (node (lf 1892547) (lf 954865381624414266) (lf 1892547) (lf 1892547)) (node (lf 131407411765419) (lf 138001058676774) (lf 131407411765419) (lf 131407411765419)) (node (lf 3473785) (lf 104459510726678) (lf 3473785) (lf 3473785)))) (node (node (node (lf 900803498022609028) (lf 918844284475113544) (lf 882806693175001126) (lf 900803498022609028)) (node (lf 103915728511117) (lf 136353669906516) (lf 103915728511117) (lf 103915728511117)) (node (lf 1827023) (lf 1026937269984641108) (lf 1827023) (lf 1827023)) (node (lf 206716307161176) (lf 138004682096728) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1204243) (lf 8265096191712208519192) (lf 1204243) (lf 1204243)) (node (lf 136901614297241) (lf 1026915281496997932) (lf 136901614297241) (lf 136901614297241)) (node (lf 745557) (lf 1130491476795719692) (lf 745557) (lf 745557)) (node (lf 3326229) (lf 765688905285681164) (lf 3326229) (lf 3326229))) (node (node (lf 85232590957989897410068490) (lf 954865381221548060) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9445602264933595545760) (lf 8265042165009354391606) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9003074085041039229124) (lf 1130496975293464602) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195205) (lf 828752501322055700) (lf 3195205) (lf 3195205))) (node (node (lf 11476983971) (lf 125355869110316) (lf 11476983971) (lf 11476983971)) (node (lf 15638012101) (lf 1116994970625966138) (lf 15638012101) (lf 15638012101)) (node (lf 7449960527) (lf 1130507971483648042) (lf 7449960527) (lf 7449960527)) (node (lf 864774695634010119) (lf 7453205266386399789082) (lf 864774695634010119) (lf 864774695634010119))))) (node (node (node (node (lf 1138821) (lf 11543085067) (lf 1071941381092212762) (lf 1138821)) (node (lf 1368103) (lf 112162400469046) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 8634112159970596012096) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449747505) (lf 1130525564072607792) (lf 7449747505) (lf 7449747505))) (node (node (lf 112711552868493) (lf 83571339657240) (lf 855785096081817648) (lf 112711552868493)) (node (lf 1450033) (lf 900814488306352172) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1035953265466703962) (lf 1728595) (lf 1728595)) (node (lf 1720444884563640414) (lf 1044909887320145928) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 117108257235077) (lf 737308) (lf 117108257235077) (lf 117108257235077)) (node (lf 9224218816401005428890) (lf 954873077803057204) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510338137) (lf 1130491477332590612) (lf 6510338137) (lf 6510338137)) (node (lf 3227941) (lf 8560027917512914272268) (lf 3227941) (lf 3227941))) (node (node (lf 6375612447) (lf 1026930672914726940) (lf 6375612447) (lf 6375612447)) (node (lf 55531042054213) (lf 100064014581814) (lf 55531042054213) (lf 55531042054213)) (node (lf 1908841) (lf 1130514567882424352) (lf 1908841) (lf 1908841)) (node (lf 3277145) (lf 882786896731209748) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1409392645) (lf 1026915279751708679) (lf 909815091565248544) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 116561118134336) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 8486511190180933402696) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 1130517868430622782) (lf 2023651) (lf 2023651))) (node (node (lf 1302673) (lf 837753097467363352) (lf 127555697705048) (lf 1302673)) (node (lf 3557187603) (lf 8264979109117012951084) (lf 3557187603) (lf 3557187603)) (node (lf 134154714497220) (lf 137997836271624) (lf 134154714497220) (lf 134154714497220)) (node (lf 3318163) (lf 8560081958509419560968) (lf 3318163) (lf 3318163))) (node (node (lf 48929945346069) (lf 1053936877918584860) (lf 48929945346069) (lf 48929945346069)) (node (lf 96114251527134608856825886) (lf 123151745499188) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1859683) (lf 1130517865612050452) (lf 1859683) (lf 1859683)) (node (lf 3244337) (lf 855760900920426508) (lf 3244337) (lf 3244337))) (node (node (lf 53328528777241) (lf 1117009263874179100) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840311429) (lf 9150449853951027707962) (lf 125907840311429) (lf 125907840311429)) (node (lf 136355080093924) (lf 1130514568150859812) (lf 136355080093924) (lf 136355080093924)) (node (lf 3285391) (lf 1044923081459761174) (lf 3285391) (lf 3285391)))) (node (node (node (lf 73735) (lf 864793392365174842) (lf 8560081973902582349860) (lf 73735)) (node (lf 24741897609229) (lf 13690945612) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 954875279644983372) (lf 6376005711) (lf 6376005711)) (node (lf 8121147447) (lf 1130525565817438282) (lf 8121147447) (lf 8121147447))) (node (node (lf 5436219409) (lf 837753099614896152) (lf 1044949469739286608) (lf 5436219409)) (node (lf 11437512780695877238806) (lf 8265096202707324796972) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426767385) (lf 137997836812296) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293453) (lf 6272559594774731063308) (lf 3293453) (lf 3293453))) (node (node (lf 101165808427156) (lf 864791188308672540) (lf 101165808427156) (lf 101165808427156)) (node (lf 106115691421873) (lf 9150422830154240180278) (lf 106115691421873) (lf 106115691421873)) (node (lf 1876069) (lf 16845832214) (lf 1876069) (lf 1876069)) (node (lf 3211583) (lf 828747003763834900) (lf 3211583) (lf 3211583))) (node (node (lf 1008911880453079192) (lf 1117021358502264860) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 48933703852101) (lf 8634031091878768312378) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224444023324234301610) (lf 1103496269055787046) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3219847) (lf 111056580591638) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1138699) (lf 128652189450330) (lf 999900283486847014) (lf 1138699)) (node (lf 6936768500368374268044) (lf 15704342618) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523156041) (lf 116556688998484) (lf 44535523156041) (lf 44535523156041)) (node (lf 1121531563521933496) (lf 1130534363923857512) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1812127763) (lf 954846692342661144) (lf 1812127763) (lf 1812127763)) (node (lf 136351858475160) (lf 100061598367796) (lf 136351858475160) (lf 136351858475160)) (node (lf 794701) (lf 1103475376589717516) (lf 794701) (lf 794701)) (node (lf 3277079) (lf 6272586616372495335436) (lf 3277079) (lf 3277079))) (node (node (lf 837756402512576650) (lf 1035930175722176540) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1597507) (lf 9150485880549023481910) (lf 1597507) (lf 1597507)) (node (lf 9003074085041038983332) (lf 1130511268944838682) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424585) (lf 747678907909849108) (lf 3424585) (lf 3424585))) (node (node (lf 15235113123) (lf 11543756844) (lf 15235113123) (lf 15235113123)) (node (lf 15638012041) (lf 7822338327135587500096) (lf 15638012041) (lf 15638012041)) (node (lf 8523735119) (lf 134701583630378) (lf 8523735119) (lf 8523735119)) (node (lf 1138716) (lf 6272631660065350516762) (lf 1138716) (lf 1138716)))))) (node (node (node (node (node (lf 90117) (lf 102258473926667) (lf 6494019610548032061466) (lf 90117)) (node (lf 55528894341157) (lf 13690830900) (lf 55528894341157) (lf 55528894341157)) (node (lf 1044949476249731208) (lf 8634031095177303195712) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 69826438324271) (lf 1130534359763107882) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1155211) (lf 10200776728) (lf 828759099868315690) (lf 1155211)) (node (lf 8707709976289488437388) (lf 128657893703776) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223433) (lf 8486529211176512684116) (lf 6510223433) (lf 6510223433)) (node (lf 2056429) (lf 630578720528236552) (lf 2056429) (lf 2056429))) (node (node (lf 14161240211) (lf 9150593950447406153752) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814629418) (lf 102260621656116) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1826911) (lf 1130507969470382092) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 693631314334793740) (lf 3195163) (lf 3195163))) (node (node (lf 1946378261) (lf 918839882200645660) (lf 1946378261) (lf 1946378261)) (node (lf 14161584323) (lf 8486421108292781178934) (lf 14161584323) (lf 14161584323)) (node (lf 15638257891) (lf 1103509462390210586) (lf 15638257891) (lf 15638257891)) (node (lf 3342667) (lf 8560081965106489327636) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335435) (lf 13690830859) (lf 747685504979615776) (lf 1335435)) (node (lf 10847144912193109417990) (lf 128655075131446) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1053955576194228362) (lf 8265060189303468556360) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 974947) (lf 138001461477438) (lf 974947) (lf 974947))) (node (node (lf 918828891648401546) (lf 109961363914776) (lf 1071957878195994672) (lf 918828891648401546)) (node (lf 4362477585) (lf 6863008545114027376684) (lf 4362477585) (lf 4362477585)) (node (lf 14295916691) (lf 8634112177562782056544) (lf 14295916691) (lf 14295916691)) (node (lf 17249018049) (lf 720650713075810312) (lf 17249018049) (lf 17249018049))) (node (node (lf 116558232961156) (lf 16643981340) (lf 116558232961156) (lf 116558232961156)) (node (lf 105565801365676) (lf 1117002666804314164) (lf 105565801365676) (lf 105565801365676)) (node (lf 53332689952801) (lf 1130496974890811412) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260711) (lf 7453250294686092181516) (lf 3260711) (lf 3260711))) (node (node (lf 6375596055) (lf 954875276826345500) (lf 6375596055) (lf 6375596055)) (node (lf 97926681115943859833552900) (lf 8634112154473037873206) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274569) (lf 1103509462792863776) (lf 7047274569) (lf 7047274569)) (node (lf 3342687) (lf 999880487445659668) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630814725) (lf 116557561364532) (lf 6494001601647080685604) (lf 4630814725)) (node (lf 129204227498147) (lf 12885934144) (lf 129204227498147) (lf 129204227498147)) (node (lf 130305886871693) (lf 9150611991234194735176) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056371) (lf 1130531062570352702) (lf 2056371) (lf 2056371))) (node (node (lf 113260302041226) (lf 1116976278525083672) (lf 936853182003937342) (lf 113260302041226)) (node (lf 12550824099) (lf 8486367059599694495788) (lf 12550824099) (lf 12550824099)) (node (lf 2023647) (lf 1130494775062216712) (lf 2023647) (lf 2023647)) (node (lf 3383707) (lf 8781505937789120135176) (lf 3383707) (lf 3383707))) (node (node (lf 48930482233365) (lf 105557411659804) (lf 48930482233365) (lf 48930482233365)) (node (lf 864796144299327646) (lf 1117015860944044084) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7181492323) (lf 1130531059751780372) (lf 7181492323) (lf 7181492323)) (node (lf 3424565) (lf 936825694213242892) (lf 3424565) (lf 3424565))) (node (node (lf 87046200935750735069642768) (lf 128649974726684) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8412670170696942895236) (lf 900822188511789114) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925227) (lf 1103509463061299236) (lf 1925227) (lf 1925227)) (node (lf 3359091) (lf 101166210138134) (lf 3359091) (lf 3359091)))) (node (node (node (lf 79791760533807327459983364) (lf 1053944576715079738) (lf 8191210142822503530532) (lf 79791760533807327459983364)) (node (lf 103915728511147) (lf 136353133035596) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448523) (lf 9150593979034708475980) (lf 14027448523) (lf 14027448523)) (node (lf 16712130743) (lf 1130525566220091472) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715081) (lf 7527172385566955733016) (lf 1071984262045827160) (lf 10805715081)) (node (lf 105015642841255) (lf 1026915279752085548) (lf 105015642841255) (lf 105015642841255)) (node (lf 6376087579) (lf 1130534357481406472) (lf 6376087579) (lf 6376087579)) (node (lf 3260687) (lf 7453151215494289850380) (lf 3260687) (lf 3260687))) (node (node (lf 32437539397651) (lf 1026920777309929500) (lf 32437539397651) (lf 32437539397651)) (node (lf 141300197744817) (lf 8412580088802280210486) (lf 141300197744817) (lf 141300197744817)) (node (lf 13134550210374361710628) (lf 138003608223766) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3375425) (lf 6272613642368306118676) (lf 3375425) (lf 3375425))) (node (node (lf 2885984291) (lf 102266124582956) (lf 2885984291) (lf 2885984291)) (node (lf 57729259970569) (lf 1116994970223067194) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726061) (lf 1103509463195516966) (lf 15906726061) (lf 15906726061)) (node (lf 3441023) (lf 127550328864790) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 286727) (lf 116553869918219) (lf 101165405241370) (lf 286727)) (node (lf 125905692565667) (lf 15301640244) (lf 125905692565667) (lf 125905692565667)) (node (lf 50032947060803) (lf 1026926274868363328) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040935654) (lf 1103489672657010736) (lf 16040935654) (lf 16040935654))) (node (node (lf 1155085) (lf 864774695634042904) (lf 8560081977201117233194) (lf 1155085)) (node (lf 7449485359) (lf 15301853284) (lf 7449485359) (lf 7449485359)) (node (lf 123709085556937) (lf 1053958869493825620) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105533) (lf 693629111150755848) (lf 2105533) (lf 2105533))) (node (node (lf 29139004497941) (lf 426012) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015911276715) (lf 900825483422728244) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913288357932669026334) (lf 134699570364428) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3391773) (lf 7231844329804901122060) (lf 3391773) (lf 3391773))) (node (node (lf 2214830093) (lf 1035933474257109020) (lf 2214830093) (lf 2214830093)) (node (lf 1859779) (lf 8634031089679745056822) (lf 1859779) (lf 1859779)) (node (lf 15638257831) (lf 1130493677161185312) (lf 15638257831) (lf 15638257831)) (node (lf 3260753) (lf 936849887495585812) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1597603) (lf 1138778) (lf 8560081971703559094304) (lf 1597603)) (node (lf 15436406946) (lf 116560715481146) (lf 15436406946) (lf 15436406946)) (node (lf 44535388921925) (lf 8412670170690432434248) (lf 44535388921925) (lf 44535388921925)) (node (lf 1666396739890462770) (lf 138002669437008) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 647185) (lf 125354526933016) (lf 999895880608448560) (lf 647185)) (node (lf 12886352044) (lf 8264961094718503436332) (lf 12886352044) (lf 12886352044)) (node (lf 5704933445) (lf 1053967665586847844) (lf 5704933445) (lf 5704933445)) (node (lf 3195139) (lf 7010501413119470108680) (lf 3195139) (lf 3195139))) (node (node (lf 10256524826167014998022) (lf 837764092583575580) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 35738356211759) (lf 112158642372660) (lf 35738356211759) (lf 35738356211759)) (node (lf 141302345490641) (lf 138001058529300) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244331) (lf 792710506137124876) (lf 3244331) (lf 3244331))) (node (node (lf 14966595743) (lf 1053954470104891420) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182403) (lf 7379562422871689527354) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500738633) (lf 1130496975964553252) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539301) (lf 8781695095570539806740) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221568645) (lf 900819985864507399) (lf 7674611236765148987428) (lf 13221568645)) (node (lf 1053936882281627786) (lf 123158724870216) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1062963875027697860) (lf 1035937873914544200) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9224480056518695862450) (lf 134703328460868) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473613) (lf 7527091320773662916632) (lf 8781695118660283990078) (lf 3288473613)) (node (lf 169328347856916) (lf 8265042159511796252716) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332287332377) (lf 138001058430984) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260681) (lf 999873890375893000) (lf 3260681) (lf 3260681))) (node (node (lf 10330573015638421454856) (lf 6040223772) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 105015844192414) (lf 7379535399074901999670) (lf 105015844192414) (lf 105015844192414)) (node (lf 15369789603) (lf 134700912082966) (lf 15369789603) (lf 15369789603)) (node (lf 3359031) (lf 1071933684510818316) (lf 3359031) (lf 3359031))) (node (node (lf 106113677910169) (lf 123153758814236) (lf 106113677910169) (lf 106113677910169)) (node (lf 1695945) (lf 8633995063081749282874) (lf 1695945) (lf 1695945)) (node (lf 1630361895557480490) (lf 1103478676869480486) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3408249) (lf 1044931877552914454) (lf 3408249) (lf 3408249)))) (node (node (node (lf 84122371432581) (lf 1008911876090232839) (lf 828755801064947750) (lf 84122371432581)) (node (lf 103915460059277) (lf 125358553464916) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695947) (lf 9150621000632472748108) (lf 1695947) (lf 1695947)) (node (lf 2039929) (lf 138003608223832) (lf 2039929) (lf 2039929))) (node (node (lf 14027071633) (lf 9150485864056349065240) (lf 14027071633) (lf 14027071633)) (node (lf 1107989974220161190) (lf 9150593961442522431532) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52232909905995) (lf 1103466580496564236) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195157) (lf 8559955859918876213260) (lf 3195157) (lf 3195157))) (node (node (lf 85231410240267290920763402) (lf 864793387331960860) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197695665) (lf 7527172402059630149686) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307766132933) (lf 1130491477735243802) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522881) (lf 720657310145576980) (lf 3522881) (lf 3522881))) (node (node (lf 11476967587) (lf 116559775957036) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745161) (lf 8634112156672061128762) (lf 57730333745161) (lf 57730333745161)) (node (lf 1957999) (lf 1103478677137915946) (lf 1957999) (lf 1957999)) (node (lf 10200743947) (lf 828750302701420570) (lf 10200743947) (lf 10200743947))))) (node (node (node (node (lf 548883) (lf 136348770959388) (lf 909811793030365210) (lf 548883)) (node (lf 1026915284114751620) (lf 1032244) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99739700883462732043010058) (lf 105561572720704) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407344877774) (lf 1130517867491098672) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 81000833945388945089052676) (lf 1026904284635299864) (lf 909820589123387434) (lf 81000833945388945089052676)) (node (lf 4228243495) (lf 819749693805723692) (lf 4228243495) (lf 4228243495)) (node (lf 941365585509941392) (lf 1053965465221333082) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1153058959936815292) (lf 101164196741128) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 83418980732527781374738436) (lf 13422362652) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227824150620029098) (lf 1116998268757737524) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101321375) (lf 1130534357749841932) (lf 15101321375) (lf 15101321375)) (node (lf 3244321) (lf 7010501415318493364236) (lf 3244321) (lf 3244321))) (node (node (lf 2214846491) (lf 954873077803057180) (lf 2214846491) (lf 2214846491)) (node (lf 55530236715075) (lf 1035927976699183158) (lf 55530236715075) (lf 55530236715075)) (node (lf 16040911015) (lf 138001058627616) (lf 16040911015) (lf 16040911015)) (node (lf 3391829) (lf 7453340371076686266388) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409359877) (lf 15436177510) (lf 8191210140623480274976) (lf 1409359877)) (node (lf 1400875) (lf 128655343566906) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 1026930672914874440) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007251) (lf 138004682702958) (lf 2007251) (lf 2007251))) (node (node (lf 647215) (lf 8264916047727113371672) (lf 111063023157322) (lf 647215)) (node (lf 3691421747) (lf 7379535393577343860780) (lf 3691421747) (lf 3691421747)) (node (lf 5704818709) (lf 1117021358905032810) (lf 5704818709) (lf 5704818709)) (node (lf 3260675) (lf 765686709349597192) (lf 3260675) (lf 3260675))) (node (node (lf 1253401) (lf 954857684640038940) (lf 1253401) (lf 1253401)) (node (lf 69823216705591) (lf 1035944469373550644) (lf 69823216705591) (lf 69823216705591)) (node (lf 140752589668512) (lf 1103492969312894996) (lf 140752589668512) (lf 140752589668512)) (node (lf 3391789) (lf 101164465717260) (lf 3391789) (lf 3391789))) (node (node (lf 999903581619609754) (lf 1008922871206674460) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 117111478853765) (lf 8265006138411358617658) (lf 117111478853765) (lf 117111478853765)) (node (lf 136904835915977) (lf 138001058660388) (lf 136904835915977) (lf 136904835915977)) (node (lf 3441003) (lf 1044919782924828694) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074183301) (lf 1053942377691824182) (lf 7231916400593078714404) (lf 11074183301)) (node (lf 1417261) (lf 136352864600136) (lf 1417261) (lf 1417261)) (node (lf 1062963875027648652) (lf 8265096220299510841420) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2023543) (lf 1130534361507938372) (lf 2023543) (lf 2023543))) (node (node (lf 5435957257) (lf 819738703521300504) (lf 8191291228506517274698) (lf 5435957257)) (node (lf 34638307581975) (lf 918828888023990316) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769417) (lf 1130514566271811592) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195149) (lf 5903624713299868942348) (lf 3195149) (lf 3195149))) (node (node (lf 101715094446217) (lf 136347495333916) (lf 101715094446217) (lf 101715094446217)) (node (lf 175926223028256) (lf 8412553067204515938358) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772442819) (lf 137999849668630) (lf 15772442819) (lf 15772442819)) (node (lf 3440955) (lf 81369766215700) (lf 3440955) (lf 3440955))) (node (node (lf 123708011454609) (lf 1053968763756265500) (lf 123708011454609) (lf 123708011454609)) (node (lf 1892559) (lf 8265096210403906191418) (lf 1892559) (lf 1892559)) (node (lf 129207851638955) (lf 1130507971215212582) (lf 129207851638955) (lf 129207851638955)) (node (lf 3506553) (lf 999903577189629974) (lf 3506553) (lf 3506553)))) (node (node (node (lf 109960827576452) (lf 112159514902604) (lf 909828290939273254) (lf 109960827576452)) (node (lf 130304007577741) (lf 14228111444) (lf 130304007577741) (lf 130304007577741)) (node (lf 1958095) (lf 1035944469373599828) (lf 1958095) (lf 1958095)) (node (lf 206716307046488) (lf 1103509466953613406) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1543675923) (lf 8412670144302153367576) (lf 1543675923) (lf 1543675923)) (node (lf 136902151184537) (lf 837769590141796404) (lf 136902151184537) (lf 136902151184537)) (node (lf 745549) (lf 1103472078054785036) (lf 745549) (lf 745549)) (node (lf 3162391) (lf 792710503452557324) (lf 3162391) (lf 3162391))) (node (node (lf 86871821664394) (lf 102260621656092) (lf 86871821664394) (lf 86871821664394)) (node (lf 9445602264933595480224) (lf 8412616117599299239990) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9003074085041039229092) (lf 1130500273828397082) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227973) (lf 738671708655091732) (lf 3227973) (lf 3227973))) (node (node (lf 12013854883) (lf 126455380754476) (lf 12013854883) (lf 12013854883)) (node (lf 13490495625) (lf 900825484630753344) (lf 13490495625) (lf 13490495625)) (node (lf 7449960495) (lf 1130511270018580522) (lf 7449960495) (lf 7449960495)) (node (lf 954846693215076376) (lf 720660608680460314) (lf 954846693215076376) (lf 954846693215076376))))) (node (node (node (node (lf 1204357) (lf 11543863340) (lf 7010501426313609642016) (lf 1204357)) (node (lf 56628540203047) (lf 116560447045686) (lf 56628540203047) (lf 56628540203047)) (node (lf 129206509478091) (lf 1053947874377547840) (lf 129206509478091) (lf 129206509478091)) (node (lf 7047094321) (lf 1103509463866605616) (lf 7047094321) (lf 7047094321))) (node (node (lf 112711552835717) (lf 94568200896536) (lf 936849889374634032) (lf 112711552835717)) (node (lf 35737416622125) (lf 918828887084269612) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107586627) (lf 1117019159478976602) (lf 6107586627) (lf 6107586627)) (node (lf 1720444884563640382) (lf 6051225685288554807304) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 83572884127876) (lf 15033171996) (lf 83572884127876) (lf 83572884127876)) (node (lf 9224227823600260169882) (lf 109957203165236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510338129) (lf 1103472078591655956) (lf 6510338129) (lf 6510338129)) (node (lf 3309861) (lf 8781388846397831544844) (lf 3309861) (lf 3309861))) (node (node (lf 2080595991) (lf 1035937872303685660) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 9150593966940080570422) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274597) (lf 1130517866417356832) (lf 7047274597) (lf 7047274597)) (node (lf 3342681) (lf 8560172037099036901396) (lf 3342681) (lf 3342681)))) (node (node (node (lf 2483134469) (lf 1026915279751708683) (lf 1044923081460219936) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 12885639232) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082885) (lf 8634085142770878251080) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023635) (lf 134702925807678) (lf 2023635) (lf 2023635))) (node (node (lf 1695889) (lf 954846689523826712) (lf 1044957171689521246) (lf 1695889)) (node (lf 3959873587) (lf 8633913990591875072044) (lf 3959873587) (lf 3959873587)) (node (lf 134154714497172) (lf 1130488177992351752) (lf 134154714497172) (lf 134154714497172)) (node (lf 3326211) (lf 8781442887394336833544) (lf 3326211) (lf 3326211))) (node (node (lf 18143619768329) (lf 1116987273641295900) (lf 18143619768329) (lf 18143619768329)) (node (lf 96114251527134608588390430) (lf 125351037190196) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6913040483) (lf 134700107235348) (lf 6913040483) (lf 6913040483)) (node (lf 3260721) (lf 8560172032700990390284) (lf 3260721) (lf 3260721))) (node (node (lf 35736342732817) (lf 116556688949276) (lf 35736342732817) (lf 35736342732817)) (node (lf 125908377182341) (lf 864793391492759610) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108541542600) (lf 1103496268921569316) (lf 128108541542600) (lf 128108541542600)) (node (lf 3408241) (lf 765702099425329174) (lf 3408241) (lf 3408241)))) (node (node (node (lf 188423) (lf 918836587893719098) (lf 855785095276511268) (lf 188423)) (node (lf 26941055082509) (lf 123158993305676) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 1008918473160212556) (lf 7449747535) (lf 7449747535)) (node (lf 8523800679) (lf 1103509465611436106) (lf 8523800679) (lf 8523800679))) (node (node (lf 9731940489) (lf 9150422813661565763608) (lf 1071971067906162768) (lf 9731940489)) (node (lf 105015777091763) (lf 8486457131592242069548) (lf 105015777091763) (lf 105015777091763)) (node (lf 12691792317210304249880) (lf 1130525561388253192) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3326221) (lf 6493920523659648335884) (lf 3326221) (lf 3326221))) (node (node (lf 101165338624136) (lf 900819985864507420) (lf 101165338624136) (lf 101165338624136)) (node (lf 106115691389105) (lf 837769594705231926) (lf 106115691389105) (lf 106115691389105)) (node (lf 55531981545509) (lf 138001460477974) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244351) (lf 7010456383720266088468) (lf 3244351) (lf 3244351))) (node (node (lf 1008911880453079184) (lf 128651317035036) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 57729796874309) (lf 954865384040333370) (lf 57729796874309) (lf 57729796874309)) (node (lf 9224435015574619766954) (lf 1130517866820010022) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3416479) (lf 1044946171204288534) (lf 3416479) (lf 3416479)))) (node (node (node (lf 106507) (lf 136348770959450) (lf 1044936279760633894) (lf 106507)) (node (lf 8707709976289488486564) (lf 16643981402) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465225) (lf 8412724220483030745172) (lf 5436465225) (lf 5436465225)) (node (lf 1153058410180968632) (lf 5460866824533992112136) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10403094675) (lf 1026904284635807768) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261784) (lf 100064014286900) (lf 136352328261784) (lf 136352328261784)) (node (lf 794653) (lf 1130496974353940492) (lf 794653) (lf 794653)) (node (lf 3293463) (lf 828747003226963980) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236565) (lf 1053944574500093980) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 900819989488533558) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 1130514567479771162) (lf 1892455) (lf 1892455)) (node (lf 3162443) (lf 828755799856988180) (lf 3162443) (lf 3162443))) (node (node (lf 8338730055520019054755) (lf 12214255668) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107132035269) (lf 918839883140268096) (lf 128107132035269) (lf 128107132035269)) (node (lf 8523735087) (lf 138000118513706) (lf 8523735087) (lf 8523735087)) (node (lf 94560953008139) (lf 6493992588950267789338) (lf 94560953008139) (lf 94560953008139)))))) (node (node (node (node (node (lf 155653) (lf 102263909990428) (lf 765696604954247194) (lf 155653)) (node (lf 55528894275589) (lf 14227767348) (lf 55528894275589) (lf 55528894275589)) (node (lf 1663051) (lf 9150539929242110165056) (lf 1663051) (lf 1663051)) (node (lf 110621361574202983892762670) (lf 134702523875376) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1269899) (lf 83566373601304) (lf 7231916403891613597738) (lf 1269899)) (node (lf 3288719403) (lf 15033417824) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 1026937271729553492) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056381) (lf 666607513118081032) (lf 2056381) (lf 2056381))) (node (node (lf 945853788618653843) (lf 8486529178191163850776) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1414164371814629402) (lf 1026922976333217844) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825498701915) (lf 1130514566540247052) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244315) (lf 6272613637970259607564) (lf 3244315) (lf 3244315))) (node (node (lf 1946378253) (lf 954868679756480540) (lf 1946378253) (lf 1946378253)) (node (lf 15235326147) (lf 954863182601158710) (lf 15235326147) (lf 15235326147)) (node (lf 16040927463) (lf 1130531060154433562) (lf 16040927463) (lf 16040927463)) (node (lf 3178833) (lf 855785094202769428) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597579) (lf 14227767303) (lf 765699903489130528) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 12214845494) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053954476615417994) (lf 8633995070778330677320) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 974899) (lf 134703329247300) (lf 974899) (lf 974899))) (node (node (lf 918828891447050372) (lf 116558433779736) (lf 855780692129726512) (lf 918828891447050372)) (node (lf 11215908654132681342992) (lf 7084369473998944649260) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728707) (lf 1035951068054077536) (lf 1728707) (lf 1728707)) (node (lf 17248821441) (lf 8560009900915381501960) (lf 17248821441) (lf 17248821441))) (node (node (lf 116558434312324) (lf 1032220) (lf 116558434312324) (lf 116558434312324)) (node (lf 1564735) (lf 109959619084340) (lf 1564735) (lf 1564735)) (node (lf 6510288929) (lf 1103478675661520916) (lf 6510288929) (lf 6510288929)) (node (lf 3309863) (lf 765688908372852748) (lf 3309863) (lf 3309863))) (node (node (lf 6375858207) (lf 112156226453532) (lf 6375858207) (lf 6375858207)) (node (lf 97926681115943860034904068) (lf 1035927978309894198) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500755017) (lf 1130534359092019232) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391845) (lf 1044916484390453268) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9463472261) (lf 837769590141796359) (lf 828753601907441700) (lf 9463472261)) (node (lf 129205167038635) (lf 112163608428616) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323589) (lf 1026930674659786824) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859795) (lf 1130534361105285182) (lf 1859795) (lf 1859795))) (node (node (lf 1187857) (lf 83571339853848) (lf 8191291221909447508030) (lf 1187857)) (node (lf 12550824083) (lf 864785694911365164) (lf 12550824083) (lf 12550824083)) (node (lf 16510599378) (lf 1130496974085505032) (lf 16510599378) (lf 16510599378)) (node (lf 3178761) (lf 882780299661443080) (lf 3178761) (lf 3178761))) (node (node (lf 48929945329673) (lf 109955995041820) (lf 48929945329673) (lf 48929945329673)) (node (lf 105565935583414) (lf 1035953265466703924) (lf 105565935583414) (lf 105565935583414)) (node (lf 15504023779) (lf 1103512760522489876) (lf 15504023779) (lf 15504023779)) (node (lf 3473717) (lf 8781587004781436207116) (lf 3473717) (lf 3473717))) (node (node (lf 87046201075363972919820304) (lf 136347495645212) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412670172895966150788) (lf 918836584605384762) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076604459) (lf 1103512761596231716) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391859) (lf 792726996127137814) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9740205138888510980100) (lf 1116994971498381370) (lf 8560145024297365651492) (lf 9740205138888510980100)) (node (lf 97318390292621) (lf 13691240524) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712335) (lf 1008918475173527628) (lf 1712335) (lf 1712335)) (node (lf 2023655) (lf 1103509466014089296) (lf 2023655) (lf 2023655))) (node (node (lf 11879456905) (lf 7822320290746845429784) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651925158) (lf 1053936877918961708) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6107586635) (lf 1103463281961631756) (lf 6107586635) (lf 6107586635)) (node (lf 3293455) (lf 7674512144379207122956) (lf 3293455) (lf 3293455))) (node (node (lf 50029725442067) (lf 1053942375476805660) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115557171377) (lf 8633941017687197483062) (lf 106115557171377) (lf 106115557171377)) (node (lf 1603336999258325028) (lf 134705744510998) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408193) (lf 828750302298767380) (lf 3408193) (lf 3408193))) (node (node (lf 2886000675) (lf 105564659515436) (lf 2886000675) (lf 2886000675)) (node (lf 57730333810761) (lf 102263037837370) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676941) (lf 1130531060959739942) (lf 15906676941) (lf 15906676941)) (node (lf 3539327) (lf 130849266401302) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 155659) (lf 116557561364508) (lf 1044936278955327514) (lf 155659)) (node (lf 125905692565637) (lf 15435874356) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 1035933474257322048) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407344877774) (lf 1130511270421233712) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 24740152582149) (lf 918817891967795224) (lf 1044936280029069354) (lf 24740152582149)) (node (lf 3154468903) (lf 136354877866086) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556881) (lf 1117009264277127252) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007277) (lf 738665108095549448) (lf 2007277) (lf 2007277))) (node (node (lf 46731190542357) (lf 12214255644) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911276699) (lf 954868679756480564) (lf 105015911276699) (lf 105015911276699)) (node (lf 105785658228184424664121374) (lf 1130525561656688652) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3440925) (lf 7453205258689818394636) (lf 3440925) (lf 3440925))) (node (node (lf 1946329101) (lf 1116998268757737500) (lf 1946329101) (lf 1946329101)) (node (lf 14161633475) (lf 9150539923744552026166) (lf 14161633475) (lf 14161633475)) (node (lf 16040911075) (lf 1130494776672829472) (lf 16040911075) (lf 16040911075)) (node (lf 3342673) (lf 101165002588180) (lf 3342673) (lf 3342673)))) (node (node (node (lf 873787397950750852) (lf 15301640199) (lf 101165807894560) (lf 873787397950750852)) (node (lf 126456052375714) (lf 12482986042) (lf 126456052375714) (lf 126456052375714)) (node (lf 5436448843) (lf 8634031099575349706824) (lf 5436448843) (lf 5436448843)) (node (lf 2023669) (lf 138003608961118) (lf 2023669) (lf 2023669))) (node (node (lf 253963) (lf 128653061865496) (lf 1044931877553242160) (lf 253963)) (node (lf 11879678096) (lf 8486322023603420708908) (lf 11879678096) (lf 11879678096)) (node (lf 5973385285) (lf 9150639029324633423974) (lf 5973385285) (lf 5973385285)) (node (lf 3219847) (lf 738665111585325064) (lf 3219847) (lf 3219847))) (node (node (lf 10256632912558071889926) (lf 864785690750451740) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 35738356211743) (lf 116554273030196) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025113761) (lf 1103486372243030036) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260715) (lf 8560081960708442816524) (lf 3260715) (lf 3260715))) (node (node (lf 12819095707) (lf 1117004865827602460) (lf 12819095707) (lf 12819095707)) (node (lf 117111747322053) (lf 7527136375461634375738) (lf 117111747322053) (lf 117111747322053)) (node (lf 8121032777) (lf 1103478676735262756) (lf 8121032777) (lf 8121032777)) (node (lf 3424615) (lf 855768595756695574) (lf 3424615) (lf 3424615)))) (node (node (node (lf 10000375941) (lf 900819985864507403) (lf 765702102512386084) (lf 10000375941)) (node (lf 1053944578930204810) (lf 125357748158536) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 936861435992506508) (lf 1053952272424058952) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2040053) (lf 1130525565414785092) (lf 2040053) (lf 2040053))) (node (node (lf 5435957261) (lf 7822239225953552613400) (lf 936856480538820676) (lf 5435957261)) (node (lf 1387137825643986964) (lf 8633977040986658373676) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426865737) (lf 1130507969201946632) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293449) (lf 1044909887320686600) (lf 3293449) (lf 3293449))) (node (node (lf 10330573015638421438472) (lf 123151745187868) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1581121) (lf 7527109351664846848054) (lf 1581121) (lf 1581121)) (node (lf 15772475619) (lf 137999446966294) (lf 15772475619) (lf 15772475619)) (node (lf 3424567) (lf 8560289126291302236172) (lf 3424567) (lf 3424567))) (node (node (lf 123705863954585) (lf 1035953265466703900) (lf 123705863954585) (lf 123705863954585)) (node (lf 15503843529) (lf 9150503897146556252218) (lf 15503843529) (lf 15503843529)) (node (lf 130307900137643) (lf 1130500274633703462) (lf 130307900137643) (lf 130307900137643)) (node (lf 3424633) (lf 12348751894) (lf 3424633) (lf 3424633)))) (node (node (node (lf 110511187435657) (lf 105561572507659) (lf 828759099599880230) (lf 110511187435657)) (node (lf 103915728511141) (lf 126458065109076) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972619) (lf 1035940072937799756) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988264484952) (lf 134705744511064) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14027202705) (lf 918817892907712536) (lf 14027202705) (lf 14027202705)) (node (lf 106115288719513) (lf 1008900882987483180) (lf 106115288719513) (lf 106115288719513)) (node (lf 52232909840411) (lf 1130488178260787212) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 8781316788803793485836) (lf 3227925) (lf 3227925))) (node (node (lf 85232590831888008332066826) (lf 900822184887795740) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7121298999747529801888) (lf 7822320307239519846454) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 128108474179749) (lf 1130493676758532122) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 8560009907512451268628) (lf 3547567) (lf 3547567))) (node (node (lf 12013838499) (lf 11543461932) (lf 12013838499) (lf 12013838499)) (node (lf 12101532535098593320968) (lf 1035930177333149754) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 7449960551) (lf 1130500274902138922) (lf 7449960551) (lf 7449960551)) (node (lf 83572212269080) (lf 7010483408616565243930) (lf 83572212269080) (lf 83572212269080))))) (node (node (node (node (lf 548899) (lf 9329164316) (lf 936833390794637338) (lf 548899)) (node (lf 125355399856260) (lf 102266795671606) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291179273090748661770) (lf 8634103152771341254720) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449944145) (lf 134701986283568) (lf 7449944145) (lf 7449944145))) (node (node (lf 81000834017446539126980612) (lf 1053925882802176024) (lf 999892582073565226) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 837764092583641132) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322190992) (lf 1117015860944044122) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 69826975096895) (lf 855758700152012808) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 83418980840614172431630340) (lf 13690830876) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227824150620029082) (lf 105561572507700) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123160269275294) (lf 137998641578004) (lf 123160269275294) (lf 123160269275294)) (node (lf 3277089) (lf 7674584201973245181964) (lf 3277089) (lf 3277089))) (node (node (lf 2214846487) (lf 109957203165212) (lf 2214846487) (lf 2214846487)) (node (lf 46734412161093) (lf 1053942375477100598) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 1130507970812559392) (lf 16577781927) (lf 16577781927)) (node (lf 3178841) (lf 855765298966937620) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2483101701) (lf 15704612970) (lf 882793493800976416) (lf 2483101701)) (node (lf 58827831877675) (lf 12483280954) (lf 58827831877675) (lf 58827831877675)) (node (lf 5167996941) (lf 1117002666804461640) (lf 5167996941) (lf 5167996941)) (node (lf 2007219) (lf 1130511271360757822) (lf 2007219) (lf 2007219))) (node (node (lf 81605370723245044590002182) (lf 774702707247513624) (lf 1044946176573243466) (lf 81605370723245044590002182)) (node (lf 3959857203) (lf 7527109346167288709164) (lf 3959857203) (lf 3959857203)) (node (lf 12544182333624451366932) (lf 1130480481410842632) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3285391) (lf 7010555456314998652936) (lf 3285391) (lf 3285391))) (node (node (lf 18143619768341) (lf 94564040146972) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823216672799) (lf 1117009263874179124) (lf 69823216672799) (lf 69823216672799)) (node (lf 1153045214564843680) (lf 1130514567077117972) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3178801) (lf 1044936278015803404) (lf 3178801) (lf 3178801))) (node (node (lf 1318945) (lf 1026937269984591900) (lf 1318945) (lf 1318945)) (node (lf 125908377247941) (lf 8412580091001303466042) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835899593) (lf 1130507971080994852) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457387) (lf 101165807435798) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221666949) (lf 864793387331960839) (lf 7674638258362913259556) (lf 13221666949)) (node (lf 26941055131685) (lf 13422805064) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 8412670172889455689804) (lf 1695823) (lf 1695823)) (node (lf 8523817079) (lf 1130517869235929162) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288604689) (lf 7084387477402337886232) (lf 999910174259609674) (lf 3288604689)) (node (lf 11437512784544503578662) (lf 918828890439909420) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287234073) (lf 1103496267042521096) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244301) (lf 6051198665889813790732) (lf 3244301) (lf 3244301))) (node (node (lf 101715631349897) (lf 8456142876) (lf 101715631349897) (lf 101715631349897)) (node (lf 175926222913568) (lf 8486340043499488362550) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772442787) (lf 138000118136854) (lf 15772442787) (lf 15772442787)) (node (lf 3473723) (lf 1044916484389912596) (lf 3473723) (lf 3473723))) (node (node (lf 864779649745617040) (lf 1117019159478976540) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 126457663258818) (lf 8412670162993851039802) (lf 126457663258818) (lf 126457663258818)) (node (lf 9224444023324234498250) (lf 1130511269750145062) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3539321) (lf 1044939574134423574) (lf 3539321) (lf 3539321)))) (node (node (node (lf 109961364447364) (lf 1117004867103031372) (lf 936849888703545382) (lf 109961364447364)) (node (lf 103915460010125) (lf 15033172058) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 1053958868151517268) (lf 16040845519) (lf 16040845519)) (node (lf 1153058410315284712) (lf 1130534363252768862) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1812111379) (lf 8634031073187070640152) (lf 1812111379) (lf 1812111379)) (node (lf 105565532897432) (lf 864791188308672564) (lf 105565532897432) (lf 105565532897432)) (node (lf 745501) (lf 1130493675819008012) (lf 745501) (lf 745501)) (node (lf 3211543) (lf 76971719704588) (lf 3211543) (lf 3211543))) (node (node (lf 102265185853578) (lf 1008908577555300380) (lf 102265185853578) (lf 102265185853578)) (node (lf 9445602264933327044768) (lf 8486403093894271664182) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9003056068993060733092) (lf 138001058578458) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260741) (lf 8560027921910960783380) (lf 3260741) (lf 3260741))) (node (node (lf 15235080355) (lf 128654404042796) (lf 15235080355) (lf 15235080355)) (node (lf 15638077641) (lf 8633977051981774651456) (lf 15638077641) (lf 15638077641)) (node (lf 8523735143) (lf 1130514568553513002) (lf 8523735143) (lf 8523735143)) (node (lf 229383) (lf 8560009910810986151962) (lf 229383) (lf 229383))))) (node (node (node (node (lf 1335429) (lf 1138740) (lf 738678305724858400) (lf 1335429)) (node (lf 10846928735012479320070) (lf 12214550582) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129206375243971) (lf 1116998269160849472) (lf 129206375243971) (lf 129206375243971)) (node (lf 202317522337872) (lf 1103512762401538096) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 774698310208405636) (lf 10200973336) (lf 101166881636400) (lf 774698310208405636)) (node (lf 4362477615) (lf 94564040212524) (lf 4362477615) (lf 4362477615)) (node (lf 12470404363979179180050) (lf 126452293746778) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 1720444884563509310) (lf 6272586614173472079880) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 954846693886673028) (lf 15301640220) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953559227) (lf 1008916274136809524) (lf 12953559227) (lf 12953559227)) (node (lf 6510338081) (lf 1130493676355878932) (lf 6510338081) (lf 6510338081)) (node (lf 3162407) (lf 828753600296828940) (lf 3162407) (lf 3162407))) (node (node (lf 4228112411) (lf 1053952271081603100) (lf 4228112411) (lf 4228112411)) (node (lf 97926090784102505085681668) (lf 1008906380545622070) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500755045) (lf 134700912541728) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244383) (lf 7674755343157132083220) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4630618117) (lf 1053936880133685292) (lf 1071944679627096096) (lf 4630618117)) (node (lf 90068884532267570048622602) (lf 123158187999296) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912724082829) (lf 9150593976835685220424) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023603) (lf 138001460691006) (lf 2023603) (lf 2023603))) (node (node (lf 1302667) (lf 83568923934744) (lf 1071984267011932264) (lf 1302667)) (node (lf 12550856883) (lf 837764097147093036) (lf 12550856883) (lf 12550856883)) (node (lf 1098995421161226388) (lf 1130491476527284232) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3449251) (lf 855785093397463048) (lf 3449251) (lf 3449251))) (node (node (lf 48930482233367) (lf 94566456066076) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691405495) (lf 126450683035700) (lf 106115691405495) (lf 106115691405495)) (node (lf 7181475939) (lf 1103503964429336596) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 7674755338759085572108) (lf 3309873) (lf 3309873))) (node (node (lf 53330676293661) (lf 123151745499164) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670172896167502018) (lf 7822320309438543102010) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1117020816129425608) (lf 1130517866685792292) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457393) (lf 792723697592205334) (lf 3457393) (lf 3457393)))) (node (node (node (lf 319495) (lf 102263910252602) (lf 909828290805055524) (lf 319495)) (node (lf 1351106279510458404) (lf 125358016593996) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989323) (lf 1053954470105006156) (lf 6375989323) (lf 6375989323)) (node (lf 8523800631) (lf 1130531063375659082) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805715085) (lf 837753102030815256) (lf 8781695128555888640080) (lf 10805715085)) (node (lf 101717107957927) (lf 9150539918246993887276) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691900407449987481624) (lf 1103509461182251016) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3162383) (lf 828743704692031500) (lf 3162383) (lf 3162383))) (node (node (lf 101165808427144) (lf 918834384642424860) (lf 101165808427144) (lf 101165808427144)) (node (lf 106115691389089) (lf 7379562420672666271798) (lf 106115691389089) (lf 106115691389089)) (node (lf 57731139018789) (lf 138002265882646) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277119) (lf 7453178241490100633620) (lf 3277119) (lf 3277119))) (node (node (lf 1008911880453030032) (lf 136347898544156) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 44535120437257) (lf 1008908577555562554) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444022773874507946) (lf 134701315194918) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3359103) (lf 114355115524118) (lf 3359103) (lf 3359103)))) (node (node (node (lf 221195) (lf 9329164378) (lf 1071957877524906022) (lf 221195)) (node (lf 8707655931444491223180) (lf 1032282) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395977) (lf 8634085149367948017748) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056427) (lf 6051162634893771505672) (lf 2056427) (lf 2056427))) (node (node (lf 12013707411) (lf 1116976278525394968) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 864793387331960884) (lf 1531963) (lf 1531963)) (node (lf 696397) (lf 1103478675124649996) (lf 696397) (lf 696397)) (node (lf 3326231) (lf 7010456379322219577356) (lf 3326231) (lf 3326231))) (node (node (lf 18143888236557) (lf 1116994970222805020) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570601027) (lf 7822338321638029361206) (lf 5570601027) (lf 5570601027)) (node (lf 61029942616103) (lf 1130517866014703642) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195211) (lf 765693306419363860) (lf 3195211) (lf 3195211))) (node (node (lf 1351717) (lf 12482723892) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 8265060184905422045248) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438324327) (lf 1130525563669954602) (lf 69826438324327) (lf 69826438324327)) (node (lf 3489890311) (lf 738675007189975066) (lf 3489890311) (lf 3489890311)))))) (node (node (node (node (node (lf 286725) (lf 109955994845195) (lf 792718202718519322) (lf 286725)) (node (lf 10773132750418740527108) (lf 737332) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 50033081294923) (lf 954868682575216704) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407411994831) (lf 138001058758704) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1400971) (lf 819738698689249304) (lf 7674638261661448142890) (lf 1400971)) (node (lf 3288719399) (lf 126459138850916) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573325) (lf 8634112170965712289876) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105589) (lf 828743704423596040) (lf 2105589) (lf 2105589))) (node (node (lf 1220629) (lf 8634112137980363456536) (lf 1220629) (lf 1220629)) (node (lf 1414162721943142426) (lf 1116994970222805044) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825364451407) (lf 1103496267310956556) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277083) (lf 828750301761896460) (lf 3277083) (lf 3277083))) (node (node (lf 18143888187405) (lf 105559156588572) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663171) (lf 8265096208204882935862) (lf 1663171) (lf 1663171)) (node (lf 131407277777063) (lf 1130534358689366042) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211601) (lf 882806691967041556) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335443) (lf 14228217940) (lf 828759099197227040) (lf 1335443)) (node (lf 127005875298467) (lf 105565599039546) (lf 127005875298467) (lf 127005875298467)) (node (lf 1053955576127045770) (lf 954873078205808712) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 811059) (lf 138002266783818) (lf 811059) (lf 811059))) (node (node (lf 253969) (lf 10201284632) (lf 909823887658270768) (lf 253969)) (node (lf 106114751766673) (lf 7822239236948668891180) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728659) (lf 1117015861346893920) (lf 1728659) (lf 1728659)) (node (lf 3162371) (lf 6272631650169745866760) (lf 3162371) (lf 3162371))) (node (node (lf 30238650343447) (lf 94561490010140) (lf 30238650343447) (lf 30238650343447)) (node (lf 35738356244535) (lf 954875276826345524) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510223393) (lf 1130500273425743892) (lf 6510223393) (lf 6510223393)) (node (lf 3162411) (lf 8560054939110678544396) (lf 3162411) (lf 3162411))) (node (node (lf 10805829787) (lf 1008918473160097820) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289283) (lf 1053942376819408950) (lf 117111747289283) (lf 117111747289283)) (node (lf 8121032805) (lf 1130494776941264932) (lf 8121032805) (lf 8121032805)) (node (lf 3424613) (lf 1071938082557329428) (lf 3424613) (lf 3424613)))) (node (node (node (lf 10000343173) (lf 837769595577647158) (lf 828755800930730020) (lf 10000343173)) (node (lf 129205167022243) (lf 116561655005256) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912724033677) (lf 8634112164368642523208) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859763) (lf 1130514570298343492) (lf 1859763) (lf 1859763))) (node (node (lf 1140957193) (lf 6863008534118911098904) (lf 999903577189843006) (lf 1140957193)) (node (lf 837769598262853778) (lf 7527172396562072010796) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332287332425) (lf 1103478674856214536) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211529) (lf 909801897425715208) (lf 3211529) (lf 3211529))) (node (node (lf 48930482233353) (lf 112155286732828) (lf 48930482233353) (lf 48930482233353)) (node (lf 105565935583390) (lf 125352782102580) (lf 105565935583390) (lf 105565935583390)) (node (lf 15772459235) (lf 1130534358286712852) (lf 15772459235) (lf 15772459235)) (node (lf 3506485) (lf 999876089399148556) (lf 3506485) (lf 3506485))) (node (node (lf 87046201075363972919787536) (lf 8456454172) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8412670172896167501956) (lf 8412634134196832010298) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1630363545429098570) (lf 1130534359360454692) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3252619) (lf 93464394285078) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205143286557491204) (lf 102263910547514) (lf 909817290588504100) (lf 9740205143286557491204)) (node (lf 103915460059301) (lf 14227816532) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966989007) (lf 8486529206778466173004) (lf 14966989007) (lf 14966989007)) (node (lf 16577781943) (lf 1103512764549021776) (lf 16577781943) (lf 16577781943))) (node (node (lf 14026940553) (lf 8265042148516679974936) (lf 14026940553) (lf 14026940553)) (node (lf 1107989974287311026) (lf 94566456442924) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 6107586587) (lf 1130484879725854732) (lf 6107586587) (lf 6107586587)) (node (lf 3326223) (lf 666609716570521612) (lf 3326223) (lf 3326223))) (node (node (lf 50031738724379) (lf 1116992771199516700) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115557171361) (lf 9150449851752004452406) (lf 106115557171361) (lf 106115557171361)) (node (lf 1603338648727093284) (lf 138004682096662) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3440961) (lf 7010483405318030360596) (lf 3440961) (lf 3440961))) (node (node (lf 3422904355) (lf 109962706092076) (lf 3422904355) (lf 3422904355)) (node (lf 48933703852041) (lf 1008908579568877626) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676909) (lf 1103512761730449446) (lf 15906676909) (lf 15906676909)) (node (lf 9328361479) (lf 1044957166320730134) (lf 9328361479) (lf 9328361479))))) (node (node (node (node (lf 286731) (lf 9328869404) (lf 855768597501820954) (lf 286731)) (node (lf 94569074278532) (lf 15704342580) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979639883) (lf 1053947873035239488) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040935630) (lf 1130514568956166192) (lf 16040935630) (lf 16040935630))) (node (node (lf 42334217805837) (lf 954846689523630104) (lf 1071957877793341482) (lf 42334217805837)) (node (lf 4228243499) (lf 136355146301546) (lf 4228243499) (lf 4228243499)) (node (lf 123709085524113) (lf 1026943867054456922) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007229) (lf 765686706262425608) (lf 2007229) (lf 2007229))) (node (node (lf 46732801155093) (lf 12482723868) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911211163) (lf 105559156588596) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913288357382577569822) (lf 1103509461450686476) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3178785) (lf 720652912099065868) (lf 3178785) (lf 3178785))) (node (node (lf 10477894764999764770828) (lf 105561572507676) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15235375299) (lf 954863185017077814) (lf 15235375299) (lf 15235375299)) (node (lf 15504007335) (lf 1130496975696117792) (lf 15504007335) (lf 15504007335)) (node (lf 3277139) (lf 1044936278552674324) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1089541) (lf 15301959780) (lf 7674701306558673305632) (lf 1089541)) (node (lf 15436529831) (lf 123157785346106) (lf 15436529831) (lf 15436529831)) (node (lf 44535388921869) (lf 9150539933640156676168) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056437) (lf 134705745166440) (lf 2056437) (lf 2056437))) (node (node (lf 385055) (lf 10201579544) (lf 936853188446388286) (lf 385055)) (node (lf 12886352016) (lf 819749698637578284) (lf 12886352016) (lf 12886352016)) (node (lf 5973385237) (lf 1053968765098475622) (lf 5973385237) (lf 5973385237)) (node (lf 3227907) (lf 828753600028393480) (lf 3227907) (lf 3227907))) (node (node (lf 10256632915856673923078) (lf 900814488306286620) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 69823350956087) (lf 1008922871206674484) (lf 69823350956087) (lf 69823350956087)) (node (lf 140752589668560) (lf 1130507970007253012) (lf 140752589668560) (lf 140752589668560)) (node (lf 3309867) (lf 855785093665898508) (lf 3309867) (lf 3309867))) (node (node (lf 14966579355) (lf 112158642372636) (lf 14966579355) (lf 14966579355)) (node (lf 125907840344261) (lf 7822284280641524072506) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835916005) (lf 1130500274499485732) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457383) (lf 84668301131798) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074117765) (lf 918834388870463542) (lf 8560054952304818077732) (lf 11074117765)) (node (lf 8633913990596238000266) (lf 126457259802696) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1062963875027697804) (lf 1117002667207360584) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007269) (lf 1103509465208782916) (lf 2007269) (lf 2007269))) (node (node (lf 2214731785) (lf 8412535036313332006936) (lf 8781695121958818873412) (lf 2214731785)) (node (lf 169328347742228) (lf 9150485875051465343020) (lf 169328347742228) (lf 169328347742228)) (node (lf 48933972287513) (lf 1103489669972656136) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326217) (lf 666609712141336588) (lf 3326217) (lf 3326217))) (node (node (lf 88520954912905) (lf 125351036878876) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738356162593) (lf 7822257256844736544822) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007363) (lf 134701180551190) (lf 15504007363) (lf 15504007363)) (node (lf 3359035) (lf 8781695091172493295628) (lf 3359035) (lf 3359035))) (node (node (lf 123705863905425) (lf 1053967664244621340) (lf 123705863905425) (lf 123705863905425)) (node (lf 1892553) (lf 918836587021303866) (lf 1892553) (lf 1892553)) (node (lf 131407411962027) (lf 134702523793446) (lf 131407411962027) (lf 131407411962027)) (node (lf 3449251) (lf 127555697704982) (lf 3449251) (lf 3449251)))) (node (node (node (lf 83572548509828) (lf 918844280247222279) (lf 855785095410728998) (lf 83572548509828)) (node (lf 97318390243469) (lf 128657088397396) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 1008922871206723668) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161192) (lf 134706147213400) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 7674638256168252833928) (lf 954846689926742040) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 136902151184567) (lf 9150611975841031946284) (lf 136902151184567) (lf 136902151184567)) (node (lf 794715) (lf 1103469879031496716) (lf 794715) (lf 794715)) (node (lf 3277077) (lf 738667307118805004) (lf 3277077) (lf 3277077))) (node (node (lf 85232590957989897477251082) (lf 918836583665713180) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9445602264933595545776) (lf 900819987072614454) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130307497435301) (lf 1130494776270176282) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178821) (lf 8781370836397368541204) (lf 3178821) (lf 3178821))) (node (node (lf 15235063971) (lf 123156845821996) (lf 15235063971) (lf 15235063971)) (node (lf 14027399365) (lf 1053944575842664506) (lf 14027399365) (lf 14027399365)) (node (lf 8523735147) (lf 138001058709546) (lf 8523735147) (lf 8523735147)) (node (lf 837753102903230488) (lf 7231844337501482516506) (lf 837753102903230488) (lf 837753102903230488))))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543085063) (lf 999883785980543002) (lf 77978150488493595035746308)) (node (lf 125355869642884) (lf 105565330604086) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291233317385855918090) (lf 1026926276613275712) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7449944113) (lf 138000521166896) (lf 7449944113) (lf 7449944113))) (node (node (lf 81000834017453136398098442) (lf 1116976278524887064) (lf 1071950177185234986) (lf 81000834017453136398098442)) (node (lf 7449600047) (lf 864785690750517292) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322158224) (lf 123153758814298) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 69826438225983) (lf 74772696449032) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117108257235091) (lf 14227767324) (lf 117108257235091) (lf 117108257235091)) (node (lf 9224227824150619963546) (lf 918844280247222324) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 1130488178797658132) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 738667310608580620) (lf 3178789) (lf 3178789))) (node (node (lf 4228128799) (lf 1008916274136809500) (lf 4228128799) (lf 4228128799)) (node (lf 55530505183301) (lf 1116992771199811638) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266394278) (lf 1130511269347491872) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227993) (lf 8560145015501272629268) (lf 3227993) (lf 3227993)))) (node (node (node (lf 4630585349) (lf 837764092583575559) (lf 8560172043696106668064) (lf 4630585349)) (node (lf 58827831894059) (lf 112163071557696) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436448837) (lf 109959619231816) (lf 5436448837) (lf 5436448837)) (node (lf 2056439) (lf 1130514569895690302) (lf 2056439) (lf 2056439))) (node (node (lf 1187979) (lf 819738698689445912) (lf 122058139484248) (lf 1187979)) (node (lf 3557187619) (lf 837764094731173932) (lf 3557187619) (lf 3557187619)) (node (lf 117112149942421) (lf 134699301388296) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293443) (lf 792708307113869320) (lf 3293443) (lf 3293443))) (node (node (lf 13745439023113) (lf 1008900880973791260) (lf 13745439023113) (lf 13745439023113)) (node (lf 96111964126363120197550110) (lf 116556688949300) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140752589553824) (lf 1103496267847827476) (lf 140752589553824) (lf 140752589553824)) (node (lf 3211569) (lf 1071957875780075532) (lf 3211569) (lf 3211569))) (node (node (lf 35736342732825) (lf 1053958868151468060) (lf 35736342732825) (lf 35736342732825)) (node (lf 117111747289221) (lf 8633941019886220738618) (lf 117111747289221) (lf 117111747289221)) (node (lf 1117020816129425608) (lf 1103489671851704356) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3162479) (lf 87966836064278) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13221798021) (lf 864793387331960843) (lf 792723700276658212) (lf 13221798021)) (node (lf 26941055131661) (lf 116561923440716) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 8634031101774372962380) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 138002265997386) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436088337) (lf 7822257240352062128152) (lf 1071967769371279434) (lf 5436088337)) (node (lf 11437512784544503578646) (lf 954857685043019820) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769369) (lf 1130517864806744072) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260685) (lf 6124985642184786214924) (lf 3260685) (lf 3260685))) (node (node (lf 87971199090824) (lf 837769590141796380) (lf 87971199090824) (lf 87971199090824)) (node (lf 106115691421881) (lf 8633913996089433210934) (lf 106115691421881) (lf 106115691421881)) (node (lf 8634112179769926238370) (lf 138000520839190) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522875) (lf 6272586620770541846548) (lf 3522875) (lf 3522875))) (node (node (lf 1008894837821472912) (lf 126452293746716) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1646665) (lf 8486457139288823463994) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234498218) (lf 1130514568285077542) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3187075) (lf 1044942872669356054) (lf 3187075) (lf 3187075)))) (node (node (node (lf 109961364504713) (lf 116554273030151) (lf 101166210547750) (lf 109961364504713)) (node (lf 130303739076749) (lf 15301640282) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 1117009263874228308) (lf 1712209) (lf 1712209)) (node (lf 1153058410315284664) (lf 1103512766159634536) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5570207763) (lf 9150539907251877609496) (lf 5570207763) (lf 5570207763)) (node (lf 136352328261814) (lf 954863182198259764) (lf 136352328261814) (lf 136352328261814)) (node (lf 794709) (lf 1130494775330652172) (lf 794709) (lf 794709)) (node (lf 3227927) (lf 1044912086343401484) (lf 3227927) (lf 3227927))) (node (node (lf 102264984453258) (lf 1026922976333217820) (lf 102264984453258) (lf 102264984453258)) (node (lf 9445602263833815416992) (lf 8633977046484216512566) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9003074083391570215076) (lf 1130507970409906202) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342661) (lf 828753600833699860) (lf 3342661) (lf 3342661))) (node (node (lf 12013887651) (lf 136350985551916) (lf 12013887651) (lf 12013887651)) (node (lf 14027399305) (lf 900825487046672448) (lf 14027399305) (lf 14027399305)) (node (lf 7449927759) (lf 1130517867088445482) (lf 7449927759) (lf 7449927759)) (node (lf 229387) (lf 8781370839695903424538) (lf 229387) (lf 229387))))) (node (node (node (node (lf 1597573) (lf 12214255627) (lf 8560027928508030550048) (lf 1597573)) (node (lf 10847144907794593103878) (lf 123157516910646) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 927853687049044106) (lf 7822338331533634011208) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 202317522337840) (lf 1130534360165761072) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 918813498284261508) (lf 102264782405656) (lf 999900284157935664) (lf 918813498284261508)) (node (lf 35737416605713) (lf 1116987273641361452) (lf 35737416605713) (lf 35737416605713)) (node (lf 1745107) (lf 128651317035098) (lf 1745107) (lf 1745107)) (node (lf 1720444884026638398) (lf 693629115311538184) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 116558434312338) (lf 15435874332) (lf 116558434312338) (lf 116558434312338)) (node (lf 12685107373) (lf 1026930672914726964) (lf 12685107373) (lf 12685107373)) (node (lf 53332690018385) (lf 1130494775867523092) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211559) (lf 747674509863337996) (lf 3211559) (lf 3211559))) (node (node (lf 6375596059) (lf 1117002666804314140) (lf 6375596059) (lf 6375596059)) (node (lf 97926681079912863791333380) (lf 8634103147273783115830) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273498697) (lf 137999447425056) (lf 57731273498697) (lf 57731273498697)) (node (lf 3277151) (lf 909808494495481876) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483200005) (lf 1116987274916986924) (lf 8560289137286418513952) (lf 2483200005)) (node (lf 90068884532267569981440010) (lf 125357211287616) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886871749) (lf 1008916276150272072) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056419) (lf 1130525565012131902) (lf 2056419) (lf 2056419))) (node (node (lf 1695883) (lf 1026904284635496472) (lf 882809986475393086) (lf 1695883)) (node (lf 12282388643) (lf 7822284272944942678060) (lf 12282388643) (lf 12282388643)) (node (lf 134154714382484) (lf 1103472077786349576) (lf 134154714382484) (lf 134154714382484)) (node (lf 3482023) (lf 101164197281800) (lf 3482023) (lf 3482023))) (node (node (lf 48929945346057) (lf 100059182432284) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691405471) (lf 136347495645236) (lf 106115691405471) (lf 106115691405471)) (node (lf 6778806339) (lf 1130525562193559572) (lf 6778806339) (lf 6778806339)) (node (lf 3375413) (lf 909804096448970764) (lf 3375413) (lf 3375413))) (node (node (lf 53330676293657) (lf 125351037190172) (lf 53330676293657) (lf 53330676293657)) (node (lf 7822338331541218279556) (lf 900822186095870010) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136355080093896) (lf 134701180977188) (lf 136355080093896) (lf 136355080093896)) (node (lf 3482023) (lf 90165859352598) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 1035930178205564986) (lf 1044936279626416164) (lf 1122313)) (node (lf 1351106279510458380) (lf 126457528238156) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731147) (lf 1117004865827717196) (lf 7449731147) (lf 7449731147)) (node (lf 16712130791) (lf 1130534361910591562) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879456909) (lf 7822284261949826400280) (lf 1044957166320730200) (lf 11879456909)) (node (lf 105015777091751) (lf 954857687458938924) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691900403601361141784) (lf 1130531058946473992) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3211535) (lf 7010429357724455305228) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 954863182198259740) (lf 1269787) (lf 1269787)) (node (lf 141300197744825) (lf 7822284278442500816950) (lf 141300197744825) (lf 141300197744825)) (node (lf 1603338648727339076) (lf 138002668584982) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3309887) (lf 693635712381304852) (lf 3309887) (lf 3309887))) (node (node (lf 1335331) (lf 11543150636) (lf 1335331) (lf 1335331)) (node (lf 57730333745221) (lf 1026922976333479994) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726117) (lf 137999850078246) (lf 15906726117) (lf 15906726117)) (node (lf 3383707) (lf 1044949469739221014) (lf 3383707) (lf 3383707)))) (node (node (node (lf 352267) (lf 1117015860944044043) (lf 909818390100131878) (lf 352267)) (node (lf 8707709976289488486540) (lf 125359358771296) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436448841) (lf 9150593983432754987092) (lf 5436448841) (lf 5436448841)) (node (lf 2056379) (lf 6272523563778688778248) (lf 2056379) (lf 2056379))) (node (node (lf 14161191059) (lf 83571340165144) (lf 14161191059) (lf 14161191059)) (node (lf 34638576115755) (lf 900822184887795764) (lf 34638576115755) (lf 34638576115755)) (node (lf 696349) (lf 1130500272888872972) (lf 696349) (lf 696349)) (node (lf 3490073) (lf 7231817308207136849932) (lf 3490073) (lf 3490073))) (node (node (lf 2214830107) (lf 102263037575196) (lf 2214830107) (lf 2214830107)) (node (lf 1614019) (lf 918834385582129206) (lf 1614019) (lf 1614019)) (node (lf 13208400242012188368994) (lf 137999044771866) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3244363) (lf 828759098391920660) (lf 3244363) (lf 3244363))) (node (node (lf 55528894275619) (lf 12885426228) (lf 55528894275619) (lf 55528894275619)) (node (lf 128106595131529) (lf 954868680159297600) (lf 128106595131529) (lf 128106595131529)) (node (lf 61030076833871) (lf 1103509463463952426) (lf 61030076833871) (lf 61030076833871)) (node (lf 9328558108) (lf 828753601236353050) (lf 9328558108) (lf 9328558108)))))))
set_option maxRecDepth 524288 in
private def p37512 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x479c6b35149854a452410e51fb8fae1c7223dc1b5046e05d41378e1f04d2380c02791fd0d0a1a0433f834b068e0ddc176847b00de338a11bc237017a482a11bcd1302ea48148fb8da5019201ec3428683240e380c14091fb241606c40d68e751ace361c0be8237026604ec09a920c846f03e402d91a7237219f48f280b5051a37a411482d102521bcc37a86a90d5a1c3c38181c302da05ac282823713b5482e0ba92050cfe482a906cd4719c6014c63551fb82ea481433f91fb2417474c1a351fb9a2605d490291f71b4a009c8f58d8702fa481c70186850d060a040f48de9051a017401580c9237201ec33e80c10362109c73a8d671cbe469c07c84ed23f548263ec8702a40f344c0ba920523ee369406491b900f6094c33f867d04c209446e38027005600ec8f58d8702fa024436886a90e02481c1a380c10362109c73a8d671cbe03e4276816ca40f05d48e992058d0a1a0c901c67f0cfa09fc14191ff810e47fa8fec1750d0a1a0c33f867d016e02e41a382a723fa09fc900c28323ff07ac12851fd82ea19fc05c8347054e387c1a6919f017602dc12986850d0219f404c80e101ba036c2118e691b4a0ddc6718e5f23720b7c02c80811bd20a1c8d851fb82da02d438191f98fb21b7a8fbc1a90cfe47c61b0834682eb05d471951ed8e1e070a8f2c0f900b647c28e4d1c90dc9466634286810cfe46628d5d1b30e1d46168d5817d0106344a0bac67f042e05d470f835b068e02e415442178cfe06a48c24175a3a2380c10b82551b8e095c689804f01060a1433f8da5237247b4671809d0172467c0ba82d105be361c6b38de901f207948f2447b80b203548dc828500fe11ec0d881ad1cea359c6c391a7027647d607c91f3816a47c637091ef8d621bdc095447b850a01fc33f834b068e0b7c1a68d671bd204ec0f2847aa3db013c04180db013947ae0d69188a3d3013c04e447b81aa46e402e81c10e1e1c4c35486b10dba1c7436480b5043e01a4030857b08f600dc734910d1ca5479e02e821d0e3a1aa436280d12372479409d800500c1479602e813b025208748f1c6f90f721c8a8f0c12900c2477e37991dd8fae1b128edc71123b31f6437551d79b4a47561ae8e32a3a70d6c71951d18cfe19f48e7c0870499473621e8422a31f03c407c918ea39719fc1a351c9843a471e35c8724842f19f44f68217036206b473a8d87238b13b48d242178cfe085c1a351af82aa205e022806e8f631f6c3d842179c660d3433e89f50cfe278c40d91c11c0608dc40b881913da085c1ae835b1b4a387c8d880d51cd246d422a91a7081e46bc73a8e5f0a2a123421151c38e4a02d435c86e4a38319fc33e824ca37f441c73a4217a37e361c0cd8d668423084400e8216a37f06448dec67f237702140ba51b9832a359a8dbc1e5043946d615280b50e6a46ce3eb86dca36319f406c82a50e6a1aa436e80b508ae46928d7c67f01aa0a9439a873b0d521ad436e8715016a469c73a85150a2e07148d581751b0d46b62768934a35705ec0be8d471a2646a6026809ca34f19f422e91a598ce397a8d1c34b0362445a8d0d19b1b8d445e3209116a33f19fc8cec0b90695466e0f482288f7b07a411546bf8d7e1ef28ccc0e5232f0ddc1a35195803e00ac1075193809644228c8c5030989463e8c48d86a31b190431783b10971462e23b844aa31319fc8c3c08502f146161ae8346a1eb195487a51838c8218dc8c0c3d508e213128bfc2df1c6545f632883ad0971457e8af874ea2f7194433b517983e607d432551778c9a16ce2d986748d871b0c3ee51758caa1a728add15b0e9d45ce3e591718fb61d0235ec7cd0d7a1d9c1a846c38d861f24338516f85320d428b6c10705950bbe331864d0d460bbc33b516b8caa19c28b4c1ef0059459e32e869ca2cb0d4c16b91638ec61d2e3ef874a8e871d0c1a986bd0ecd45863ee915f8fbe1cfa8aec2b305951bfe080864a8d831b0437f515b8fbe1f228acc6bd0e9a0b5a386c70d22af1f3c3a1515583f2092a8a9c5e5076a112a8a8c64f0971453e32e832f05a9453600d8029077d446604381eb049531ae072806e98d30e1c88c4c67811211ac1c38426979b2f342cd85a718d52f3663485a118cd2f1e5e385a71799452e08d80270429452638e87d70e690c6633f831f0631451e33f8318a28b198433c514386421a4a8a0c0bb0182075a89fc66507a944f6071814f00e144ee3dc86f8a27311ac89bc3d5226b160c2c4864a83df07b40f7864aa267199423583d4a263022433e8cdb08da109a897c6610ce944b623a80c2a25718e432284c48cf71a8c33d51298cbe19e20eec0e302aa01ba0ecc1dd01720762893c40100e544962968467092d448e33e867f17dd44860728072a23f0ffc039511d86d20aba88dc7d70f094466044846b083d445e31b84c4a22b1a0429b51138a561a4a888ccd309da336a887c4c50cca4432880c08907024402886c46507de442e1bf83d4a213039c1fe8072a20f06ac29684670a29441623283f707a9440e07383fd00e1440621d8463083d43fe0f88248a1fb19bc2b090fb8f961e963ed87a4a1f317a434950f78b264392244c489091e030a87ac66f0d3643ce3e490f18fbe1f72877c10302e543b632c867089471284251802ca1d717c42f980b4a1d30a8431050e785760c9c18150e583e208c212ec2a104b9) (ReplayFast.packedGroup 6 0x11ec41e8deea3bb1bdc0944d2b88b611846fb91071bf920f60ba8d1d08f61a14340867f00fe477441e8377068a0d1c16880b9032206c40d68d591b26484c9158133026a01bc0238d2aa473319c6bd483da3ba05d468e847b240a19fc0d4834b05a220f4680523780c20014094522d8092449a41ecd59245a066c07c805b0196095c148807f107a48dc0618455245148de0758e2b8c3238aa41ec67d011220f42e28e26a45b46f46ba521b81220a9436987378fb21cda8eec1751a3a11ec70351ad808e01ba8cbc0890d5b118c061447ba40a474433f867d05be085c1a2834b04520d3405e80c1032206c40d6802b03be07a4213919708f636446b98cff1b5e37b470c8e0f02fa13b412c893488f7016c8d6847b0d5a095412b8cf488f7016c23d51ad99f636ac6b88d8f1bea37f412d817d2359465e05e91d123ba355268ecd1d03d2483468e81750d0a1a0433f9197243606440d881ad03520ddc1a282d1245948d691880b4a43f487c05a52338f8e1bda916c083046e488470392332459290633e8a410bde290a919c04f00de04cc909c28b1ab2364c6ba805b01f20354094921324631bdc917c7c70dc148b69108d592457332c02d828b01a2364c6ba9213027603e490fc6e3227604a290dd1971a3a020c11b81750d0a1a0433f834701860d341bb91bd243e094c90d5229816a1b8435886f702611cf630c8cd68d731ae439e521ba436487491491072456066c30c8d5ea45718646be5229a45236040d18d48a453066c0cf8d62a437381c91084550016036490d922788ca37da90dc0d90cfa319c23284711caa35f490d8e62a44b171453c400b851619f415291b50e6a002c02d86a91aaa1c9c633823b244717146ae522180fa01fc6b8521f83d2482e027820e9a3b020c11b81750cfe34741a3834b069a0b7c8cb80c3237a482c6f78d591c0e35d4148819b00fa115402d91b501b21194715521d9ae6066c6ab520b9c0e482c6d95211810646a2905c2551bdd479e3eb86f29a3b479c041823702ea02e40c881b1035a06a4905807f0522484468e5219808a027268ecdaf1aa235b46c58dc101aa11848fa8133026a04ec68e8cc1009a01ba908c175010608dc8f3920b052201fc0d481ad0362064405c86850d0609ec33e92111b2235cc6ab8e1908c2485c6648045014248648fa80d71c2610f4707921b8b8a13b453c51f580b647d290cc13300dd485e02d8035019e04ec90ac061236702d48d986c4a42305d4041823723ce482c0f181a9035a06c40c880c10d0a1a0c13d8255241a4842909cd591c5a016c23080b4a423020c33e86191ab238ac02d86ad239a389a906c2df0451482e11482df1bdd479e3428683010608dc13d801d23ce02e404e51fd8f721c1a356c29100fe19f422f85c515ca08ec39486ad0dbe02d406a8d6b09da36828f3c6850d06020c11b827b0cfe0d2c16f91970139477601391eb005619f406081b1084e355c6a88d491aba358c12a85c509da2b928cbc6850d0219fc05c80dd232d475e2fa8a90946319fc11a8a350bfa28c223dc29100fe383c6dc8d991cb2095406a8461236908de33f867d23b905d634286830cfe19f40ba8237010611ec35a91d704f647760f88250a3af1ad48dc8e32a3ab0fbc1e051d383c601fc223843d1ca6397c021837b002d46e633f835b05be0d1235ac47b1b8e37a40f0805d02ea094c33f86b5014e02bc0c891b91b4a47dc70f834b068e46c6168834d22911ad623d8dc71bd2078402e8237010647f40ba867f2362387c1328e0300fe0a3435a91d306960b4410e87210f8e1b8406184550169474e0ba823704ca380c146807f00ba19fc0d88e75234e02d437086b10e4246dc16891d28d6b37a40ba82372362387c1328e03051a11ec8fb8da51b8e07848fe867f019e338c02291cb035a359c6c380f90d6a474e8e983448d6b0174168821d0e4601bc35a81330df204a28e5c67f0c8618dc8dfc34b068e0d6c17451b188f6371c6f481e1046e020c0ba82530d0a1a0c33f867d053209ec128802723d6361c03e91b1231e03546d282171c6546c611b808323fa11548d380c3036239d28c7c28700ba19fc05a91b50dc20d3435883450e4245fe168821c88f708dc0ba82530cfe09a41378e031c3e01fc142847b032206c40d48e751ace36948d3805b01aa02d437086b10e4245fc6f491b5236e1a9e1a682d1068911ee11b817504de387c1348e03050a01fc12986850d0219fc8de8d8708f60d2c1a382df069a0ddc6b3920b00b6066c67180d1237d11ee719847b1b4a0d748e5447b846e05d41378e1f231e338c06882691c0637a40f2805d08f646f46c3804f23fa020c04f828500fe094c33f91b923ce0d141a682a523621cd473486a9088e10f435387271ca6397c11c803706f6058c00b471da3ba1c728dfd1b1236a39a48d391bea31f08dc23d91bd1b0e013c8fe8e3300de07740a98da502f6351a8bfc1e922fe08a223dc47b026646f46c391d505a24834671805923ae1aa43798d67231e483e0cd8128a3af08dc0ba826f1c3e483467180d104d2380c14282530cfe1cd4152834d068d11ee23d8da523fa075423d91d6a3ab11ec6d2867f23aa0d12906c47b1b4a08dc02781dd1c65482e11b804f010647f40f480c300e60f3411552078d521bcc09551e7846e05d41378e1f04d2380c0f2828505a2)) (q (ReplayFast.packedGroup 6 0x19f422a92692647183c6f45321a48a02d298fc04f04d24c760f5820ea6371b7c05a511b816a121488d86dca63337b41808e08a62f021c11b5315a5c20d52989c67d0cfe021c130824ea5e704dc979531183d24832987c15105f54c3602c80c70122018c985d2730da94c2607c8128a60f0c0411c530580fe08e23a0c7db0e814c0e1948350a6031a14341867d0cfe0944140469d8c4a1a72950d2a11a314bfe2c98612a5fb03c40bb52fb8fc21d463ed8750a5f301640678195038204a497bd2330e254bd63dc872ca5e705046a652f181720aba977c78d0ec21b6a976c6c50fae1bcc09752eb8e5e4ba63d086d8a5cf020c06f826f23d14b968fb8d72a5c7074429b52e18f9a1d9a96fd2df0216043c4db52df91ea044444a52dd88e2145296dc72f002e4b663d086b6a59b19f496652d7a37a06bc88b52d5804e05da6b0cd611b3f367c6a681471971367e09f813d197935866b08d9f02763362969c6850d02053c0a98370a5a302e48d652cf8c1e361a6bfc5211afd4b3606081af1ac61a5c965c60f1acd4b2633f835b06894b1e32a866ea58b47bc39552c38a6e1452960d1af1b991f363e787cca57f1b9405a47938fb61e4a95ec2b505954aee15a8304a56719f453c84f51241448e1288df096cb0d3433e867f16ca4acc89152b98cfa19fc5b28bb6a56f017433e867f236e087491f8d70a56b0d6c6ba4b658cfa2d94193833318352d9633e8ba706522d92959c32f16ad4ac691e857b0c114abe15a82c8a55b38dc22f8e44a38302148e052ab835a0d2a954c59d21f94a9e04292a58cfe4a82951c0850cfe00cc69792a181f605da94fc2bb06660c12908c0dd24214a7633e927f88d2183a3eec7df0fba45d2375c6eb0fb21b1a40cc67d103249fc0ba474f856a0c143a787df0f9219ba947cd710b8a35ea8ccc0b901c64662888d1111975206694786370c8619fc1a5881905d24a6e33e92998b26182a94bc67d252311d4307528f90320a6433e80c10352184c2c9923aa4fb11a4061527b850a0a1c6e4527788ba499a40cc819053246bc93b89ed13f2085c340867f018211a423a834b0a6a0b7c4f785051bc149de40c8299235e47ae33e860ea35302e405e91a89a2f47ac68b8ce702f633b268bc18702fa345a8f5cd191ad6060467848198c5e190493d821724fa4a448f581530976463c05c92191212206406580d519e1463e33f928e9033474440c89eb231e277c0888d22a3d74a4493e927b042e474414c862f0c824a5c00d8047009649dc8f584bd01aa226c91091d1231e24244f5810d1a454a5e33e806f252b02ec307528f86960bb41a3518f8cfa0794947918ea52349ec33e9291252703043075291a4f6085c92f927d050e017433e867f068e0d3440c91b5251f1154307527d842e19fc0c891bb24b1457e15a915ea4b349646a481931a9949ee4fc81750cfa49f293cc23b19eb02d48fc87288e4f1f5c39348afa4f633d467d47eb81b601ba358c6191ca91aa693c8175235e1aa4358845f24e11ac60ba91af24f21aa406a86b1198a01fc51846b18cfe19f4043824d04a2094c01381df23d6463c03e8cba8d53035433f867d0d52021c1268251240a009c01591eb0d624a2c03e87eb02763522358c67d08aa116c22f8461084e395472c80e10362030a354c67d0d621aa422f92611aba04ec457860111594a2633e91d798ce37d2358c07f0fd604ec6aa46a981aa0174145867d016a1b7437086a90d621b143908a311aaa04ec03088af115a001c2fe821e9463017414580b50dc21ac4390867d03ca48f48c7857b1462475a93cd1af02ea19f493c821724be4a24946cc671b314a2602e828b0102117c05a86e10d621c849448d8f2517021c33f867d049a094412981df231d4a2602e828b0cfa17148eb923ca50f00c404952858f8e1c82941cd551a463314940c137025149fe4fc927d8bde27d293dc25b04ae36aa93cd27903520d7407181d4a4f349dc03780e70c32366a93bc01b008a012402391eb240a33c46c58d191ad6060412d8908a4eb1c4c939c7c70d9149c633e8c6719a546be23d8079235e05d46a99271032a068c6c68de1220e462630c8dda80f319fc33e807900fa01fc6b78dc9035a46228d7c0c501aa46bc6c6527188f6354c931805b02ea49a4145867f016a1b8435886f724e236341ae834505a248a2938d271027a377a938d26324df016c095526d8b8a375a935c13b038149a633e845f24cf319c6eb522980b648a28d7c0d10196330c8d78cf6a4c703c407c9262a2bf0b248af8304a4cb1f7c3a75263a3d635ba930c67d18cd497e06a80d11979497633e8c190bea306a92dd1730cdd49660ca819b1ad533d612a8cf4a27b011c89e52578cfa2e9c2fa8ba28e831d0416452558cfe190c31b81a9042e0ba41a546d38fb21b4a929c2d1236d327e2fa85ed193d494607091e8a49f01fc02e81e5247a08ec926c71f24971f64394522fa45e1c82924c05d2479491e0c9817d016a024c922c6dd0fae1b4290cc08324312fb62f789d697d719fc33e8bed0bde2faa8e6c4632399490e37080b4a48318646fb523f83be094291ec1e5043d4736041867d239948ee34286810cfe190c31b82e906ee0d128c4d1892457009c12852138cfe0b441a2835d1c0d347633e845f107b319c707400b80fe095c065800a88f7347490291d102ea) (q (ReplayFast.packedGroup 6 0xc043dc8dc90dae09341298031012147be07c807d23dd49ee11882d31aee01f40678191017202f402c928725e638e497f802f006200d401b8d031b6a38d404e809f25ce094c22093331c6e0a1c22b91b49bab04ec0678231032202e405e80590cfe0d3493d82d1068a37541698d7700fa4a1c9798e3925fe00bc0188035006e340c6da8e35013e4b9c22093331c6e0a1c22b91b300d14bfe1188d7701f204ec067819100b24bfa979d287046235dc07c813b019e064402c92f325ff018c903d2070d894bce05c80bd005e00c401b8d0325aa38d2891c0bd0cfa19fc0ef81e522454a1e1eb92ed1c724a1c71a83e11c794bb61f38e3ca50f08c46bb80f900fa04ec0678191018202e402c812b0de61f5c368870f25da070c28b84910852111c9438d02a5db02e405e817b02fa34bc681804d25ab111c04f4dd5869a19fc93d82d1068a374c193832f1ba947be0b591ef0e0937561188d6f036a02e405e86810cfe25fc0bd817d037a347c67b8be7009a027c6ef8537088e122c6ea83e1178549ee1a6813b019e08c40c88059109235bc03e93090de61be43eb87b90d8a1b8c99280b524f6369c966c03500c149ee06780b9017a0164030802f006233dc973809d1b9a09a493d51ff806247fa424c231032202e49538849055e35ca424c191254e212409d80cf00b24c2437987d70d8a4bc467f803100c14a9e09d80cf050e47828ffc17d0121346670193131b8d212609d819100b2212498486f30df21f5c3dc86c50e4634628d5c191018219f48ff81e5051a02d41128d1d0af6184c70f4d198276033c0c880c100b219f48f08061050e0a3414a8007006a47fc11093270af6184c70148498276033c118819123c20a1c1468d73264e35c2118c0bd0cfa19fc42492d5018219f498b91ab1a324d241184d198cfa01fc04091d684634c5c0d381ad032201641188df11b1e033c9538d1901694a9e98b80c10cfa0a5c97f8e029a334b340d393171b1e04ec9534231a59a069c11892f302763462118d2ed04624b340d68191017a016433f8177004e03c409486f90f721b8c05a828f052208ac2c98e44a5db031c9765353851e0a1470452a784624b340c8805926a61b8268cd2a71a314bb695981a7018219f406780d31b3633c48e692ed1b314d4e3e386f7025d46ae98b8231259a069c0d781ad0322016471f8da11bfa033c03f828f26a602d437087c70dee46aa9a9c1af0cfa4d3a118d2cd1092069c0d781ad032219f416882311bc238fc6d093171bfa01fc147919b1b82485c9a7d34f26a3319c72c534f818219f422f92ff1ce94d362e28e588463212405e867d0cfe08c496ad34d25aa37229a6c8492566030433e92611bae1714991534b80b200dc1f18062a4ef19f493b4231818219f4118934988c2183c8d35347852e380a976c5c5254908c6168823125da466c9a2c67d18ce36e2976c23125d94d0e33e933998ce38da976d31705a24b340d381ad0322030405e867d045200ac2138d991c6e37d403f92ec84634c5c16892cd2566069c0d68191010208c42e28df11b1e0a5c8cd9337a42e36aa118c2d1266e08c42c991a185a24682118c0c10cfa08c430981e91b8d4cde0409317259a069c0d68191018219f497f8e451b4a380c976c28f242d4b3642492b31aa64c5c6aa92611aba17146b392a381824a8633e92fea47f064405c86970676215e1a682ae9093069c0d781ad0322016442b92a11a9a356c6b180cf05264cdc4249339016a1b843e38721017a19f433f91b7043a48fc6aa4849835a4a846ad8293034e353406788570c8618dc10c82eb25660164342868106e6355c1a7884925994a860d3805f25da4a84067925f1b214a8642b81a7032202f433f92a305264784979813b25414cfe05e867d0cfe46dc10e923f1b1d478602c92370f421c9410e8011000e4782976c857034e06bc0c880bd00b219f433f92a305264cfc9768da1027648dc3d08725236e087491f8dfca46f016436686fb246d4cfe951829310ae069c0c88059019e031c67892a7264e34646c7813701e646dc8f18128a5db4a8c14988570322030402c867d25da1ee43718723043a088c007857b016a184c97ec461234d4bb69518857035a190c31b821905d64cfc9768a24a45f48bc11152ed834e030433e92fca547215c0d681a7032201649518d95019e04ec9768060a68319fc5cc832916a14cfe37c8191267b016409d812ea6771ee43ae52fd8d2e4a963078da4a357064405e80590cfe04ec97e812890af4a9442b486d816a46ac0e34857a566069c0d680590d0a1a0433f8d4d1ab6033c149933b06e64ccc1a792cd10ae0ccc43652cd834e35340d68d5b069e06bc6b19337032219fc8da82532382355411a92cd17754cee0d78d63266e06b46ad8293034e3534067819100b24ce405a86dd0fae1b149538d1500660504030533980fe01ec6aa932719d14cde33e845d18ce3572952c1a7035a016416992a31b2a033c09d80610d8a1f5c37992a4a5ab4b5412852a5835a069c6ca813b032201649528d2f01e604aa99ac45d01694a9605e92a4a66738241698d56a66348cc382532f96ca2eda8fcc017016a47e4355532d8dca08e4397c7a10e5d47fe33e867f1b5e47fc6f6532ba656361a989c1eb26254cae1808e028ee71f1c3b9532983d609fa993c0830cfa19fc132824ca64b) (ReplayFast.packedGroup 6 0x1d6c09d80f923bb1f1c8ee4c1b8462002c98b92210322016460d51e58462002c98b9221032201647228c1ba36a19f42f885f918352906060867d0c1e0a848f28a411c894796150867f144e0a84060867d0c1e08c4005931714824caa8e1c13b25f146be09d9308a1d71b7405a4d7f869e0c045584b49a6a60a246f84a158cfa117491c46e586022f7236cc67d08ba4ce22ffc5ff052a0a5c6e945ff9bd20a4c722433b8d8a49da198c69709da143a134c5c517c1002e005911680f3470c10f400b8016354c0d88d5b03563534321863705d601e45b286c9066208c46a4807d0526033c0c8805904d21c943d086e5016a103c19cd2611ab909a6149867f043a0c9c1978a3480f3002c6a983310462352403e81b11ab60a4c0d58d4d019e190c31b82eb0322030402c867d04d2087c2bd83390c26355c6b38c671aba117c05a86dd0dbe1f5c3ec86d10e5201e46aa83010b8a08fa19cc3310462352403e8d5b03221a14340829906e64ae49928d670bfe47a2198c0bd0cfa19fc0ef81e504a23552134c059001606c46ad82311a9206ac6a680cf00fa190c31b82eb0322030434286810cfa1c943d086e504d20dcc95c90eb259509a600581ab1a9a033c1188d4900fa354c0d88d5b0526064402c87250f421b9405a87210f8e1d6c39586d9018219f403c8d5503ca0c0419c823f0c024b2a03cc2311a9201f40d58d4d019e02f433e867f049a4c9c12991ff19d1002e321863700f209a48d7800b064a0bac50a82d3067635fc1988b489b6719f422f928c96930c94118867f036638b470c83690bee47945a44a1580f209a48d7800b05a6190c31b832505d60cec02c80d1264a0cc46bf8a151ce935fe1698db30675285603e82930cfe35fc6fe8301142935fe0c880c1017a19f433f8251049a00ac1298427236a117c72c433b852608c40c880c1017a19f442492b70e421f1c3ad833b0d2e4b3a005c2311afe35dc03c8d9504d24b2490391af24ce388c005823124aa35da92ec5c51be1495633e8c671c6e13b451d51e9852a016406880b50dc21f1c390821f0bda15ec92e400b846235dc03e8191017202f402c867d0cfe0da499980d1050e4c947228461236a094c1268df10016095468191e91b6935fe03c92c9240e09a411892551ad635fc1188d6b00fa0644060867d1b260d6c6c880d1254a3644230928b1462363a8d7c079235e445c964c1ab0362365293bc3d507ae01923e2c7db0f8a18aa933d12301f2064402c926724c60872933c0c10cfa0a543078e449aff09a403c80c10cfa19fc92a834505a235fc14a92a4a4c71c943d086fb0261481e71f92551b4146be13486430c6e0c9416982eb235d479603e8293017a016433e867f0602059c6fe8251049a4c9c0ef82531a1a0874063803101224ba439251af8cfe28948d5c329142936ce16982931b65375612982389b6706ac6bfc0f90322016409886f90f721c8c99f48499b0206ac6b543318a06445a134c0790462190c31b867d1ade363492a81ab05d6374c6f0826906621b2633f9341064e0cbc5f24269818219f413493228bef19fc5b08c1306662ec2134c0791b1a06ac6f092551ba608c46b7867d0cfe1a5c1348dc906022f94198c4ed24cd09a603c8d8d0356378492a8dd30d2e0a5c93b82311ade01f40c880c1017a016433e867f04a209340158253084e375c2768c131ba20da46e680d1236901e66ea8269066217dc03c82d12592374203cc5f71baa09a419881b11bc249dc9318079046235bc09d80cf0322030402c867d26124be437c817d0f7233dc3719327016a372414893228bef09a46ea8331036a030433e8dcd2476183c8d743318276033c02c83310e261f1c36486f700c204ec0c88059000a04aa198c331036204ec067819100b2071c42486f30df21f5c3dc86c50e6a1b8c3918061005e000c0038031006e17dc70c85231afd17de0c880c1017202f433e8287054a02d410f82530bee02743078d129aff02e405e8cff1c1a4b5470948498322033c09d81c7036208c402c88491afe3602424c19101f204aa198c33105a206c409d80cf0462064402c92c91aea38b407c88491b66481c6804849846235d403e813b019e064402c93131bde479414680b508ba498471343318462064495383311ae635d41ad884886630644953813b019e016403e80f926124be437986f902fa1f5c3dc88490d8a1b8c3918d0123560d6c1984d0180b24b32198cd0125ce36ca134cdd50276033c118819100b20cc413492a725e635dc70480f926124be4379817d0fae4a1c68186c500c64b9c01a8db4a5e709a40c8813b0662033c14991e0a58b17c45ca4269866208c46ea813b019e064402c8d6f1ba603e498492f325f21bdc67b817b0f8e347c3ad91a904d23724147927b86020cda198c1b50462190c31b82eb1baa04ec067819100b249ec6b78dd300fa03e49798cf7066205ec68f91a904a609a46e4828f06024d249738da703c64b1411c5349846235bc6e98dc906021a14340867f06e64ae45dd93250bde37a2992c0c123d509a61298059264e09a46e68da7051200d4152806125ff49cc39c4331a5e633dc1188d6f1baa04ec0678191017a016433e867f038247bc38a833106021ee46e4873b049a4c9c12982a51b994bce1188d6f00fa375409d80cf032202f402c867d0cfe05f40e091ef0e2a)))) (q (q (ReplayFast.packedGroup 6 0x482a198c059006a078c96d823e82d3002c060867d02d2319c950928c82d308c4005931724420644060805902d20ce40d481ab24464d0405a86df0dc61f643dc87030e521df43cf92a1066205b48d092e8866319f463383311a2a47fc07c8171060238dc2e28a409a2b359c68a8e44866337c49448dfd0662380a68ac0f9060205c219cc1690462002c98b92210322030402c867d0cfe0ce40d89223264a34546338dd523421c0c3ec86df016a4b3c956830117ca2f848e286011b4946860b6816f01f20c046ad4dd58182002c0d8922304624c5c910819100b2499c6ea80b49a2b4c9419c81b102d208c400593172442064402c867d0cfe47bc68a8c67259e4ab407c830117ca2f840b886010e0a36948d287c702fa04ec22b84090d5e1bdc68993091cd22f148e991a09a2b47bc99280c100160ce40d8922302d208c498b9221032202e402c867d016a1b7436f87d70fb21b1438187290efa345463391ff01f205c41808d951c6e4a1c09d84190012018a8ffcd5b1aba1d6c20c51efa64a030400583390362488c98b926723dd0ce6005931723fe4c94060922302ea0a4419c91b91bdd47fe992800b06724d0411881b3237205d4118800b262e48840c88059016a1b7c3ec877d02d219f48ff8c67259a004c07c84191ab94b366c9823100164c5c910819100b202d437087c70dee4b328ffc00b262e37ba8c2c697269934566d28e45230a0c041298171002208e2373c6e7016905a6118800b262e48840c880c100b219f40b481a903564c8c91192f326820c0405a86df0fb21c0c63391ff0db3358c2768d5c8d4f39d427691a482d3002c0c880c10cfa1a9c0d88d15244605a49518c6725424ab418092cf238a1b62967cd6708be35728e2c05923894a8e98b92a124cd488e911828f05224a847225223a62e37c495091e882d33454353823100164c5c91081910182016433e80b50dbe1f64381872918ce4a846ea816902d6004407c823f2446359a0b4c6a71a2a375437087c70dee06c40c8816906024b3c6ca4dd58dc21f1c37b86dd0fae1c3c0d8800b262e37546f84d159a2a4c9495186d98db23692951c00b262e499c059816502ce0ce41189221032202e402c817b02fa4a8c22f92611aba34d468292e7235236e412981e304721cac3e386f725954a8e0be80b302ca059c33e867f234a46146898457081e101c129826f1cd22f2c11e8dc723a61cac3e386aea4cf4a2422f8e029a2b1a9c0d8800b262e4a8c68a8d51a3d24b5268ac6a703624a8c0b3823100164c5c9108191017202f402c867d016a1b7c37087d90f8e1c0c394877d0dee47bc6338d151b4a4b246cc875b0b8a105411e8429011e094c0518cf09a2b05940b383390462002c98b9221032205ec0be92cb1a2a33a49738d50a3df08c400593172442064402c80b50dc21f1c37b86dd0fae1c3c19c8df11b1e355493392e7266d1a9e118800b262e48840c880590cfe4bcc9a081b3254605d414880b50dba1b843eb87c70e1e1bdc8f7933f1ac61a9c6d0533f80164c5c979823103664a8c0ba8291268248840c8867d09da319c6cc8d5d027647d28f7c23100164c5c91093410322016497981b3254605d414880b50dbe1f64394867d02ce4cfc0b3823100164c5c91083392682064402c92f303664a8c0ba8291016a1b7c3ec87290cfa13b46338d9902f605f469a8d0525ce47bc8d452a3a546002a9a0c0c10cfa47ac97e934ea67f3684633817b02fa396469f8d0d0b8a46a4129823ca34b19f48d253238cfa38fc63384ed1c6d4bce94484ed1bf94ba607c8d54a5ab37c41488e44a59f4b2c6ad46a7827607043539308a59b4b2c6ac450f8d2e143a8f7c2530462002c98b9221047208f40f18dc70b8a4d126ead1ef1b1d35466aa8ce91aa246a40f18dd4a597016409d812aa56f02e415652a59ac634fc68680f9030205aa946c00b262e08c493bd2b3251e361a20cc5c5083147be118800b262e35c40c8805923dd499e00593171b1e08c46b8819100b233ec0be91ef9aaa04ec98491ef064e070292ac69709da271a8f4c28f268d471609d91eea34f49cc3c443398016030419c91a71c124a8423d51a780164c5c19c8ded046235cc18080c10cfa19fc6338e0f2542387c695c5c523c91d6e1478301002600540b88411047d0ce6060867d0c1e0ce236cc45f23d10ce6005931708f62d243ad82312442064402c867d0db20ce46c38da5265606ac6b38e7501f2469c05a86df0fb21c0c8e2817086730164118800b0eb611ec98b8b490db219f49598d2b0b8a47a492a83392471495633e8697240e06ac94652078cfa4d428f4c67d1b6611848f44339860219fc5f2823100164c5c910819100b202d436f87d90e060ce48ffc0f909ea05aa8ebc255157934ae91081910cfa363c6b88d2b035602d46fe86e30f721e7c19891d6a3d306ac9a851e589d22f8236cd317244206449648d771c8a37c471f86d91ab602d407c86df0fb21c0c3be93430b8a13b40b68a418a02105a3adc00b262e030405e86850d021a0c33e81b50c1e11ec1b98a410eb60d3c7228df10c2e390c8f2802b03d2109c13d8e370b8a27d28f2c00b1837162c115475b8016030433e860f08f61a0434281b506e6290498b8b4904621a0c33f91e51836361c7018d7f04f607a4005931704624cac6c3819100b208a416883371ace) (ReplayFast.packedGroup 6 0x3a491d537d80b202d436e87d70d8a01940038078846304ac03e80590cfa02fc22a82311c7e067c63384731c6e17fc72280b50dba1b7c3eb87d90da21df49bc800926fa37c4216c5c5085a105a9bec67d0cfe4c9c1268d0304a610bc04a53798832104c6f8842f264e340a9bbc6971cb14a2623b868326d61a5c286847d082631849449327089d4dae72c8dfd08264c9c2178d0c84630164095847308aa01f40ce85ff016a4d0437187b90f3e08c41f3819d08aa4d962878e6aa6831b7c3ec87290e06067403e91a51a321d6c9a04231a58208c29a0c6df0fb21df422a80bb017e04ac03e91a5082610a4215842f1ca6344c028809e846319f463386e30f721e7c36f87d90efa04ac33f82311a320c041e58bbe8463067422a80bf025601f428782311cb210646fe52c18dba1f5c3629114a4770da40ea52138d2e29f288ac05926ed355e6e4932719ed1b9623b86810a6a04ac33f8e751b4a346429186e48d53340c9938df08257002c9a0812b0d52031406780d1018e034c9ba936326ca47dc0418d9b1463119c06146a9a6821aa45188d57252e11ea6abca310d524c5c9b5812b0cfa382463392a116924ab49be4a318d52355c9a0800b26d61454095805f0cfe4dc451891b9222a03b46b0815d01861fbc0b387e894634dac35491eb0016395c09592ad24251aa66ab934100164dac28a851702be017c33e867f26f217ac9c19385248228c48838c6724b248ec6b092c10d5236cc68e92cf01f24a9c96582d10de60d143eb834d231f1c3c0e346a98bd601f402c80b50dba1f5c387800b00be19fc1a3918f069a1aa40e39362946301f433e8ddb1c26357c633819b1caa117c518928b1bed4e169c191cb8016472a9c1d3790bd604ac33e93832703319c956537982564de4722537fa3d639126abd36b0256355c8f58e4508b64dfc23d8e0905164df29bfd36b2682002c28a84770d024dfc095936b1aae47ac722845b2427488c9be4d5788ee4d04005936b0a2a04ac34093791c8a116c9c19381248214dc30c807d02be48746ab80f9242648a29c1c5ff26f94e0628a868126ff47dc29b537d825601f402c937b9ab638f407c819b027e47ca9bcd36b23d54dde0048064a6eb38e48838d94a6e7057c92c5371a20e47dc71c536f8cfa4db6044842697d719f433f8beaa6d711c49a04beb97d617d45f7524185160a546e64bcfa48237b25e4c683011610bc227867d0cfe2f2c5e785fd179104ae9a0800b0256031406780c701a64d94041936988e2030a9b3c2d30b8a2d5a9b2cd09220e33c29b1cd91220e384a9b0d35b220e363c9938cf0a6b734249938df6a5d3380c9938d12825719f4633812aa3870f742424e57811219f4213838108461a0c99f92e9018504ae8e18301033a4d0403e800b00b24d6c22a85150a2e4d846ae8e5701f204fc09586f30dee1f5c3e3870f0e0a05ac9b192a11cbe116c72a91071b32071c0be834f1a0a383c041934ca6c7357414793491bad4d869a091c326b6002c22a8515060219f433f845f08ae101c2078bcb10c647ac734848d01854d7e1a78bb6a6bb01a493ad275038d4d6e8e1828f033a01f402c80b50dc21f1c37b84e91aba03e4095813f1cad4d6602c8d6701f204ac09f8e70a687067403e9342a6af02ec156534f88ce11d473451c3a682470c23680890cfa109c015867f04a2101494451c3833a4d04005929723864d3c22d845f24ce39540438237259e441c93482d31b324a9c9a68e0ea69f470c14b819d00fa016405a86e10f8e1bdc9a7931726ab355407c812b027e37ea9a7d1c3052e01f40ce8059016a1b843e386f71bbe13a49a18d5c9bbf01646a980f9025604fc6ef533380b24ccc70b8d57027e04ba9a6c68108e2145406180ed01d214da9a2c29700fa06749a251c3a6824a5c19286430c6e19f433f8e031cbe021c11b8de9269a115c2078e6905d6359c8838b6501f20b4c6d28b5702ce470a9a6ce03010e08dc6f483250bfe067403e93431acd346637087c70e42380c04382371bd20c942ff80591a32078410e82d31acd4d2616991e0a68f0a241498dcca68b37246aa934381f20b4c91453418cfa319c27184e91cb14cfe04492daa66f0e04974c0df08a54b6e23192d581da030a722c1751c894a3633e928ca59b00c404a528d93b617b44eb51a1819e03448d08d98a50f0da47134be79caa1a0433f85351b32148c5f3433b80b219f433f8087046e09446eb802b03be07ac14a8db9016a00d436e80790fae15ec19d520ba4e61caa8f7c46f23d5102e33e840a8463016433e867f046e09446f081eb052608c46e051d381a2031c67f416982d202d28e4c67d238b11cc30751a1a3ee383a88bcd0504fe35fe12b8d7e94831a14341867d0cfe021c1268251018607ac5204dd584aa20626cbd1c90169290607082828817184c2bd8078867303740614231816a00d40b4c6e124e60192005c67d018208c40b480c701a6002c6768d7d239a183c946400b801606ac88b43319bfa33ec6fb84ed239a37d2005c16901a2033c0058d91066246e46c9433182d2033c0638cf101a6366c8e68d9900164c5c6c793251b4a171433e867f1b2a0cc4180837b17c2365c205844717950cc60b480cf018e33c40698d9b239a366400593171b1e4c946d285c501a236440548231244236541808d4d01f20cc46c581e904de)) (q (ReplayFast.packedGroup 6 0x2f3e18082d316a120f633e883c8d6b05bc8e48bcf08f61ad430c816f23922f3c23d86b50dca01f40af80591b9a354490e80b49aa3002c02c867d0cfe1b843e387211aa237b404382510696077c8bf4d518cfa319c707812b24492f3e43e86192392395c98b8d5100fa0164095887d1ab6067405a86df0fb21df439487030dba1f5c362815f179d395e96091c910fa356c43e86191cae021c8e485ff00fa016405a86dd0fae1b1443e91a51bd2002403283e71ce1002603e8059016a1b7c3ec877d025600bc00480070062104c8d78d130852094c0524e57a39217fc72b887ca35f01f402c80b50dc21f1c390812b236a087416886c89caf01f402c80b50dbe1f643be87290e061b743eb86c5239204ac0af8619179f4694701932b0eb62f3c23f841290fb05bc8e4812b00fa01647048e1f10fa067414b8087046e02d46e686e10f8e1bdc9994d5b8c3239125e7c12b00fa01640b8800500c921f633e867f26324b3c70f46e58bfe490435a450f979e380a216c301145905be095800b0cfa05bc98b842d08aa143c95191eb0dca391422f8d1901da030c43e860110f11b9697e812b001619fc37282689a33395c72a450f88aa116c22b92a1234910b6216850f033a4dcc8fb9371237d143e216816f262e04ac03e800b00b219f433f850f23ee0d1c1a5834d05a2356c8f58175235e0a4405a86e10f8e1bdc68c80ed267e030c04188790b8a203c6cc817d1a0946be0058df71b1e3554076813b01f2030c97c808302fa33ea6adc07d00b2489c6ad8291016a1b843e386f708ca346602c8d9b235e357a287c42d02de4c5c095807d0016016493491eb244602d437087c70dee4974976850f1a31497671c8e4501da4cfc92e450f8cfe143a68cce031be234646fb526988e211cc9138d5b0de609a48dcc67f06021a5c5f24d5b88e611947344d59816a48ec36f450f86022f9442e8697018603b4734442d885a06740cd937323ee356a216c42d02de002c33f834b05a246e48fb83250a1e4c5c33e8d5924d110b6287816f025601f400580590cfa488c05a86e10f8e1bdc21691eb25da391471f8c67269a463c71b52eda62e04ac005867f04d21434372c30110ba4d32286c05926a909a633e867f1bfa39d4633830104d23962216c07d00b2143c0b79223016a1b7c3ec877d262e04ac33e92ed085a143c0b793170256057c005867f0a1a03a4061885d10fa1a5c995450d8dc61ee43cf850302de4c5c095867f0dca1a5c5f2850d0602148c6c752ed8a1e47aa6c9c42f10e5143e0b79317001619fc28791f7069646e49b982d108e605d46acc07d00b237bc14880b50dc21f1c37b8d59261204ec6c952c5a5ee071a287c50f08e246fa287c16f262e11cc6a8812b00fa016433e80b50dbe1f643be850f085b37c47228c67085a38da287c16f262e11cc6a8807d00b202d437187b90f3e04ac33e867f2682143c9628301259f2f842f78be4a58b11c46fe52c1833a4a260cd8d5aa37f06740cf8e3e82df002c32186370cfe46fc0b752698c1e3912917c00b0cfe0d1c1ad91f71b25461691780b484630a348db416f846205bc71c80ed0256002c33e918523d63914633925d9c6e030c8c7c67d010e497443c5185846205bc379c4651c7105be118812b0016190c31b867d033a05bc22a91850a2a47ac28b8c6705d64b3c36486f324d20b4c96246f380be39a49ac8e71220e1bcc6cf8da50fae463a8c2c67d040e4bf473a845f26a1081e22a91ea82df067403e805902de11c48f585ff016a1b843e386f71bbe05bc1188471033a01f402c800b025647ac2ff80b50dba1f5c38785150a2e017c32186372686357c88382eb1a9a358436481c682df08c4095800b040e47ac0b78de11bb637a468cc69701da21f4061416f833a01f402c8231040e47ac2ff80b50dc61ee43cf812b0cfa19fc633816f1a320c045f0918517c934660058d1924ab398c6fe80ed1bf534660ce812b0a1d0cee0be925482df067403e8059016a1b7c3ec877d0e521c0c095867f1cd234648d280ed060207943ad841310ba05bc11c8429011e094c0518d12840f0674118812b00fa016433e867f017e11cc2ff80b50dba1f5c36886c50e2e11947318e690d2e2f941808df726b64c4c128824d006236f400e802703be094c6808207012204cc085811b1a7108c688a833b046201f402c847123d617fc9bd523b8fb21df219dc33b222b115422d845723d6469219dc19d046211dc095807d00160164340867d067614548f585ff016a1b7c37087d90f8e1c0c394877d0dee4d646ef8c67268647fc29b934501d237ee04380c289030224211433b88e208c6095807d00b219f41188481067638fc0cf8c671c6e47ac2ff8e45016a1b7436f87d70fb21b143be937925da4452240c67d08b2115c9a8433b846247ac2ff867d18ce01f40ce8059016a1b7c3ec877d025619fc19d83e7090248ec1808be51bf639c291dc6e30f721e7c36f87d90efa0674095807d25123462240c07d033a016405a86e30f721e7c36f87d90e0604ac009817106024d9468c433b8cfa319c36f87d90efa1c0c36e87d70d8a0674095807d00b219fc960833b06022f940b8800500c604cc2408dfb88324dda240c00b0dca48ec719433b8cfa319c37187b90f3e1b7c3ec877d033a04ac03e8d1926d61a5c286851f1bf60cec2408412a477) (q (ReplayFast.packedGroup 6 0x19fc0bc800b068e00246b78287256a35ca370c42d169205e419280091ae635ec6b786e108aa117c9bf46e1801235ec04081790016016433f80b525161b846b887c70e42494c1a54b49a39605e2520c059016a016464f4179801205e42168d7682f319f463391c9148247242ff8179085a00246c38d731af635bc040845f169206846a44b4981a2002495980591a920b4c2f6918494834c5c21686f6907b0d3c0e044279482359a211ce0f1bda171470f441793ca278c19489f8846f4d4c5a48dec82f34acc33e91c902f2391411b85c5267108de20b8179a392002c341867d02f220f498b91bd046e1bdc23b80890846109c99b80c2907b19f463391c90bfe002c8de80092566002c02c8d871ade35ec37b808108be021c9899327269a35b4676812b03c2031c2f680788def002493b41798dee05e48e49317046e10b600591bc846f0024959800b1afa361c99f928e82f3002437b883d025602fc8e4800b0cfa19fc2ff8a7902f2009c07880fb04a2319c11b8465085929e62328d7c907b02fc00492b3001619f433f8467269e11b46be8e5502f2171401382511bed1bde05f91c9001619f433f847102561bdc98b91e914f205e401380fb0456319c41e4c9f84521b8416891dc907b4c5c8f4812b01a6115495980590b1620f403f80b50dba1f5c3628c9f0b8a185472e4c9f81a601646b38d471cf200cc09b83e900c520f670186151c011bde238812b239217fc06980bf001619f433f8a7902f2009c07880fb04a2319c11bc4552566016411b807f016a1b843e386f7193e17146eb8d5d107a34d264fc0591ace351c41e8de8846f115405f805900be08dc6e48d5501020b4c05a9231250529e60698455017e002495980590cfa19fc6c38c67251e35ec9899327049a02046b68ced04a602d401a842f248a0252520c5c51aa920f616992808f831a0c0428083011233b42278d931af51ad61498dc8885b002400580d3237a35f220bc009001619f433f8d771be205be042816e846f0024005867d0cfe35ec6fa816fa45605e2095c1a1034a358a004c00b0cfa04ac00480c501a2034c0b7823723a6384c04191cd234249f46ad8174846f05bc00480cf245d05be20b800b0256002406880c701a605bc11b867d085a340c72291cd244a38da286c7c10eda1dac1aa442d8cfe04ac21684178256002406880d302de033c20b93631c12387c9098e18882f002406386a90012031c06780d326c205bc974800b0256105c9099254882f002c095800901a2031c069816f08ca08de33e867f1c2638e4734935b060246e45f08e630b8a39542368d1882df4a7400480d3018e03140058d090106005623980c2801304ac0048015082d0026004816f02561a14340867d0cfe08dc00a92fd0a1a1ad441e830117c22f943008e75220e0dcc6d2887d869e2ec241ec009002a19f49c0473584ae2ada364c2eb0bef1b242fb4237801205bc09586850c8618dc340867d002a4bf428686b50e6a117c9338087046e481c88383731b66319c1758e370efb0d3c2fb47358d0a1a047228e75220e0dcc6d2834f14751ad600486b50cfa39a422f8c671ca9143668e8e1e802b081c004c12b0012005420bc1750cfa29f42f78a78802b19f400486b5001619fc1a5883d002a0a1493f82d100fa357c07c819b2451005641e86b500124a74005867f06960b441a3834d00b219f46fb8087046e47441288ddb04a6077c1439148801320f435a816f025601f402c867d1b4e002498b8b49016a1b7c3ec87030e521df439a850d10fa38e47228c671c6e463c2e28419082e0054214823b04a6095c68180e1014521f65a48da700fa19fc180885d02e221f400880f501f208e4129825704aa49848ff8d471a26371c029911490fb19fc5f2867d17c217bc734450d8d6a369c03e8059107a05bc0049317169202d437087c70dee143239ac6b51b4e01f402c883d02de002498b8b49016a1b7c3ec87290e0621f452087351c71290635a812b00fa19fc180885d02e2004407a823904a6095c12a929d1a7234246de91eb00a602ec04e487da62e37dc39ac4692541002635a8da7025601f402c867d10fa17fc05a86df0dc21f643e387030efa1c8400487351c72374c7228c671c6e48f420c857b06f6443471a4735825617fc33e867f06022f84930873524da37a239ac6b51b4e01f409583010cfe2f9402c923d0bea3452004c6b502de002c0048e390de629046f840098d6a369c03e805910fa17fc05a86e10f8e1bdc6ef86b51b4e01f402c887d0bfe20f40958c9f22fe021c39a857b001217d453e4009907a01f402c80b50dba1f5c36291a5001244340328e5307c239c28bfc87d268a380a64fc67d1bee39a464f8735810e02d436e87d70e6a19f433f918500f20b440ef86c9049e094c152511581c2027243ec6b510fa369e0ce819326ea46fa43ec87d222a05bc9a9883d025601f402c867f016a1b7c3ec87030e5245fc6e9830110ba05c4008823904a6095c12a8cf724a2369a8bfc6e10f8e1c8423480590cfa4ac288ac6b5025619fc2168e3890fb19f493f887c9caf10a4249487d907a1ad433e867f1bb637dc71c8293010e0944126819d03be094c8d7483d8d6a05bc095800b0cfa384c43e8e1f107a356e2328a41244a37b26a8c65524b521f643e83250d6a05bc70985eb08d24dfa35ad1150d69) (ReplayFast.packedGroup 6 0x334c6eb8e5f05d6357416982691bea09440158d470b2e397488286151ca909a672f867d0cfe0c045ad85ef16ad047668e85ff011a02f4321863f0c6e19f433f82eb04d206ac36c9313264e0944015811d109e01f4004867d198632e46718cbd198232d402e82d308be00ec0be80c912ca491c2068960823b19fc046867d017a1b64128802b004e0074126825304d206ac99393130466190c31b82eb1a3a01f40c880c10c5e18fc34086830c821ad42278d470b2e15cc1ea83f30cea12e43798847023a33a41698ddb1792355a08ec333251a059c68b85f725a60472379ce691a2639e42178bcc8db3023413481ab0c8618dc1758d1d0bfe02e437986d907ee216c4384b558b8a4cba438c6430c6e0bac379867d0cfe21c41808b550b8a2d944bd8bb71a2e4b4c9684b558cfe37a46d28d131ace0b4c0be895690e3372467d8d551b1e0b4c0be84e912c11b6637981ab017218fc31b8c6d008a34e42cb8d1906022fac31f86370b2e1a0c33f8de91ace39e41698b5510e2112c2d183f3169509a6321863705d634740468191017a18fc33e867f036609a41199313264e0934128825300561b643e0884f9a8e165c88247c18012330c65c8ce32222336c16987c08db301f431f86370d6a351c2cb86d884d3213c18082691a91213e7018dc91aaa0b4c4274d498cfa19fc5ab8b510d4f1714353433b8012338c8888cdb197a46e46629327067632d25a4c4ed23722d22695c6970a46325a68ed325011934660d58df71b1e37246aa845701ae4d0a636c6830cfe113c68c830110e233a41698ddb1b1a31b467b4ce98cfe35346af8c6d19d134666fb8d8f1b9233ec6aa842f02fa0b4c4ae4c9f8cfe34346d08e6318db05f4217896e969b1a0429a80090cfe444466d8cd7197a29e62918bdc90e319f433f8b5716a210345a64851860234aa379c009198a0c04438408d80121a0c33e867f011a021c9938251003a47243798d771af632ec6b78d8719da0394061934d1726351c68e8a791b02113c6c2842f0d2e15f463646f3a39219fc046867d010e09440048851199a391407280c31a8e1bcc30a8e4290a301f48e4867f011a19f4043824d04a64c9c989819d1726214464f46d98d06113c36c8d19108e0b4c6ed86151bc9211e42385ed24ad34666f482d31a31351e072801d1a730fe40394d1d81ca0f340394d199cd24ba4353842f16fd327e00486b519a52e4e0768b8388ca030a428c08d010e19fc33e8251003a039406183cb00e51ad60048ce308be330c02e86b4908f19f45c98ba3081a2e0a37cc0ed14611b66341844f0cfe1b646af8ce9085e2f14630833316fd1ad60048cc319ae330465a8293007610bc0668613a6420252046c08d0c264b0493b46138c2635dc94b812a8c274a5c8df408da442002434286810d0619f4309927710a202346668e371c8a03942e28e230d6a1be442285150a6e0fdc03980470092011468b82811b6a340c12c8938908b0024666867d264634641fb8073008e011468b89c28df311c464f46b581ca0da4213c15503a90236321863705d61ad433e867f060202346eb8d5d1cbe01740f280f905a62d6c5ab85fd24c60892046c3010c8618dc17586b50cfa19fc43880e5011a13a45f084270b8a0b4c6f44269882209a42fb91b906d238ca208c4ed0db20b4c6f0408d860219f433f8845108e2d445ab840f084e171420880f91bd207949a181310df21ee4359872d002e08e4017808d04a602746894bcf92ae0cbc4b54871801219f433f8cc319724d9c67148518c2649dc321863705d61ad40048cc51be237d46e48d551c060394169845f109e4d0c428910707ee363c0648cfb10b7011403948518012331407286831bee033467d804510a2112c42cc3f300e52146022808301ca027a427cdfd25e61f0634b8b988c27190c31b82eb00121a0c94e8613256635dc6bd8cbb1ade35246be80e505a611cc0618083109e1f02309d29d0c8618dc17586810d0619f442884730c2616145e7934d0a2a020c1e7844f0a6e06d442c8e3726ea390c6818e3d085e0f9443848598cfa19fc180884710ce2174431885b065e10349438858979f4a74321863705d61a0c42980e50186020c2278bcf1c6e4c8c71c8d931a052f3e33e867f0602211c42e886310b61b6420682d31bad214e321863705d6002433f8cc3197233348888bce90a34a74321863705d60024341867d198a37c46fa8dc91aaa039416984730186020c4298851109f113c206884e9a3338fc6ca86810cfa14d471c852319252d2673a86810a6a2d247344beb8b8a2faa64fc465193e38dc72c8e5f06021a5c5f34c9f8d0214d464f8e3f09d209a264fc67d09da49a45a48d951c8a148c2e28c92969319fc18091b917ba148c6d247219c72035c6ca46f7801232f406b8cd68ddf01143f546b58d6a0a3c1468dd28d6b1ad46f846e19c4e13b4716442d847200440f281711bae13b46f041798a461422004c1790dc200248fb842d24b1002637780090e4205e2377c42d00124c5c37b40098cfa319c216800880171ee4377400996921b8405380af02f2002400580590cfa19fc6b78d730dee021c8e8825104a60d1c1a581df23611bde33e91c50ded1c868f7847a8dc3498400591bd02f21b84005867f06960b7c0048d748dc31b8421680d1019e05e400492e51ad51b8600586e1237a))))) (q (q (q (ReplayFast.packedGroup 6 0x2eda216c17d09d2261a126c0870d0a1a0c33e867f24020932208c6430c6e1df2103c0090cfa19fc6718cc5197a1714180935e823b19f433f84232632479200ad3250d061a14046867d023a021c33f824d04a207ac141820701ba0052103c11d0cfe19f4043824d04a602349a3819d00fa10446eb8e0f1b3201741a780d5040e46d2208c08d0cfa047494986830d0a19f4043867f049a09440f5828304a64d1c0ce807d0012081c20884750186036c2168cc888231a043428373268e067403e8411085a036c00a442d8012330c65e925f00ba0d3c8da441180121a0433f8cc91b22386406d84ed018611a429a8e130a4630245ee8329192d047633e929302390cc604683310e6a214c42a86b486631a14341827f0c8618dc1758009198a37b46e48dfd1aaa13b416988491552213c457411d811a4d1c0ce807d001204746698dd71bea01740f283010662104402281dd1c4d10466fa8e0f0012334c34286830cfe09fc682825701962adc11c8abd0e521f6436f80b50a0e39648838e55089e2ad423c843915660fcc72343319bea0c040048cd31c1e1a1434083731b320d3c19880db008a101c23a85150a6e103e1fb8072880f19fc5d88bbb0d023964282853317650cc66fa8e0f0d0a1a0c33f9116823b023408e8331220e1b2442a8735106e0114423829f90aa0c040759107268e067403e86850d0619fc2768de100ba10b43ec86df0e3e1d6420380b5081e0a7c71691b7109e0cbc13d8abc881f441c0ce8410880f441c735862f0cfa19fc320840f080e2f2c1fb8447227a393425e8d3f09622f62216c07d0e061ca436c842c906f441c0049111060219fc5164735860202349a3819d00fa1a14341867d0cfe09fc39a887104ae032c55b8837157613b42078de1016a07949964735801219fc88887351969215618080eb220e002434286830cfe19046648e1909da212442e8155109e09ec6d78ab704b233fc02280a1242201c4881917d1a4e383470b84b117a11b268839347033a00246628ded1b9237f402e845d09da212436487eb808a0772364c009198a05548838dfd01d601f467d80cb016a1b8c3dc879f03ae145c2844331823a11a40469347033a01f400486850d0219f433f83730662330c6e48dcd1b1a039c180834f01aa21545db8bb1081a103c2768bad016a378436e85150fae145c245870f038a071c0bd817d0266347c67b804d00e10cc608e9297066117fe37180b4866301743408685011a0dcc9a3819d00fa19f433f85ff06620c043f586c909da36841a780d5176e103c05a86e30f721d74208c41124f51b26340868506e6190c31b86c88fd7190c31b8e190efb13b4364433181161a04342837308ee190c31b8ded1b1e0cc4175877c8bff1a14341867f04fe17fc18087eb10fa13b46d08d7f1a1921f633f8bb1156e0d3c12b8cf08fd719fc6c88cff1c3205f427689728bff37b467d8d8f1bfa05f41a784ed130d09a6004867f198a332465e9111060221f208ec08d04d217fc6e48301023a1fac02281dd1ba11fae6e68dc91bb61a14341867f04fe113c67b842f04ae2ad208ec5ff1b920c040468dcd0d0a1a0433f83731b1a0d3c5d884ed023a37822ffc08d04d217fc94b872180ba4d1c0ce86b50fd60c040f28b4d1cc6115c3904b4d8d6a0114276884783ba2122390c0e300fa386406c872101691fae0228dfd09da21240aa87ea8d6b1a14341867f04fe113c35a830110e2211c7098e6304ae13b455b48718d0a1a0c13f867f19fe34342768ab7115e2124427c04903b9212634286430c6e1a04172836f0bed211e33f842f156a2f1412b84ed1c311ad6342868304fe190c31b867f1bda33ec6fe8df709da10bc5698bc518c222bc199804903ba0b945bf45ff811a09a49a386850d020dcc2ff811d01b601740ce807d0d520c040f286b50e431b7c3ec872904721b6612992188d6b1ad47098d9b1cc6035499a46b588ae02d406c80d71b211aa634085351bda363c6fe8df7069e13b42918c088bff1a04342808d06e61a0c227811d0d0a1a0c13f86810cfe14d42ff8301193e13b44b98bc517ba2ec455b808f037a33c22ffc6810a6a37b467d8d8f1bfa37dc217834f0a462ff2134d347033a01f40048cc319ae3314664805d01b2115c18081e5016a1b7c3ec87290472094c12b8255196a3304041804f04d2037404e426986021a045a6811d88ea4b0a046c6370cfa19fc320808d017a064408e8d771af635bc040805d05264c9493b8d8726264c9c126825108be35b46768253003a00ec1348613019246444244269801232ec219842f1af244246be411d811a064405e80090c7e18dc33e867f00fa04746668dd300ba448c68e85ff1c8a4ab41348df10d5209440158d470b2e390c882857d1c72033403c4269823a34749568e450bfe02346e991231c6e002466681910172190c31b85c505d609a496486b507ee216c02e8009199a01f468180c9016a1b7c3ec872900e608ec02482591b691ad6046811d1ba638dc68e8e450b8a190c31b82eb04d24b240d592ad0bfe448c02e8009199a01f40c880c1017202f431f86830e4202d436f87d90e5208ec12986b5008a028469c844b0b2e0dfc1f983d48d6b38e471b86830cfa340c227842f02fa26aa134c009199a06cc711815506d20bd208ec08d017a0024321863f0c6e19f433f8d1d023a) (ReplayFast.packedGroup 6 0x8e403980470092011413d88af1a2e24e211cce451c1200246668401053d081e08e8015011a4a6c11c411d8d021a140468373002a4c5c33e867f023a383c6cc8df5069e0c045dd8bb7080e4a5c2f78e5e823b1a04342808d06e6005408e823f01ce09a41808207081d0cc60f4821484d3039c340868506e64c5c6f68d8f069e0fdc42d8d8f085a33ea127c45708be39a211fc015011a1a043428373023a4c5c095850f0602081c11f862f0c8618fc31b86830cfa19fc127807300de11c41fc83f30a6e19d422585710a2a0f3c05e822b045e07a4173827b02a6028468b86f30b8a25ea127c681017202ec961423f8d522d241808e191b420d3c23c42078d0619f433f8047008a012c68b845112e625ec206896e823b4c5c0048cc904d24a5c103408d823a0054004808d1999047608e800919a6023400a411d802a047411f808d81ca4c5c34286810d060abc1568371011a0a04022881700e60bb41e7822e847f4c5c004867d0cfe338c4288cc4823b4a5c00a9317001204746668e371be2039494d8e450b8a211205ac0b50dc61ee43cf8508823b005498b8009023a334c72c8df501ca0c0494d8e5f0d2e2f9c1578015262e37d46cc800919a61a14340868306e208fc0468d05050236e40be82591279047600a812b0676039408e82ae849b117422f8e74823b03948df931724421a14340868306e2023408e823f05020ab211fc0e5008a103a08ec23f049a368406b8457023908fe7318b491bed0476340853523d219f433f811d049a39d46fe83010b8a078c4308cf5047d0936340853509da2d247018d2b1b1d04ae94d8014823b19fc6d58dc11b160c042768a78811b012463582ed233500560468015023a04ac12692771aea00241988cba849b35cc883824d1af904ae08e80151af602040468d771ade4d1c0958d751ae6002465d86850d0619fc42783311ada35c413d8255082d04ae6bb812b1ae601746c08a15001232ec3428681069a0dbc4278d6d106e1fac676411d802a35bc02e8d7b010202346bb93471ae64acc33e867f1ad6065c1a780d5023a102c93b8d87010e117c8da82530bda093c0ef80788817093494e8d7c849b11d433e861b0c1216146c2411d811a00546bb86810d0a0dcc6b793471ae635ac06a8d7b0102065c02e8d81142a02d436e87d70e1e0d3c0048cbb023a4a7493b8d87010e093430b8d84823b36046b580d5001232ec6bd92b30d021a0c6be85350a4630240e3840d02662ff4377844e802b023400a8e371c1204740da840b1c8a104430c9374881706d46e98e09001233342089375081636d44278e22881711d403e928903c2036422b828700ba102a208ce3f09da104471145058096440a208c009199a213c1988e091b6a1a143418df104f609544f6411d802a023471b807d1b2a064c08e92ad082238246ca80d51ba6017414380b50dbe1f643948e450012333411c80e7080214140398df100320932282c287001233340f285c50476094c12b92191a0510467228e09053f185c721424d81ce1a14341867d0cfe10049168073003a0114141824e8473391470486191c7104766e99297023905e60248072823b4a746ca819300fa382406a805d050e38fc22e80b50dc61ee43cf84ed02f238e200ac08d002a141414f9107023a383c3588e5e823b00540468505053e441c11c811d082238ac04680150a0a0a7c8838239049a0472211d1070a0d10463648e06823b023400a8505053e441c20882390c8618dc08e842305ca37bc213c67d0cfe0c045aa4423a20e06ac11c850701c6109a11cd347033a01f470f8de91cd2017422b80d9016a1b7c3ec8729047238cc004833119c508e60048ce301c601f4701932b03ca08e412982572432344a208c681220e4d1c0ce807d0d0a0dbc2088423049b1b241268506884701f40ce93470d021a141b78411220e108c8c491070a0e213c0aa845f069a067403e86ef00ba186468488371b79141e004873c884706ac004867d0cfe3324211931901c6218c9b44411869a441c0048ce31c3e39a4071884f08ae03643ac85070db2344a14fc505002a0234004829f19a6397c72c869708220cc471344118012334c3e0884f1c4d0a7e35a850500120a7c2088cdb1c5a0cc607180870cfa19fc0aa884f0e0601ba14fc08d002a141435386b50efa19f433f8847066237846fe87210602171439a829f17c10cc604684ed06622122423c009198a44448dc8cda8d4f386435384ed0d9221223bec6430c6e1df473a46b58a0a00540469347033a01f400486850d020d341b786b519a6375c7078e59109e017497e8db9106e1fac68247c19b72383c34286830cfe37d413d830123ad1ad6340808d0d0a0dbc28280150f821ad2126c7eb04991f063e0824d0fd60024888921319b520de12d80cb23691f06364834d268e067403e800919c639d40aa884f25fa1d643778d128eb3371c065825b0a0d1b2604380090cfa19fc66480e302aa213c3648703803a0114980824e8d9300240378cc88d6b1a04046868506de0cc600a85050c8618dc19882eb0fd61f02198c3310a091a9e0048cc91b9a37b442a87208a0b005404686850c8618dc34083730a0a375c7078e5f1b320d3c1758d5d25720b4c2f78b688a0b1a04342808d06e6190c31b82eb0a09141e6f4805d2369141627485f688f319f433f8bb10d4e)) (q (ReplayFast.packedGroup 6 0x1194248427784ee09d43494bd980560f025e6c3eb00d12f2e29081c325ee49ba5e4c79b23d92eee2588112976f054c037400b80161aca40bc19b01f2205a42dc85b00d12ece17e816a975b019438e823096cb11cc8854b5b809201ba5abc35d05e92d5622480a0969b066c13ec0f924dd09e613e869104f12d2689d926e95770bf41a68342956b038422380a095670dfc1e14a798bc609fa50ad23324dd25ee9058064915f1dac1a94385870a0e0c325487d833e1e6a438c06123be1d7a430c06110b71b148f3926e90ab1d2c39f485381c621460a791ac8fb3032c01d825b0fb121261fc8178908f1c8c89d8130908b04ec3af48378cd20baa40bd23302611f7e07c81308fb71cb499d83368b6701642d947d980f6486a309c07b0c2501e602e80788e9f19643a747d78192491a3e7c195242d1f1e89984c48f870e1c89c47c180fe4c1a3dfc0d323851ee603d930c8f6f19348a247b580a6452a11fc195047d1ebe0ca92ca8f5b065495347a980f64b323d3c28d249d019602c806480c30164030406780b2019a031c05900c501a602c806882d701f40b5421d80ba087204ac07b012908ee03f823a82db01f40b6417180fa05c2048c07b01211056040841484430174110422580ba089210fc05d043d088e02e82228263016c098412d80b604b2097c05b025d04a602d812888270204209409380f6024a04bc07b012d08f603f823c8f47193489747a18f9e1eb23bcc7cf0ef11d363e7874c8f3f1f3c3d347338fb61cca385c7db0e151abe3e386ae8f2f1f1c3cb47198f8e1c62376c7c70dd91e6e3eb90ea8ef71f5c3db476d8fae1dea3b5c76d0ed51d5e3b687568e931db43a447998f7e1ed23c8c7bf0f5d1d863df87a88c571f7c315449d8ec212723c7c7610f451e363b0879a8f071d843c647778ec21dda38dc7a10e351aee3dc86ba8efb1ee43cc47158f721c52355c7d90d551dc63ec87708c571f0c315449d8f22127235dc78f0939005e35d80168d6f1adc00b46b38d66005a357c6af002d1aae355801684630174118475f81f2016c90745f7832617da3aec66122f51d6e04391548eb31934894467b8c9a19ea39ec0eb2249107e044841e814b020c05240a1810602822b9c64f0ae510860448420884b022421245d78cfa175a128c08704a1092604382488497021c1254737810e43fa18ac67f062919d632686748977194425d45db8cfa176a04fc083013d0276041809c8147020c05145718c9e15c22bcc64f0af115d632785748aef193c2bb44bf8ca212fa25cc651097112f632884bc8bb319f42ec45dd8cfa17722eac67d0ba919e632686788cef193433b431b8cfe0c6a18bc67f062d0c4e33f83128e6b02148774173810a05ca0bbc08502ed101e20284068257021c0954729801249c2392c04922411c86073922c8e0f002467147038012336a380c00919b11bce0048cd68dc7002466946e18012334236fc00919911b760048cc48db3002466146c98012330235ac00919791ac60048cb88d53002465a46a7801232ea317c00919bd18262f286928bef01f407a817b02d516ce29483e726b9143e2a9802c8a0f17a413d44e989d205f40bd8ee289d33c340c08f6888f30a2406a834f054910b639b8728884f1a9419090f88847067402e82d326111066026811a882f4bd438343758f421d7a1b6c3750d160db2203c0150cfe468c3218637080e0ba2208c7610f05102e0248c6a880f005433f835b25e20d1a1e6c6d106771f5c380429f80f6032c12d803b012109a600b92d90e4908fe0798135025108e606f82ae846f0bb4157412b8cfa19fc128411d8012332a00ad2d70029023602d805d1aa5005600a9317011a4a6c93b408d823a388c08e8015011a04ac7048009199a038c98b8df11c6e1a143418155109e01bc6da827b008e011402582551a5e340c11c8e348257002466680e3262e1a14341823f04d20a04022806f02aa388a08ec29f011a190c31b83cd023a04ac1738237067638ca11bc6430c6e0b9c2fb92970dc104ae071862f0c6e1a040aa807703b2075417d81ab0cea1004297411d811a0f34071829f0602005498b811d046e067491086850d021a0c33f834d06de0554427807700de09ec00e8047008a04ac20582d124f61d7c3ae87a10f721c243c0872d080e383c69a8d05115e06044954407833a101c3ad9107049e13a420c8d14881718bc31b868105f216cc11644078602067495284ed237234521e6c29f060204740468015262e19fc1e68a2d00124a5c88843cd801233246718423108d0a7e0468015262e04746f78009198a038c6fa8ded0d0a1a0c0aa884f00de09ec02380450096348c67d88af1be608e62288181086624c208ec08d002a4c5c34286430c6e1a0c074812b023a08e411f826905020114037815505ce38cc14f833b884e389a14fc015011a4c5c11c86430c6e1a1411f868304d20a0402280e900de0554173822f00e6020c0e583cd018509a607482ac847303a411c82ae823b02340748015262e00246628269008a0472134c015011a002498b8cc5047e03a43428683053e09a211fc84f047d0a7e00a9317011a0da46f7426985020aa211fc6430c6e0b9c8cd423980120da466542078cfa161c305411d80de05546f7408d802a4c5c00486850d0619f4046811d199a38dc7048df1253639142e2820701ce) (q (ReplayFast.packedGroup 6 0x4ba8d8c28700f145960cd819d22c946be15e8709863e0c521e6c0cd033e06042768c61079a1c228d2c1e1052a087a8d1c4b90241468602280db00e11dfe22b842b08260e743b9877ea32311cc1ea485f8112021c2f585c50bea218c42f854d0bb9463e2c587bca313110470cc381083d1c2607a818102d905ae18082570e1205ac00280111c311c2638491fd0e5e1b5c3e080070121461627681709c330a1470c47df83361f7a8bfc05b03464afa8bec0fd003a046a8bdc28d044945660d08130a2ab036c039514b8776014c2bb5149891214ba29ac1d3091a14d26e0c31d1b81451611580230185450e3e587a50abd44e633f831d0d2544ce24f86690c9544be3529142a253011c03a51278a7a157a892c1a91bf5448e32a866c8b6315142d843c78bde14f41e385c6a24300b425184bb022e075288fc5ed0a86171a88bc32f06a5029602880a4998b02240438cc4a22b0a6430f5111a0d641cc2e2907c90bb21744024d159a2a01922d8c5b10ae13c8612d8f20a213008c1145103891614da87fc5eb0d3543ee7b28f5902fa3b7287cc2cb21df1d243ea8670a1d7140427a8872a023193c2f386929ec7020c043827f04f2179c77e4f578ac21d163b087449e0b0acc08582ca90bb13d442e4843866643d2415c7cb22e24aba406c7f909ea20aa3ffc53d0ac11fce0438f570fe605f40c08f628fe73d5c04180871db205ec78247ed823636823f4c7e90ffe1fb408887f28fff043408588428fd31fa43ff810f10193fb600c8023041d3fa601880609fa70abc13c47558f321d527abc083010e021477c8fe9030e3d5a7d8c27f016e0aba7b3c5450c953bf600c802304293b0e7618efc9e133e540c08f389d873b0c7b381811e113eb68ac87e29dfb3bf47f64f69892e113a7adc03100c64c2c3d448558cb20aec165885505ad3d1632c82bb064e45927a0c6610ced3cf605b82ac9e1b198435186769dfb3d6c0c38efc9d8705ec0be8ede9d7706047874eb583e208aa73cd34b1ceb477c094439794d6295c1cb8a469ce307dc0fc864a9cd701fc14292be892b03b424a4cff86fe33fa734c293034a490a731c13f025d397e0d6830f230d397632d869a9cb303a472ac1a90185394e0748e4d8356030a723c4650925390e1308e3f83d609223eec7dd0f9138f62d385671c7343ec337438b894a130c1c5864a8acb14f42b24e37885e10ac7704e358c3e38ce35f87d09c5b3b9c09f8ece9c5717742f0841e9c4f03ac06e8ee499f733ec7a2845f1e79388e27684129c33095c70c4cfb88ae33ea70fc0530241386604892eb2609385e2e284149c27066c07c816a9c1f4c2c0484e0d81a201825ddc041177538266338c691c0f17842eb46eb87c212c437580629c070c341a24e0181e603e476846eb8dd6044a6fec101230d37de1bd8df58d561b1a6f9c05b23e537c60cd8a150e0a05aa6f7c057005937b60f18259260937a62a786670c95379615383210bd2026413f442d850a0a9421693049bc315dc2f285e70149377e14281e304aa08ea6edc0bb04560074039479f88d61e7a6ebc195246a04ba6e9c1ad061e0d0a6e6c30f049137262e4832504660c4a050c0df0141371e8ab87669b830cf415e83129b7b28442d38a0a9b7314ec2b0412581f6461a08fc1250036047a6dac5ef0d3536ce1d684be9b5f1a843d147b3897219142b8479f870e0f521e3c55f0f3e1eca1dec3bd003e0f1a6d5c0e10141097e03d807f04bd369e1d884be9b4b0acc19782d69b43127c25d4d9b876a15da6ccc66905cd365e12283189b2b151c2ea4d938cd213126c8c54b0059363e3e586708c13193c3044d8b9b160b2a6c6c54b0a9200b26c5c6250ce1361e18f86929b0b4b841a9425f8542097a6c0c3b1097135fe12285d69afb09141894307856a0c1a6bdc08100fe172a6bcc7cd0f6535de3e686708b9714f42e54d75861e4aaa19cc083067135ce00d820e9ae3014404f4d6f89024db41c084529adb014c10a4d6b9ada066c6b54d6d9ada3eb40d190109adb06840ce81a51f61334e0758cd29ad7067c0ce8fd29a9b353475a82971d7528c60d580eb1461359e01c805b0192357c11f8d63a3ce1b426afc18701210cde144834f066d357632782149ab715342ea4d5785120d3c6aad2bf06ea0cda6a9c0cb086600f404a4d4d85160a247614d49808a027a69fc4690c1934d62f484509977024465d81c29a5f0394025911e9a57033401e8439012932d62ef8cb49a4f01f402e8293033a365a691c0ed0559347e01a80648a1f15542874d1d8b1a16443254d198aae192a68bc38b07130e243254d158e3a087a689c2d30846478c10e4d0d85a208c2684c46507a92d5624f84b884e709cc5aa4d0583c2340438e821c9a0703b41574cff87e20f5267dc45b1e8133de22c879a99eb0d6c1544cf186ca1a4a676d30b012533a62f085da976f03945db4ce3a3ce47b266fc5470ae12ede0238bb699b71cac919842299b303b42494cd78522490a669c52d03b50d8e1b1869299a30d2415e9146867f0cfc0614ccd83621be2665c1b122593326308860f198b15342ed4cc3893e45f2660c5e3050132f60e1809319771b4c3884cb988ea184265ac5470bb5327e37686d4992f478c1114c6da1ae118486a4c6b856a0c0a630c43901253026073912697fb1b145f5d1e716992f9e29481c297c3) (ReplayFast.packedGroup 6 0x4d343e4851d21e2459a9d7c501123531be02b8053097926ce63784ef09ea26ca637cc6f09f626c235ec6bd0cdd38e671c912693cb080c4f253ab89fe4eaa9d6c4f109fa2ca29d5c4f109ee26f26c7c2b30f8a363a462c10d118933460b98cd1062d4aa63e5810b23fd364629d865725510ee62bc8573077236428b7c32522dd3d9e3a282ce8c0719a47b346018c0618049d4c0f324fd4c069509300a72f195c9cb53a783a214ca9d2c20327470acc16453a188de030a9cfc31d057a0cf418a4c53a73e314c4d184f91365314e27d850118a54e7e27e84f709fe269a9cec04f013d2fe65fc850113090b363a282cca7370a6413d5365865e4d929ccc4770a5d45ce8b9866c9ec33d847b7817d1dd94e5e2ce866ea72b19fc15e8de8a7270e1c21248af915e1f92668c17319a14e4604d827ea71f15149c6c6650c95447e05d911ea71702ec9b65389a57a0b2c1598b52a70f059c4cc535fa6be19c29c2d36d08c6114a9c1c0c1069135de3a986551aed4d36197934ca703481c2bc537f81ce01ca9bdc10f05954de632686a10d254dde252802ca62b4c5433853758cba0cbc34d438f871e4db28adc329258e456c6354d519aa24af29b9c46f223d07e60fc81eb0ae5447e128802b26d935e632b8d79223d4dc62d0909f1a7b34f43f1536b8992133461d45b1875e16c29b3c0eb092d4d963a1915ca6c7169c30f51cb8f621eec30e509f8cb6472a643c5f5190d409e84d90270a46427a9b0c111021e22629afd1ff0f954d7601682c526b7129c3254105894e04129accdc706a94d5600f8214a6a7069c1b953518bda32223eec7dd0ce14d3e3a482caa41f483c876534d9b0a43b29a3c3b91a8b08342bb4d3d8f9a4b1a696cd3d1a5a1a5c6a253458bea39729a1c1a70185375e02d8dd6a683131c264899ea6770e6471e53398cca16fa386c70d059d4cde0f8825082df02e40b7533581f6048a999c5f510854cbe32a865915f54cb626384c9164505ae144816a9977032465d4bcb83322f2a2d9c0d30b654be602092f8a54711bc9515297819e4a5a8a1c59d2285498e06a92628aff196c2bf477f86f61dfa734c05d1cd1344e1498d1283b703a40ed52c381064b0a947c5e3251d495607a9254a48b00ec9225185833e4612899c651226531860668c609be303e46f84d5f8072357a3e0c28f0f811ee601887b88827115c2095293835e4a4a995c1af02e5495e01c9256a64f03941564db98b3636e2992c32f22cd4c8e0d88348a643038404f4cd38356334a139c0e104e508fe02d823e9a73039469c47a9818e1ea2898c009226148e603e867d010248e26cac5df1b294b260d792c8a6331a847a05155808a4552989c2f31e194c360d787348eb7173c3ad530980fa01fc18353078b5e19d2980c2bd05c94be62588114a5ef009c00d8214a5eb009c0b9831a83b70da40ed4d799af219c2979c5470bbe15ca715ce2b0bad4bb609d9200a5d718847198672a5d3477c03152e581c2028a96cc25508f14b4e23785d10c194b4623a9281836214528bdc1e522f542d60298122934b13c44d24f09a16a42f42e2908c934b13fc27e89a49d773c248074ca9a5023aec7f94c4b91de13d44474c498b5231222d1c5a90b4616b46544c47988e312c2f68c4c988f17d42f78c46949f168452752cf81ca0aba966cb1f185604444cc52cb949a31262d68a88948b0e6c1cc8a449887166c2d485a71891310662185a118814a6e018929aa593040c8c352c381b644b2960d1e3025d4afe022840122a94ae60f082930439352606d8d48842707ac10952b5835e0492958c0cd08b6184a956c64b070a4aae2a8802c88270dec2158412a54f0d2c1a4831d228d4a962c29190a54717449b652a183e2092a94dc0c71c1e018294bc19b0276338c422439f80860f6c2ae839ea52711b428a490992122474101890a9c1b00cc706528f848a09ea946d179045547e603e80f9033647e2945c1d7225e07528a1c6570a76450c3375263830e498a361c6d50e32082234cc6c30d3146c60f091b0a513041c6d052878d7a19ca93fc19524fd39ae982872f1cd54a0e1688dd2a503061c0bd8f02a4ff03546f9527b84ca0ab293bc19524dd49c60ca926d81e649ba934c1a324dd499e6d083bea4c7096c048526185420d52912c287244949760d09200a4b303cc50a5257830e0324049525580720604089525382261bb438243cd80820f32928c0390192327a927c64509794926719861ca48f0b4c3d6524584b60252920c50919e31e3c37e436b86d633c291ec1e1043915fe2fa857ea46b17d41978e5ca46319bc8b982caa45f0344143922d8f3637cc362800500c101e60f28078a457080c16787450acd489e1469248a44b06849a452238fba4b1a910cb550245487609e8195038d486e92d915ca43309647584dd59baa1b7290bc4070dc543be87792bca4270f5c2e0520f8f9645c48ae520b8a8a15ca903c5c10b7e15142bb47d780fa1f5a900c293269147fe8b882ce993f061c64f51fda3ce04a28fac6550d3147ce16982931bad47be1949174a3db066c8fa51eb8406159a64fc093193e044a8f4c39f23cb1dc436351dd8e8a0b228ebc7710739474e75f813d1d25211e42382249b0f19fc6c351cb8bea1a628e2c32f22ce470e1a891bf8ed61f928dec0f31be546e600e8228866f065c19b51b7a3be)))) (q (q (ReplayFast.packedGroup 6 0x4aeaa30c11122b938ce719866ea8bf0ad4315545da2e20ad424c862a9beb37d4032545b85760c9c16a5459a80207f4119827a9afb0c7c6be5457a49e15da6bfc5e31afd4eae2c9822a84d3078413492b8a4c700e49315271826a49c24d9d3ab13654d1e2f49346a6e717449b94d9b8bca366a961c1b125854a3e18f928ea48b032c9224d5f8192357a60ec5e718394ffe33186a127fd515633e817518ce005250ac139142948fe14b923ea5eb0b0c97a51f380ba47ca90fc05b243d45960c991649aaf065c6ab4c9f8072327a983c65f260d514e1ee803700c5514639186cb00c2001c10f51ed80fa47b29acd3592579513e15380c2a89b011c038544b82224af2a24c055077d49f6075927c9b0b3614337536b856a3e3608590f89b8f371c93f4c7da6d630b42698c7c9d7f3e3475f81371f99511e0258074a88b3a7c807900124023ebaa21c32923855106041808908a150fe61f90dea87b364c3248d98902f205c382543b8a920eac2b8416b819605aa8fbd1f7002950e6323863905cd50de2818532918f0ca44634b8783620d1a481c903170d30762a5820b0ae507e60fc825097532ea460e43898cd20e229d6d05f1e6a09648464b27a75a2cb42798b2690331b7c40c86a8a86b0ad48e8535b8756128425e50898cca4d6a841c085010e451a790d0831e42411a5e9c08917a5413682690891e56096482b504da09a095412d8f24a09b3c5c12b904ca85b0cbc1948aa2a3a30ca41824dd58dbe00546ea86c8a193151c8645099a1323cbc12d905aa19315cc86480570ae120668e8881904ae1b72630c03d18c135ce0138d7297a70e040164bc1a85a2f042668bd2a85b1324a164425884a15241c085769bab19f48e78dd4a867171411d4b6da6de00521c6c38d083d240e48184d316d91d0e3a182c8a86308ac627542fa00e0d3c7f953a988e20f526d2c65d1b492ea65f88327175149fe1948352a3eb0c0444f4b7981f249fa5b8c08108be4ea25b6cb6d16e213245bc51ab8cce30fc32544d5a3ea13525a5c32916952ee607981951be5290e5128a35064e290a50bcbb92356285aa16c4d3177948be05c8346a1bf19a49ad50c98a8e176c98e8572987f0afc61f4ab580a22ad2653cacf15d6131c56e4c7fa1c6432434b90de987f0b04016449188ce12425dcc32f0666289a5b3cb6711ca135c6144b6789a2132447346998caa1a62475c05d245d13565dc833316cd132e26588eb09aa31fa5cdc669094e0b043254b59987e2d645cd4c4f8cd20ba25c3cb87171930fe6278c8d098e329a5acc4cd099230fa34dd37516b21a6aa15c32711b92ebe163838496bf2ebc1998b5ea3eb0cbc5acc32916b1433607e80ff0c9520ae41592c688fb11f41ca84c7219934f669e91f4a853144c29854278bc619f489753b3893e4ecaa12c655095950862d39420a84717bca10c32f21e912b62568e38a83f19942cb4b2b965613cc5a0541d84b64a6aa0dc0b90691506629e85c6a82f140c99253cd84064f32a0ac6670b2d504e1978350a24717bc71a9122a823080c4f553998a064e621c5c64b0716160c684540fa37e1a6a8bbc65f0d4245da243c48d090e030a2b2c3a709710b3610182cd0ac94f269e48560a5571994325854f8a9e4aaaa06c3a70979502e2d38d3d24911f7632a87dca8130a2406c91b4a3bb47742b254078bde1722977d2ef090930f62d38c3ca80b03642164e6b850a39aa6c7c6591b1d32462a18c90994b17bc652537b85664deaa01c20313f1500629e85c8a7ff0bc433b53fda7461d143ff450d8a1a18826e3cdc705954b761c88b54985f4b74262475b8cfe1d6a26ac4d5185d4fee35f8768a31710148c553f9854228ea9fbc5ef27b94fd62028391089519ee179867aa7e717bc9ba53f1a5424fbe16f8312a7db0a8430f4ca58bda32922c0c7d10f2216029f5c5450ae94fa61768d98a65b007401583be8c07193c3014c3d85421af2265c4cb11d530c626484cd09a2239a267c65d0d35132e26584cf18792e6e64084d318612e1e5cd84c716f12d0e2f790f4965f0acc32c82d496472cbc5918b43098e2cd2597cb2f265a134c58c4b2f963a13345974903970e13345b848eb920623ac26388f69ed3020c04480b7017e3da286cd0d92076148c86f53e7858a0c4a9f2c6550cb2195c5d250c58b5a2802819c085010e0c5a817d02f218a14a4819502f8a42147c81753e3a062430c29190c6858b0b0c162802ca70b4e14228475b86261d6c32553e18226476c0e153df8caa43e2924c5ef23e9397666184969b93492489145438a8617f46e48e5ca2db16bc33c4499893218a48b651c3a3861a6a9eece35258d4f6e2fa85a10c3916c62f285b0a2db45b425e53d98cfe00b416192aca603370419e9300a7af080c2d393cd8caa4f329eac3b509714f4e1c08424a7a3195432c8ba6a79f0ed45aa53cda58e4f2e87e87cb0c4e1d029e4c62523b94f1e27d84ef13854ed633f93b4a78b080c4f753c3821606dc9b253c18cce154432553bf840627da64ad3bf192a13d44e453bf89de13ec4e253bd8496451a59cd3bb129a13d459c53bb89de13ec4a553b9840627b29dbc4ef12314ed615e9132a76712e41c88e38a76301541e04c63820e4572292c525135a13e44e445258a0213ec631451d81aa46c228cc32f0a3a149428c8353237e459a28ec32f21da) (q (ReplayFast.packedGroup 6 0x145c29b8cb71a96368c3908d889a97039c3f481331a9605e48aa807319e600bc0648187237e353a65bc6870a6e145c3f494a70c9e193401f8cb71a9645542e081331a1e03240c391bf1ac9352e3f48133294e0f5c20084db0f2a479c9388d64996f193c3268da3080217023f4d4cf0272050c6a594cf295e134426b87e9196e038c03b8a6929564522534c65114d153361e785b8996f533c0a28139196d52bea6694aea99f194425788a4893b09146e0401786fa127400b51498d0e452406154cd8c9a1344087810d12a5532e72780572961532614a82871c39531e0f0949ea98b1b4c92b4c29985204444cb54c3888e35c2a60c3ef07ea393aa5fc6d3012552f60d0926ca977034ca2954b98d0e52de0e694b58a2614ca6c2c6591b092e0ea558b82a967012c55954b18c9e194455954ab8c5a18cc0d584c4a29314448a449058c9e52ac26885a70b422412a57c64d0ca22cd447b810b137152b64dc810f12a51fa632887e8a957193c32885a10b4e320aa53d4ab294e193c32694ad022236f2a56c64f0b4e2472500ca010222244aa55c64d294e28440888922a953193c32687d8a94f193c326865114d6169c53854a58cce0baaa0fd41f290b0f3c2e0547f8bc651be2a685d68eb70c44986875aa7370c9c873835104664e6a3b0c2990ec150fe866802ca7c3080c56c53bf84820c625ecc01d17b14bfe0fe90fca55b179c2b9527da87e00b293bc4751ca5486615b82caa3d31a14341827b1ba92b0e56293451585071629181c4a3a74bfc68051bf81e606549f0517d96da0e0400a5109893e364a7fac6551c713fbe6d08feb80aa12e277dc33305760c0a6f6c10126552a3677d8a8d1bd93c2e28092449e0f17942bc4dab887a01346d54eff810e49f277dc1871bd9088e14982229d3b00dc1bd843323d23a5274dc259086627a274ac0c700c935a68df911699df14bc075853299d733bc6b4818719d533be0c0817b19dd3a46748818102f63c2a748ceff030e3fba747c01f00e538ce7738f5f02fa3daa6f6cf0702f63bea546c1811fd51f663ec8a8c9ac3061c0c08ff4951b2a242cd8a8c950f2a249df8a108ff338cc31047d98b4e168454346c38076096c36192448f6b44240614125806a018a004d4851b4200240da8d610266062c1a685170ca21f64129912f0bce04943da87f88e771c5439d4125819200ec04886d10dae1c9c38a81c5032202bc0cb8193032a3a2c07d812505fa37b474781471f8e0c3c7e84e8f9d2a397c7474e8da3a6051c09d8fcc8fb306d435285371a4600240c59485069a145c4498e8d0fb21fe2746cda1001204cc02a8d730235224e449814702763f22449c8931d211fe63fc814728dd1f66064829f0fb21b5c05787150389224e09e8eb68ff33ab409e8e8c8e2308bc11582e122f10e2e013811a86cb00941e0427d806202420e4c4f312690026328827d0012529c1bf81b50d4a368429b853308ce44fc88680550192062c1a6851703921c443698031012610a41e08545219a046c328827d0012529c1bf81b50d4a368429b853308ce44fc25b910d00aa03240c5834d0a2e072438886d30062024c21483c10a8a433404894a9294a5214045807b02ba0d943fc8893071600b2449d47f03de41323fcc65100120dfc21483c100b20d340e487130f2e1c3c28184a907d613741c5802d28fe32d43fc84f3138d1fe669e9223032e0a5c279879b0be2270a1c5c4f3101d09f60c587f90d4a06d46d085330a6e529c289910d06fe119c89f94a9069a145c0c580c903921c4436987130f2e48cc25b94850ca212a4a55827d09ba3a6c078811701fa49dc358864b0716151474c85ab11253a6e0da837f08ce44fc02a80c9005a3a740ca8e9a9d3b0dfc02a802d221a119c89f86b1255a51fc0f7917d1d1a05741b292189d3749bc00280f901221a9ca3f81ef1d3a096474d427d9d2e3a7c0ca827ca957015407d93d9230d52a60c58913294f06d435283ef0a6d529635281b5220214daa51d0cd023552860f78d6ca93f0a1c10f521980760a7c90c8090a93b39c4124549b88da3862a4cc1f10b0e08aa97fd2ff05493a2e7458e9f02763ebaa4bc28910d952562a2910ca92720340164cd9a2f251121b2c36519b11a9e96b86a699b31a4c2228cd8a9231b2c3be84daa91f00c40314e8b828e04f4745548d81720304249548b8d4a14da182c2bb0609522603f807d1df1521e0f1825508592ebe0158029175d4b160ca92c5025152160da86a528e3464c29b54598eee1b6aa04c049042a083c2f3857097cf035c5f353e3a05e4f8a9e5c1f104514f26076840e9aab177ca3842d980b6017416c4ad995b2188c9e44ad9a79619ba459c6490c7a1312458cad9116613244584ad989ae134456c47db8bea16844214799834a11646aa42ff88b20694a0441e785fe079c3ed93048ec314f43b0879928b215828e5d1cb0b8d520e02b8bd2a2cf1a8433a4fad8cba3eb48b346ad834e021407586aca9030dec02186b2a3e306a48f8547f89861304738416980b205a2a3ec58b19fd51ee215839ea8f3068c93646eb80661baa6b1d2571ac608faa3bc5d10c1d51d60708463087a027ca39c01f083d51c62a385d6a8c7518c3b2546f82763efaa36c0d100c951ae3658062a8d315346bf5161a2c24af2a33d1bf24fd519619392ba8843174421054638ea2) (ReplayFast.packedGroup 6 0x50a4097921d1dbe0b441a6941aaa1f339c672845911c23ba2682c07f027606541468d050f9e480416884591dba3b7c774950d86b64c8a88fc13b1d9d2aee142825523a62aec9824c1783463b3a37fd26b21ed174e76e93111da905be18792c908e206c46fd8ce719ca05bc771911f0986461c2e986fe82df305c18792c908e206c46fd8ce719ca3b9c062805b08ae02042ff8715061e021c09e8529038e0d3472f816f1ba6006c01494d78a9a46aa60bd3a90052397a391c0e707ee1194391950d0af615f48828c171dd51c8e391913b025e49bc1698e011dbe0214a6b550da34a05e476a52678096499aa85c011043d376e1fc858b1bb60f52a84c0e50185526676882fd230d50a603f828f24851c7610e871d00d137be1c28deea793186c775485790ae071a993c285050e0a2c76c8ed729323bb26a3c35b1db919ee00e81f103d209e4072806f1db2351c9e48ee71dca3b740aa8ed31d9e14a402d8195259e3b4c06b8eeb02660d3433d81c70e1e0d6c76980d700fe3b7c14787d90b261e6c4f7c45b1dd91c5e01181e91daa27bc0f8801d00e60fe477581f507e615d4a7080c31dc2010c1fb8ed903be4c9c12982090e2e1c9ca1481a9034e3b7c3e08ed0a8533b947738ed30a5250a453f532783d207c400e8ed513de01cc1fc8eeb03ea0fcc2ba94e1264e541e76c8ed51db609e412a89f093df07c40fe80e301ce039476d827903e23b6412a8ee71dca3b4c2948ce719ca238429889eeaa0b02ec03955038c323b92a80c40100ed53fe30d8edaa9fb034c032542d9dba038c88e542b8c2a3bb29bec0772693055476e51b9a37201ca998d19b1da949ae16f8edca1f70fcc780407980fe01e27deced91ba63b427dac1951d9d34562be8d1526f93a8676980ef032e332c76f4d158006003c68a4e139d9e38b49a44c7b869e3b7a618c6191dd9305e00f8c0896cf1f7c9988e1291e30fc495244cb89962d9c61884d909a623c25f4cc13176b13d44c744d789a2135c63d4a8d951a43ea5b1cba1182e0c9c5f44b5396a62d8c1998bb496a70cbc1948b52957b2af45528ab106662b1255ed42d155e0c9c55e48e18982130c8bc48d3918a50ac47048c5918a234a5d4d02d1d4204fc7da44d589aa2ea2779c0cf24d50c6618f83189ddf3bbc12c82551de53bbe77782571f793016602898d02222c4aa7dc8a111f153e661f8d989f3b53e47ce84331dc953e621c842b1dc50cc63278330a9ef1bd492587c09eb7031c7ad54f5809a048a500c651140153ce02a8122a6fb0a549be4d298c9a0bec6944a4783b639b2500ca01148d53c617d8d98a9df11843e754eb887a4e4a9b0c64d05ee38ba51ec05129610c6618c81ad062523260e68530918f073429948c5918e2322450d361118a25520decec3126d06e60dc81bc837f07f494741b9914206fc0dc8910914328f40db891a837b22a445081bd11055136073944c985715746154b4b865e2d2a9c6cb8f17b60c9c60349e593fe279451f4ff182fa32ea564cac909fe24ba7aec0e51e03012c0394ef9893e4e32719c3ef0ae121e6a68887890c71794a75440d846a02240418087010a023c7918ef9081a059c4314ca9995238ca274c089010602142748f5d1fe2061c7804f5d8112020c04284e91eb953b61d887b2a9d70ed4a204d699ad24c92a74c3b116a9539e18e9082a9cb178c6624dc7856a371aa71c2af1ec53a0632785e7225d39fe15e90829cfb39fca718e7d04aa3a02a71c25704b23aa2a70ced50aba3b82758c0bd0a293a9e0be81c2862f0c7418b4e7f9cfe3a9c12d8eb0877317941dc54df8f3e342422754dd8bca15c2a6dc11702b5493e1da924f1b354d3e8938e390f5618949a7498b931e4d144c554d9863e09948a394d7835a030aa6ac5ef0b4e195433691230ec21f424e4c9b909ee2722a69cbdd09ea13c44b84bdd92e613fc5e8497592ea2f7427d897292eb13d42778974a9a3021c0448cb49a8b179c1dd8d44a997091418f928f294f0a0406f809ea8c7152c1058d9aa81f0ca4a07927e82130ae408482caa6cf0ca4a31927ea4271a1c29b4a69a6161ea2413c3dd29951fa60d48d9883b71fa4a53810726ce076c0ad874187f238ba0edc82714d2484ca5581da8ac71e943a086270ac5484e90993670c9e1934a6654cf86ba4c8aa57c0d301a23842909ca690fd205549098133294e193466e8d651c3600cc07980d1295d4d9e53487e9294e4d040aa8d4f19ba00cca5387e914d219344139341242604cc6b280f326ce399406994af80c61b148f394bd025a3904168835d05ed4d9e3168633098a11c49b35213904e29a43f494a70c5a18cc1eb84c508e24d040aa921319ba0f9c9b38e64a78b03cc09653418c9e19342e08e2ea427193c3269212904f1fa453481cd039e18b431984c508e212bc32888270185496e32c925b274545269e28a7e9b13189c1644a698fd2041c5348156996f193c32685b8993f0fd42e04b2386e60bda534d4a70d0e29a42588c291c9e464c29b83f3164530a61fc8d4e964719343288b2302224d044e484cd185129a6a53864f0c9a29a46d183f90b8129a665b8a690a521fa409994a70c5a18cc2628d8922aa353c6878e651aca0324073849101e610a464f4d8987f20fdc7324d4f8c9e19342e04d4b8c9e012410a81eb04221a3c34691550e4a09fa65bd4a70d0e))) (q (ReplayFast.packedGroup 6 0x227e2148c688e2f0e1c0548ed7051a4a8c76c4415839a3b940548ed700ba06447718f9d06f612143c487870f0a1dcc91d879b28f6105414682871daa170c76c8edb03d60984125421ba6923b4c0e68ee501523b5c06080b907aa1e7c00f837f1dc6113403880811c6e04cc76791f31dbe06b40d88ed11dd213b461041b38e2e02a476b829304363b7c68a8d3f03651c5e2bd80c11dce38b46898ee119fe3bac38b8003113d344e01b889e90c301fc0408ed925a63b8a1fdc6fd0f061e3424284fd09b507361fd81cd07ee39ea1fdc1cd1cf602e4039801f003605e41fd8eeb2326538477080bd291a0ee452683df1dcd0fee0e68e7b26923b4c0548ed719ce33942ff8edb050e03541fd45ff8802030405c82ad1a06125c213948c87f7073473d840101720fec211c13300ed0fee0e68e7b080202a476b84231dd2344c2ff807d001a3b440d68ecf1dbe0fec169886088473b3c0d78ed103623b7c0548ed705a6108c430d1e31dbe02a476b81cd1cf61c8495c8ed48bff02a476b805d032217fc89d8ecf039a39ec9a48ed301523b5c1fd8e01035a47cc76f43fb832249ba0e6c8611dbe06a40d68ed31d9e38040e68237a2761eba0e6c1cd1dd6218476f81b11dd2345476781ad1c0206a476980cf07f6344c768807d01523b5c02e81910d96340476a82370bfd344e230845d1dda344c771423781523b5c1468287046d0fee1eb83fb1dc200dc974926890c321847674d13870e4a92430ce2d01523b5c1698191025e1bec8e380a91dae0b4c0c89201257208c40688ed5046f3b6476d82611a4507360548ed710c2033c76981a703523b3c7688edf05a638b40e68d130df644ec00391c70d9608dc2bd82229a7f477c03448619c5a218268ac1a917a7447c76948619a2a3b8c04088611dce1c5e0548ed717a63ba41f580690d8a49cc8f38e690e2e3b7a68ac0a91dae21840c891f507ae0fbc77080371a2a3bb444f828d1db217441e78d3e913f38b40548ed700ba064490a807d1da206b444f4d15852a34528fac38701523b5c2cc80c10f3e44fc2bd91f51dc200dc1f180650d8a47ec9138ed9246e319a91fce7104a148de2a685d10b2d47d606080b92239218606080b901562f4c774845d1dc621841eb83e31dc2447621d849290c302ac43086c51c8738b40344bd381523b5c0c881b103563b3c5e98ede913f384c76f4861a3ce227c4308ede97a74bb4769489f835206b47698ecf1c021eba430c0ab016602a476b81911c251f3e06a80d10ebf3b4c9a48e7a8e2f06440d68bd31d9d15d60688d00846f018403380d307c63b948868ee0839b069c767875f1da106ce0d481ad1da606cc76740a99d9e02a477682371cf621847168575039908de44f8eeb0f9e02a477680c10e2e08da660d26b1dbd227e06087171835218676781911cf638b40e680cf1dce398c89d86cb00d201841f580351dd6463c76a40a981524eaa33dcecf06834d243068ed2815302e400e80a910c201ba054c3411cf63b3c0da813b02ae02a21a0c1e903e23b640f980b91da6069c0d48ed106363b7c76e8301223a3b6476a8edb04f209544f141cd9da606a476f81ab1dd2069c76881cd04524eac1688eed0ebe118414b86fb06820dd4068867a839b3b4c0d48edf034e3b440f981f11db20c6c180889f039a25d25e9ce0124dd21863e793490182339c672815905ba0b8438b8d172756376c7768eeb046f08dc9be47cf8452030438b460d827a3b9a054ce7b032207a476a803501523b7c0d481ad1da63b3c70080cf10c102a60f88ed903e60c940548ed3034e3b4418d91f4815307c476c83251cf607a476a8035019e018436686b925b23b6c3068eeb01523b3a33dd23f1db515d616880b904524f2c11781e91db23b5403f82910f9e19ec2ba8e7a8f9f0b44114822f01821c5c054858b1dd5183606080b90b0e0ab4157860d1d6a0c8466040a981523bb43e782d10b2608ba3e7ce7b019e06443e78ed5006a506c03047cf81522f4c77641b3908a3b42054d37d1cf6033c0d98ed1035e02a477484611c860b448cd8ed50f9e39e69e5807f1db1390e76f8ee9019e064491b8375247d2f4e2c987bc9483098415641b3836a057c0d98ce719ca238407c80a91cf60d0422d845f1dca3b8c72183870322203473d8ce719ca466c1688e791dc2015c8868bd3187e163c86f434181f201f40c88a408153030405c8e7b01520a4414b828b1db23b7c76d81f1224a06b47698ecf1da204ec1a08e439daa00d443882d104510d068cd83411c8553be40680c299eb034c0b4467b835206c476994ef1dd115d60f881e90aa200749a4806f00e6162c1f98eeb0aea53840ac867b19ea541a682c2911dda0a1476d85931a0950ae9e58ed8846f08ac76e82371dca3bac2c9942a846f039411b83f700ed08de0728236aa27115c1bd8414a85b1854772537d8c2e3b6a9a4d37d1dd6038ca168edb269201dc1fb95118c363b9264bcc97025d4df61fc80e326f9211e0d0805b05a6003c9219229250a0044112400f801a003c423550f83ca0b4c11291e30fbd487688f81c69a0b039473d80e91da603b477280c51a0a3b5c90e950f0455506e8ef933ca43b03140728e7b01da3b940748ed31a0a3b5c11580c501ca39ec0768ee501d23b4c015813b032a016405d83d507ae3b9c09285290d8a1b2c93991e70e2a) (q (ReplayFast.packedGroup 6 0x1b14734806886833b3c003867b1dae3b741698edf05a202a41a08edb06b60d221a0cecf000e3b741698edf068639ec098857b020a03c43e7834106ba3b4c09d8b4928a10d0609885890b1a1644767800705a63b7c16880290036008401380a919ce33941a045899d9e001c1698edf1dda185c77581310b12160c00382d10052006c01080270152339c672935d069519ee00382d10e110d0e09883cf0cf600a400d816f00e602ec89f84a709890d069ae834282633b3c078802902620f541a08ee507ee39ec7168717016202ac93791df1f391c5e1a08ee502620084054871725aa3b6a38bc02902620f541a08ee507ee39ec76780a90f9e2f340ca8ed31c4e53ba1a0c1311d9e00844188ee9068206540d08ed31dbe396476d86190e2d0d060148131068239ec716821b07aa0f5c76780f110b50d0601481311dce0f541eb8ecf01e24d241fc83f306823b4c7758ee1032a14a430a926f1dda1bf442387831db62f2c4304831843611dc014813107aa129c767810501e2140c0d18459179a39ec9a483f906823b4c7758ee7098a14c46f985210cc220c42d0887e979b00a409883d507ae3b3c08280f11c5a49bc6f9913b000651aa4f7c30f1db104c6767810501e21154238846b08ca3ba47718ee50346020410d8df3001f3b3c1a08e2d1cf5001e767810501e2001c22a847108d611947748ee31dca068c040821b2451001e00d8131000e3b94007937f1cf5003e0078edb0f9e00a409883d50af604147738e2d1f6a44ec36594511dae162c5e68eea801f001c772802101522e4a003c02902620f542bd8ecf020a086c0078ee91dce47cc73d89ef1f6a38b41f38edb0df644ec75091c70d963b5c0318007044947ce9a4816f027a3b4a4f7cee71f6a44ec71683e70d9648da007c21b005204c41ea857b094e3b3c08280f119ce33940d18459245201f40078ed11dae0404660413187ae04c489d86cb13de39ec8f98ed71d423b6c71692378f9e01a28fad47d1dd53e761fa83ef1c5a3bac9a58ee09d43009c0548ea11f3947ce4f78e7b026244ec36586fb238e0f5c08291f523e63b6c0558f9c93df04c437e878307ae4d241fb83f31da63b947708ee70a5221845e58edb1f3a211c4f751f387ae04148f98064a3eb51b48f9c007043904c67678131032a3b4c9a48e7b1f6b3b3c0788e2d025904c676780f102613e76767810501e200a401080a919ce33940618b932a1203140748ee51cf63b4c09d81950252487c89d807d00061b2c76880630202040c1eb83e9226e3baa750cd3f27563bb2747c593045a0b443ef4e6987ae44dc77583eb1dcd33062c785950c951c260138228820b04140138229020a1c24776829719811c26082802727550c6e38492a10635041676b828d1db20a4c76f8e69061e00a4010801b058a0412734ced7050e3b6c05480211cd20a4c76f80c3051a3b6414a8eed004e339c67282510492173c1538b9b068539a676b82951c6f11cc776489f80b2147c22c821b0f361e143df889f10c1311e6738ce511c23ba40fa8ee71dda07c476c829100fe116c10d802b003a311c1ea947d07f23b8473d80591d9e38b40d191b328a5311e77680bb08d60f2c2ee8c4700e639ea623c3e7188d34fe22d845f1dca4cfc7714d15834249cc02d821b28523b64362800d0f360a4c76b8c978b263ad263dc1a102763024a0d821b0366018a604c1a100b6086c0018005006a04a476a92330f7a164c776845b052e490a5e5c3d70a52086c5e58ee908b2344a5e5d3c918620f5c29481b5043611dc239829907f2161467f8e7b01de3b840a394530d961b3c38a878310c202247508ccb18f6071a430c21b08ee3b8c7ce84570909211e23980a9101a54223afc0cf028e018a391c29128651c5e65c8eec8c1b3bac20ac6171dd90de605494ee82df05bc00f83791dd630241cfc01f1a723b6c99393491da603541c38ee301020dfc7708ee5089a3e7422b8ee70a520f64242886f0f0a3ed43cd437982de0e1c771837f1dc20de420a8ee51f3a115c77283db04364d247698ee70a5212143c48773073e3b5439294fe882b05bc0738e8e82df11c49d4816f1dae164c2c58eed06bf3bac30a84151dc9088e07380c282df0d7c3068ee508e24d2476980a9101a05bc14395091db505be9d4857b1d9e06541118edf043601e48f68ed902de3b421afc60d1dca4d247698ecf032a13049d4857b0152339c67280b308b6115c7768ee3254a347404482231dbe332c64b82d126460d2c76e835f058a1e8c03582f884470b4c96082228c1b11c420ac0a901ce53ba0e6d3491da63b3c0ca87228153105473d80a907ae073477280b91dce3c041ec8ee0882b02a40e68ee503670f9c77340a99dce02a476b81cd1dca06cc22c8ee903623b7c76782d303563b4c0d78e01043614a409e875f258906ce0e68ee50436064420a8ed303663b7c0d681b11d9e380477485230c1a3b9c5e5926f0dfa1e3427f84da83670734772821b03661c5c767475f81720d341a782af1db51c5e0548ed7039a3b9410d8293108d10560e68ee5043602a476b81912692069c0d48e7b1d9e3b447008edf00fa0a4c1698e2d243d086e06980d70ebd06ce2bd81cd1dca02a476b81b31cf64d24769821b07f20fcc7758ee11dce15f42948eed10c2073477280a91dae01740c884150e2e1e6c3c28d13890a) (ReplayFast.packedGroup 6 0x2ac09d8ee91dae3b74a8692011dbd003600182d1001a3b5c0588ecf00f203140b78e7b1c5a4782006c2d101623b3c03c80c502de39ec0068ed50156389c769813b236e3402055c45908b63ba47768593020900368c78eeb03d208ac0068edb0b261052007ceed01563ba2006c0a91a7e164c776400380063b5c0068ecf02de39ec007813302763b7476982df16ad003e0e6800d00063b5c00782e31d9e068c7748ce719ca04142608cc0801f01e40e681b30d8a1c9c767819b1da200340018ed7015a003c76d80c502de39ec00380a91cbe3b642e9821b83c62aea0e6c00d00063b5c0568ecf00f203140b78e7b00b248540028035243e3b54168919a815b001c03f807d1db2004672f8ed0800705bc73d8e2d001a3b3c03c80c502de39ec056834d00061b2c0e687151da6065477984fb038d000e03c80c502de39ec03081b3000600420e6c35d1db902b60068ecf015202b4008819b03463b4477481b30d8a47ec99182d1068e08c44f741b380f23b3c0ca8ed31c4e03140b78e7b036601a2008c0111db63b3c0b788eb1cf502b67678079018a05bc73d807f00fa02b476c8ed125064782008c00d1d9e01e4062816f1cf603a4769819523c23b74168835b001e01fc03e8fbc801f3b3c03c80e91da60654062816f1cf60164916400d80f203140b78e7b00b23b3c76f81a1001e490c9429233001a3b5c16981cd00224562006c00d02de39ec10d80352661086e7678edf034205bc73d805900f20314007879b0d8a04a47709215223e3b4c1578e26825305bc73d803702510736169821c825301e4062816f1cf60d7c0308e2717a5003e0068ecf1dbe003c76b82d3103d003e73c800d9d9e3b7c0d08079018a05bc73d800705a2003c76b821b00fe02040068ed91dc607c40e68ee129063b541708e271da604ec09442e1801a000c1688ecf055e1b148f39158855f05bc73d8079018a02ec1578064825304a48ef8d00839b086c006800305a23b3c0d08079018a05bc73d81cd1db603b40748ee51da60f7409d8e7500c5073610d807d1da201fc76c800d05a23b3c0d0807902de39ec00380a905c2389c769813b02521bec1ba81cc85c34f240f88c1a84370b4476781a100f203140b78e7b00b21e6c92186c524660b8410d835f1dc10b867678079018a05bc73d8059000e02a47728e2701da3b4c76d88452932355a10dcecf034205bc73d8079018a02ec05b800719ce339476e82dd05c2086c76a803502d20abe1f491f4843707a46f7400f9d9e3b7c0d08079018a05bc73d800f2401029e13082aa80f301e41bc8471182e3ba203cc0791db2021c05480c3014e0abc7728473186101e61578ee50682029c10d8ed7050e05bc73d87cf00b201fc03c92430af649cc1af8ee106fe108c8c88c30884705bc73d80a707ae19ea1afc03707ba53f21a0c35f06823b921afc35f1dd2029c10d8ed7050e1f3c0b78e7b0b223b7c22d84571dda3b8c0448cca868302a42118eed08be0d02211c35f1dd2029c10d8ed7050e1f3c0b78e7b0b223b7c4068cca86bf02a422c845d1dca0d068cb8ee28437086c77282af81521194a77421b814e0a6410d94ff1dd5086e2c587170b1602a42399144814f05bc73d8edb06823bac1578ee5014e3b5c2c58708814f0abc772821b1db6029c05484231bf60d7c22a847108d611cc76a8ee91dc63bb404091a5052a471c2134423855e3b9410d8edb014e0d0477580a91db201fc1469227238e108c061845508e23ba4213d17f1d9d108e76c808910663b8c2c185850bba3bb42e2883486bf290476d42af9db60abc1a08eeb08ca0fd46728ce7055a124c2138496814f0abc0538ed706823bac0b78e7b00b202a42118ee504360d7c1f88ee1006e20c476c807f051a07944238ee908e2030c04280891da23b8c22b837b23f23b3a423c3f11dc23b9c1eb816f1cf6305c44f483181520f2c6fd471b83c200d4a7e82090e361b321afc3411dd615ec2dd80a90f3e0d7c2388e371dd217ac6ca8d471dbe1a5c2f68a9086bf0d7c06144238af63bac054846517260fd41afc02507a9029e2bd80a9228a05bc73d8709014d0d061a08eed101a02a45c9942c866f012c037416f82de3bac19b8eed108e3b6c1af80e72a210e7e024931c86bf0cdc776834188e60de219bc33708ca3b940b78830866f05bc1af41cd866e461a0b7c1cd02de3bb41fc839f254905be0b78edb039a540a0b7cd2f1dc203949a48ed3039a3b941fc84231dce14a41ec816f0a62292a0e6c59906823bb420080e7084601cc00f8ddb03991c2638484731dda1c5c418c6151dd51c5e6238c1a8e131c240549144820b339c6728104866f0bf419b4709845e03a476980ed1dca3b7416882df1d9e31ec76f467b8f9e49cc72145919d9e068470941cd839a3b5a2c4c5470aed0d061a085851dd50d0e1bf88f0868311a4308413187ea3bac40680a917264df2093c0ab1dd23b4c73d813b1dce055c29088a88157203405486f91da639ec0558eda8207164c30840ab8156040c76b410591c208aa081c593197102ae09d80ab016202cc3d6924705a23b7c991834d25a2145c90e8cb90e2a15eca2840a788ca3b92003c3431cf604c42bd800705a23b3c082802919ce339433d8ed705a63b7c76e8341014e068c0ca819b024e3ba47698ed108e20d7408081031ba63b640f2821f23f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f74271841a9e4f13d463c4d8b86a61d943b391710f9a362a785c4f1129126164c384f113093be634786850d161a446778533034e4a2a45dc4ff11752cd627f8b369187230ca56810d02162cd2461c8f7112e04444614ef38312060c9b34ef195fa4a7c57a4eef821653ea602c17f06a52c4e8f792fb28691a7658983290d3a4742589cc05257a2c4a770c68f0d0a3b82776c32706093bae194832712d129fe48e84fb14fd2a0e27d8a82950b249427d8a84940b29bc27f8920934f13fc48f49a3921613fc50244c79346269c26389909aef35dca1a4ee98d1e1a1466082ea9dcf118471b4cb9997245aa772c11111bd3b8e7718971021e2222771c1110216235a770ccc105d13b7e5fa8b4b18990a4e149828f20d50b6e16d83449dbb45848f74edb82f649fa3eec3290fb92d8e27f89d096a72d4c5b14ed98c7a18d43218649247d3b5e1828303169a478c9134ed5822e04640164e238326388a672c0eb19c93b4e0ca933c9da3194477c4ecf8cfe47a275fc0d100d105ae0ce816a9d4f10aca894c4781da311a750c6a5274d19e617886789d2b03948dc4e9381da0aa240cd20510313a36063948e9cf700c474a4e7988de51da73ac13928f1337e2ef8cde9cd301eca444e5f893e3fba72cc0e1298528560798a149cab07c497a45b3828e16ca6eac67f1ba9390e15f93c08a6b1a9429a4e37a48249b271ac0dd1ae12f861f78be09c5b037404f4e2780a645a2711c0c91d4d385e0a9944c9c2714dc344844a84fb095c13e446388c644721b1c1ad1bf50d661ac83629ba7174488c4d878d4214ba6c0c5e509160ebc2254d5786fe47526a3c5e906224e441624225852a089269fc22703f5345671a866e9a0b15146cd4cf78ed6504a673c5e91b0d33962348e5499b7127c5fb84b899734b8493f4cb3a2860e449cb87cb28ba1f22658cca102ce2772656d08f1e6e095c8514c7b8bde17d46564c4f996217b46594c4788d2125a621c71f0da63c2c14f4c4182aa01da618cc070222263a2a8c54d0aa2094260bc6110ba9302603f9278948329047778ef097ef443c2974bd39ece36e25e6d28d05d12f2e8108fc302763aba5d4c49f1b4212e45c9c05506fe0f025abd16305a916262ef8588807b00f41ce945901252d2610187a522e236242b04b2d8a72188c87f85d68297016c02c814a95770bc47a04a91832a070a526c14317cd292e0a18bba948b042c087898493df161c11740a788be029a1cac9ef072a2972520c08b1dde3eec12d8fc48773022c12b8f20872f009c015932d07720f0a1cac39713de0e5452649ef948a0e5a051c0dd014523c6352913891d717bca00439f84c20e7a46ac32706662fda462c55d00ce47941d048c182862f9c8ed8bba915303d4375489f88ba388a43fc87f248a095c7fc487f9ff60964801487183ca336c3e0486181fe4dda42dc51108ca14c23aac5c90eaa0c0a423c3c90cd2127c32883b307e60fc461f862f29b6313c8bc802c908b0134990483581f6069c0b9483381ba20c6026809e903f176c140846f231101e62d180788f9f012403a47278bc6091418f82808e2f406c831852120c119e633186788e130edc25e46ff836e042c9ac467b8d1652da306c2dd044e4c448be90df1bdd174e858908d060240322c8c65514f911fe95094a4884f13fc4ca44238052007c08d441b883626c40858b2c88370434087894a882f02249d04415a5be23021bcc08908da39321bac37504ae0964829843920a90dd61ba825b210a10e48434375a09210e482540ab81563cb478c82551e4d0d0675f83411ea205147494341827e04e474342e38cfa4a440ba42e18da21b143d4847f1d290abe7468ba8846f0acc7c6421d8bce15da10dc63b1b0107362f58d5483673bec94f823b082e05b20b7c5e328fe09ec2f591148263178c12285da8253038404e41278ca21a4a082c44127a502be07d8172815b2314469832f06662352055c0ab2116096482c40ab84b6095c82740a981ae33da053c37b1c2d01e66218c408023182c308846f0bb5003e06f927a801b106c003c5e11ab5000e00382d100223b5c767800300f2466c76a8d052855001e00680111dae000c7678079014e3b7c0038ed91a0a174a003c0a71dbe004476b8ecf02de39ec0078ed3027601e4062800703e2397c7688871005e00d476a8261041d029e03c80ed1dca004476b8ecf02de39ec0078ed30276000c05980af018a0a5c6048eed00c21b1468a91fc80233b74767816f1cf6003c769813b00f203140538ed5006a000c1498edf050e3b6c1ad828d1db2001c05482d110e20042054c15705e9029e00182931dbe0a1c76d835b051a029c76c400f80f203a4006cedb00060a2476f82851db20a2c77682870dfe3b5a001c079018a05bc73d8003001a003c713845901563ba476b85911dba533c76f400f800605bc056807901de003c7718ed31d9e39ec0548ed7020a1b148f391fb0252123c09881271dd904a63cf857b2a161eba007cecf02de117c22e800e820b3b4c0548ed71d9e05bc73d813b015a01e407780c500c204a40028ee1221a15ec11b9450815300349988ecf02de39ec09d80ad1db6003403c80c50152340436286cd0e4e1ae40828ed925b2086c76f4105815a3b6c00690e521ee162c30640ad801a000c0588ecf00f203140b78e7b01da03a47728ed308b2) (ReplayFast.packedGroup 6 0x1a3c34280b3901a4aaa056c31f06421a3c342868b04a604dc0568e5f1b422d5408d8423004e008407e80fb01663ebc1698e5905c23c0c0c58ff285a7016c5aa8e5f093e14bc29b90150a2614448908339068e394c06280e31e06403c8038e9f051206840188301202638642148cc32562406468e83d4816702b46d08e5f023603f45aa86850d160b4c170852f0a2202cc67f81638b063b42059c32104a602b46d082d30d16058c72f811b05c214bc288851306720c7c1a380270846008489080e31ca603f45aa849f0a2e1a4405986950ca635bc70c8cc307aa0c7c3428ed10aa251fa059c0c50d0a1a4420280b3252a332430885cf1da102ce0598f431e92186c79540b3882a02cc6a68779085e1ea436d8783090a0fa42fd90e28ef3430c14490a88ca7429c86b861921a1105637f865308ae105237fc19d03363f4220acfdd1d92436c0cd845f08291a5634786851a3a1842329c4151d923adc30d8ecc882b01f402c803124860c049198fdd218642a43ef832f23690b868838f5085a7368472f811b00422d5434786850d1614cc29b8513098644348668545090e355a0c2c41b11de044445e40ad863e02b42898321068e0c7c05685132376144408f8163026e0c8434786850d161a4412981850a6e4a2c06280e301ba03a475d86531ebe3d4c7d08e89000610540188f7905a61f7c8f382e08ca7142c194861302163b92309c4f5161d142e2858ee31171105634786851ebe3d4c7c08fa11d12000c0ce805b051200c41808f9f082a4ac43d48fa70daa48cc4708e8e882b10a421c8e191f310c062178612830b0c7c8dd811f220e32a4086c08301c2030a081cff31f5e404c8039019026a2dc2056c11f02c604dc18f83210d163be4297853307da03040d4810d030a01f40568fd11d76016c07c8b4d28ea09ac13a8e59227643048489061217e078ca4040ad86420c7c0b18ef90d1614bc29983ed018206a409b810d030a44ac459811f0d2202b4168866905d6040c18090e11f4606047a3947504d643542ea90950b8a1052180c6971f4e3f940c080f3278a3d2c37a947504d6482486b9097060246120c2c8b3202e403c34b80ad203219a408182ea821b1a2c29983ed035206d408f8185202e403c7af86950d2e042c086850b281e2c320c2c68b0a660fb445981a9032214bc08f8691030a059c20d8f951f460ca419983010d2e2d847be8fa70cd2325c17541858a163e547a9818501f22ec40b8832f102d142e085810d160106167d18f530d2e13b47d38f9f26e631a4633841d28ea3df424594df051e15ec2c9950f1ef1058e09b8517063e0c84342868b0ca6058c77c852f0a660fb40c881a9116644ac0c2810b1ea2047c5f48f5f1f2a3d4c7d194d3064e059c3ef8cf10a15061647f88dd02ce403c469913309e223e20b1c653026e0c7c190868b0a2646ec0c285370ef2058c37f874789ea23fa37fc1b70216304c0b38f5f023e127c25c85051d15058e3bc868b030a14dc18f85132376194c09b83211fe601f40b3816302c2304c47f810b1ed64af408f8747093e12e472f86c12202396408d8fb7029a40e478780fd018e1e8c37f87dd24520b44193888e8ef30c7c3bc8136911f0d1481847dd85120d1c81847a38d1e1a1422f903d1a3a44320c2c31f0a26194c09b83210d1e1a143458691251603740c2877989ea2f92309c4570c2506162898347237614440c286f989ea304a0c2c6f9023e3bbc00181851ebd1be60da849f0972397c6d0811b020e03f437c900f02ce362c65086611b5e3ed432546f99b42041c24f84b9056a0c9c27a8b990cd20baca3e87a31942164487c4653826e180e27a8b40826f0c7c190813712aa25044a1868f0d0a180c4a986611b5e194c08f849f1ece12e2329c94b1b423c2a301c68b0fb90fb667781d50a6504de09b851306420c7c1a3831f026e144c8dd85110a061a2c342868f0642180c447851707da14dc3bc849f0972397c6d08505020e046c0108653257a1cfc3a4917121e249943ea876522d61be44c686611b5e3ed486646f986524c94a1a927f1d824a5c7e8465392d61be48188ff30ca63eda37cc6f91d8204ec7e846f9869e1be44494779823e1de4a69811f130a0ca46bb8f95137205046d78ec112f3039ca804779a0623daca69832914890fb618f81370a26140c34586850d1e0c843018691036a14b494580e907da534c4c2927f06521d8c86190a521e2186434f43ed8a22127c25c8e5f1b42041c08d80fd093e06d4281868f0d0a1a2c261864b1f6a1e8c1f6896b12fa4d3434c85f512ae3ba44bc43ed856a371c9ef898c826f1a2c342868f06420c7c301888f0d223be42978cef0a6606d494581a91ea2047c4eb898508ee32e493f83291b8e26e43b38fd1021e36bc3bc81370b320fd41f6899293af25ac7718f531f2a3d7c329c32f16cd180e4e3897f056a3e7428884f11376127c25c8e5f1b42041c08d82cb01fa1d243ea86530c963ed43d189dd21da19cc87c89690cae275c1e78603134216ac4e84fb58b0633fa329c6530cc219c44ee4f9d8a5e13c44dd8f51893e443c25c488f9122222444c8f510cc236bc447849f16aa36847b3ce5f098a108c1f8811b08e203f489b4f519116225c3eeccb90fba3d060da94369e6f2244447c4f1111d26e64e284f1137135dea6986550ce21f2c8b892bd1aee)) (q (ReplayFast.packedGroup 6 0x13149d485130b5e160c0b18ba9219a046c55d8151058e14dc0118486882b19846d793191a2e0fd4684858b294a0bd2204c3f51c650b8618f94d285a70c8413bc98509fe13d45ff427189ea2d82059c98d09ea3042056c0ad0cf61a2c059852f0a6e1444136c1cf29dd098e6d094d282db2bcc4ab8111169d05ae5a884f512ad04be5cc810389ea25a205ac137179d02ce18f80ad0cf646ec059900b016a098c18f80ad0cf646ec1388e6901664014076826d0642094c0b582d1025e47c4081412f9f5e3c0c7fe803b03c604cc28b8ff310b60d1c0ca8cbb0192403c0978ca9051e1bd40a98dd724961b4c74f823b0f52030c2048089202505ae18f80ad0cf646ec05980b504e23c0c1368ffd007603b4099851706421a2c1298345201e040c2998ff30a22065c65d80c91952054c3da9444820702cc056831f0cf646ec05a8263200a403c14782711cd23c0c07681330642334c0a88155202e3d7c7d78d6b1d3e52f402d9197018e48cc0b59012816b0c7c056867b237602cc05a8faf0d160b4480381330a2e0c84347868504a6402c0b6810305a63a7c06891d31ffa09dc13382e11e0640140d0812f0dea1b4c3d4850104f90b86513915f13fd0b4e099815502a63fcc7af80d501e64b120b6c289050e403c16f900082070c7c056867b237602cc05a8faf05a21a2c129816d1d3e05540a985331fe650bc7af8d67201e3c0ca3a92c3020505b618f80ad0cf646ec05980b51f5e0b448038133064203440b6900f05be40043d68ff323c2334c0d1901682db0c7c056867b237602cc05a8faf00b60b440998321034250bc09781cf19a648cc80b8465232e37ec809900508ba50a205ac0ad063e19ec8dd80b3200e04cc28b8321068a403c144900b016a50bc0e78cd302a2055480b8d6b1ebe3ebc74f919724da016c0689013246602040b5c45d248502d61298289026602d47f9815102aa3d7c7d78e9f1c1a477ca5e40b5832e0432059c0b5015a1a2c05988c719de04cc28b8321232e340c85590a702d63f2205ac0ad0d1602cc463831f06420d1c05a416b833e0b8205ac0ad0d1602cc29981330a2e094c05a947504d609d40b5819d02da1054169909505c23f1a20ad0691f7e0b86276845d24822d32169c13303c61f043959273246615d45a68e9702aa3f320b6d09320ce3f640f194f7169905ae86390c1033e13b422e85090f3a48cc5a68fd0816b02b434580b3118e33bc0998517016a431c0cf8fd1169a465c37e90c10f1e13b422e8508816b02b434580b3118e14cc677813302da032c05a816b1f9a0a248f6845d216d05ae05a868b015a02cc4638cef232e42ca05ac0cb05120674056868b0166231c2998cef0266145c0a88155225611940b582d3016a465c7ec8ec724ba41fa169cfe11d964894840416b81960a240ce82991bf609e40f493ab1c120b4c05a8fa3212a06040b540b580fa13b422e80b523da016474b42d39fb231b48f6416d851204cc7a38f3302aa3bd474180d123da11742308f3f082e3d2a059c16d01663ccc056852d01661a2c170815c821b0354152873b038d02ce0b6852d00fa02cc056813305a6016420a810d1e1e3daca3a826b04ea09c4a7a8e592072409480e902901e240d40f180351bee15d2086c517015a05b416981330326033c0868ef5169a1bec919913b238e1c4c36581c70aa23cac1368d011e2d154618f83210aea0d3c78b8f3904ce4c441a28f251a1a3c7a086c5130a22043220ac05f020e055a09bceeb026e263a169c16d0a5a02b4099851705a6173c20a913b169a15422e7c0ad0a5a05b4099871324662d343458e9705c23bd220ac517015a14b40b682d3026610542a8cfb7032605ec0e180d51dea09c47e444158e5a041c0b6852d0a2602b409985170d16066c0ab841505c2057c18f832104a63c3c65481c301aa3cac1318f250f820d1c79c44158336041c0af81330a2e10547878ca903860354795826304da3c940f18f16882b041c0ab868b05c33524881915485a704cc1708b4d246644ec38982d3082a054c741826b04ea3acc0f18eac882b000c13582751efa078c7b942d385a60b840cd80f900b601f4099855102a63dac20a80d503851546741947504ea39647638ead29023b1220ac07d02be32a4a3a82751cb23e7c7b994811f310b4e1698153000609c47c042d39d0609c475b416d8a5a02cc05681330a2e094c169816d02fa064c7118cbb0e2600e40189233169a0b867a981531d2d05b629681331f6e2d3437a913b24121b4c8ec86cb02da054c75187a91d1a10a41eb82db206a10cc634903885b74534a79416d9f6e066c07c808b02be04cc6548f6b02da13c492a42d382660b4a059c0ad063e0c841298b550d16336c2968da1256a397c28b80b302a6402c5aa85171cbe36843458cdb0a5a02cc0a98e591e661a2c6d0815319b614b4099851705a73f345a692330e26388c816413786662562059ce590d1e1a1405981368317031c7f440b3822e127c261910d06fe02cc0ae811702660b6c1698ed522f239c40c542d38046021c16382dd0317062c77a8f391e4a21c478f418b8dfe062c74b8fb700623fc20c5cb4d24661c4c7119031204a21c4811413782ba396495a8117093e04cc7d78ff31e06065406484c3221a0dfc09b82db0316008c16382dd2889062e099868f0d0a336476a4137893e) (q (ReplayFast.packedGroup 6 0x4d9a26ecdc70b9d058e0378163025e058c05984dd14260aec4928a7d02ce51943a991570596512c0838da114e513760b1831f02db2f9427a897e82c74c64335806f016602b428b831f06421a3c342868b04a60d140b685030a5e33bc2998cdb02c606d4099867b02a2465c1a0832f06a61d943b387630ea21d34878937529a6197419782bb28b6439c94f82d703ca2d3437a86fd24961e3439184dd095e3e4a284cb8909fe258a1a0ca1b09fe24320b6c31f00de0c8498c8daf0cc21a3c342868b02da127c6d08b5519b60fc45d785130a2233fc89b85af01fa0b1c17a8ba900460544243853682db0c7c059866b015a145c0b6832f264a19746b491c50fc203543a8834105764a7c7d69165027a2d3437e92330f1a1c4c26e84ff03850d0699287e122e228ac487946113f905b618f806f016602b40b694d30b9e4af439f9265286a28740b3834082db05b428485cf95f213d449f4509895e3bcc4af434189e2257a136c5131b25055e041827880df1a2c0ab867b00de2d5466d85110682443413685368683055c0378b5506fe368408b8e5f093e1a3c3428e43292505968c9815c80df05940ab868b157601bc05980ad06420d0428485030b9e49fc0c484af122d173e3b2876322e21d4487891ef0d3a26e4285c1670a1514262848156868f0d1ca1e450b98ee044459f45098d1614bc2328cef0cf653ba274c35325c24b1a1a0c34102ca13d463c8111168105960b281ba8683271c27889ba82cb02cc037815702ca0d043458abb065213a428485031dba43148818b268a132aec1f644e98a06488c1f6c92309fe29c21a0c06f0166055c0b2868b1576140c0da819d8652371c1a9876321e245d420a416582ae1a2c55d806f01661a442978533225606d40dd83291b8e0d4c3b387cd082a4b1c86284091b79055e03780b3015a055c0b2819d068222644dd84d113b90d0627f8f26847b2284a7d89bb02162cda0cec0ad016601bc0ab8165033a230c11e8503065245d43f2876b24fe050c0c48f36847b0c84345823c833b01bc0598321015a055c0b2868b033a140c11ec53307da06a445994f0833b0d0420a819d09a208f44a44415967e13d44a943419dba0d0447b84ff112d0d0676e8dc7036e26e20b2c6690d1e1a14345849f1cbe36845aa810702362e6c26285030a223ed40b2832906823b7420a92bd1b8e1cfc8b881b5028e04f487887650a6e1a7c98185050c2e3a6220ac8fd09ea225a1a0c341110a13d445e4341865208f44a984d9244625142d385a129d20f3c5a2423d865206dc27a8b3f28ce45d20b2ce5f1b42046c16082671b42041c11e92bd093e19a40b289c713ba13644d08cc3060313cc4d74165a2e21d943a487d5036e13d41a98ca10b220c943378ee90b4232720abc68f0d0a1a2c0ab8e5f1b420594169c0210235055e0ab81ba84cf180c4aa423d8e8e22620ddc1bb044713fc27889c6837731e427a89ba82af02b403781570165067645d888482af055c45284ff1105055e08f8daf02ae299c27a891682af055c27f890a82af1a2c0878dc7036a051c09e853712f23a12037c31f0d1e1a14345806f1576055c0b294d282c714bc0b1853282cb2aec6d78669093e397c6d08b55098a108c1f88511187e44da0b1ccd311660fb40d4841482af02cc18f868f0d0a1a4404380190042022405b80bd017e201442087ef02364a2c08581b709d21fcc433885f19923dba037c31f10ba0c7c0378be309ea25f2037c06f02ca067434581bb0a6e14440b1822302ad058e037819d0d1606ec29b85030d0a08f41338e5f16aa058c2a6910c84cf0c7c0ce81bb00de1a14347868b0a6e05942818511047a099c51a82d30602153424483d48603140c3488301068217ac3ec8d3c868317542438c688603140c3488487091231a46ad85eb1a7a09d62d392ca84cf151c1338b9b04ea42d42c4423d863e1a1411e826729a50b4e014801f024509d6a7994951735099e72f8b55022e36340b1423d946a08f4133426b928213d4581426792ee13d45ef423da81628ca037c32105f601ba0ddc32100de06ec0e782fa8377067428881650185067618f868b0a5e3d44a69416580de0c843458513118e0bea037c68b00de144c29988b30fd101be16986690d1e1a14037849f1cbe36842118c3f1dc22f32037c68b06420b4c05683ed0a220c7c8dd80b30d1e1a143488253023e173c2858f5900de3a1c02c81650a6e3e2c94580d307ce48bc06e80e91f0a000c7bf819d051200c41808f891ade170c0dd82671ef608f439592730682018a0ddcf7f04f24dcc30c8f9082cb016403e831f0b9e142c08f852d1eca06ec0db817d11ae236c46c8003099a0594a3a826b04ea39647c48f7b1ee23e1c1bd81e3008637d2037c11f063e46ec2858f590a1201bc022800302fa3d92037c68b0a6e039c03745cf911225c4268897c8a131a3c342869101c64a2a169c31f064219ec28482d311661444061455182b2057402381228a131a2c0e7853701ce0572169c3471b31058e899837f187d02ce284868b0d0a1a3c190831f05a6058c6d081070166173c2a88613130e13cc4c18cc3279e26042d589888c2713d42808bfb19864f3c5f985ab1815173e4b5857589ea2ec22a8c2b5016635445da8c110b2248c2284c321082f184c4a1416396aa368472f849f0cc236bc98c83f106fe) (ReplayFast.packedGroup 6 0x1a34347863505ce0a0418985d71c1205dc9c281bd19d624246db8dc31b7e0f7c50042e7a2aa1a3c31a868d026e0074906801b0b264f2c17682e70e6e4a8418a8d5b26561f1a173c68f0d1a08b619892cf050504de0aa859500e602dc05c80bb01ce04dc01384a7045248342628c3f16da33049098514826f07d40a980730176039c3b180e5018a02e405b915502aa0cc401681f303e204dc13c858f0b264fac704844d05ce33040b9822c85cf11ec00a422d837a33ac0ed89091b7d06f66908d33000634c474d8d1a826f07c411381f3097e163c2c993eb098238247158735026e4a9c72a4137889a14c413c8133069608b417982e7026e06f41ba83891ec23b0c748831b16a6157478d413784f241346548137126d0dd61dc8d6b0fde113413c81bd1482016c1c48ec3052e0e5c1ba91ed0f361b4443f43b988b6118422f90d2872f33ec7008df2871309e42638909016a0dd478942e78a6209e434e80ab037b2af481781bc845b09e4226853108fa08b4173869d0156329c2f78c7c85cf0b9c6548ec312060ccc5e38bc109e62f8a116c531045a0b9c6548f611d86240c748833307be12c45de431b830e06047fb42e784ea2722116cd6b089a14c41e68fab0d3a433c86e90411e9e358407988c083eb1d8c198804b07e60dfc0fa807300ea02ec0a9860d07a907d61f9804b06fe1d8c19882e71d2a1ed41c490e527520f54882879f16ca02fc060822d004e07cc0fa839702e6177424f84c5254e198418d8da1029e216c1dc83b500f2174c85d90b1217a3c2434b8bee87730db45ec8d49183a0ee42d28ae915d62aac55c87db15d9169684c93ad195a32943018ca30b4a3b7a1dcc36d27c6409c55e83b91e42095478843898f6a0fcc1738e9500961d8c198950506fe0e242ca85932962127c30681170f7a45e4a4947bd88f645f23dac3f3288d18366d0838987860efc2f2920a85cf012c1f9807306fe0fcc334804b296202dc05d8c3f07aa0b9c113858f10090cc602481e906621ed40398229016e02ec3de86670ec6163c3e0837f187e18341c4919929f120467f1903b1e92359c7d24805a3320e223f9c8110bde20523f7c07f00f6020479147e9894612f21c4c38924f91f7e7dc8fd5069e3f2a3eeced509790e86258804107411f0602482150a8a50221e6cfd71fbe3bdc7d98f551fce0f347ed47b58ec61ef41f981e90b1e50223d6c3b104290b8e17180148b9319bc3e587b11a2a09542e4446f826211bc6bf47a3809e08520dfc299037d073e27c93ae81df073c077479d83ca0a3411d478f80ca39ec01980028ef30c7c1228a78884311bc21047639bb6162c015822a8e8f021c896473b80fa21f238bc1ad061b0c346fe44978172030424b413792121c5c05ac0b5026e25fa396c9f113d60e644f34723a0963c5412b90548b8f10ac2e346ff863a0c4a37dd0ed21e64dd234fd3a9225511f65ac904d15a22bb456a847d15bd1a7663f8f4921b22bb44e5808f18c91a6e023943e8d2b500c50946538a0213f44c941418066033c0a080608c2701fc14292428c0731ec627457d915e4d122a8d2c9256a12ea1e3c5a9078d142e9ea86451b3513be1d785be895f2d5c1a94415961e250c0b38afc80df105427a806f082a106e27d8a74882b246403784ef1235067624f819c86cb196491842e1a2e64af20cec4b9033a4422131c1590aa2009c07e83cf286106761bf93a882d7127c6d08ed506fe12e20b1cb4b1785050e00c8364825f0ca42744113875e1622059d1010ba902b617b815880df145c05680b302c604bc0b5832700de041c6d0819d05c210543298751060a098c08984af1361044e19386530ea20c1407a9171274600fc15d84af0226138c6b441138d1606d40a185330226140c3748fad23ce49c220ac1071b42067420a84af137510560838da105c2044453942e185c2102659a895485c30c9c28b86530ea20c1413184af1291098e15d865922ca059c0bd841b281e35a47738f44833b041c6d0868b082a0674646811113b906764618133033a4d9c6b4850b09c627120cec3270576145c0da85330a064c948e28fad0fc203540ca92710ea248cc18287130a16070a037c12f016605ac19382bb063e02b40378163033a1054165873f22e243c43a592650eca439c1829309196219746e3869b264a36949818461052204f45bc419d825e02cc0b5832705761a2c05681630d22196413186130c06099c17081b524fe503c0ce87670a061d34297912b05aa0f3c204857d0b4e2d12170c659064e0aec299850323de06747d6813d0b420b82329c68b0eca1f841a98f4123dd184e32c83271b0a19bc0da87cb0f9214cc3a890f10a060c148f7895502ce2d02301c0ad016604bc0b5826321890b8615d87e10fc61d443a682d51dae0b5a131c659064e0aec42a82cb24621cfc8b8874b24ca1d945978353027a168476b416b825e0c7c345806f02c602cc0b5826305c205b424f8b5517ee140c197917524461f848b885ad0b4e180ca7493891609180e8ae8afe84c72fc4583936522ba06d439f853321e2505a0b5c31f020e098a097c0b300de0c7c0568163025e05aa26ec4f516a104be09784dd0a06173c3018edd12ce13d45cb46038b9e041c6d086130222180c5c6817b162513763458533036a13740838da10b9e180c309c4af12bd180e0888b8502ce)))) (q (q (ReplayFast.packedGroup 6 0x109a3f7c9a514ae140448b47df8b422a0427b8a6c8fb716b452747c78a8a0eec33d47c18c9e19f42a38b9a8f7b19a48c047b5a73a09fa34fcc3f226515262a4869e8993240426488f28f47140462a479982b20574023937e8ef34ee45034763817202ec28a447f857a0cf423f8dc08e5b485c40c46ff9fde00b233dc651094646aa1d9c3b30806011c25f465380de0a0231dc4a109463b541db84be8c0709ec3d1827e8ba716ac54545c78ca212ec7f79129023a46aa2cbce5f07822d522cac4890ba6030a27cc66b0fb2138633584a5879e09d222ad1c90b2d0b564ad850116d503e613a80f8837f129495540f9837e18ec52a87630f961f443d287b10d7e03e427c84ff09c22b349e68a0e81f329540df863b05aa03e42ca865109f2140427d860311e2178422a93cd162d165627c84ff15924f3458c44f9928a4f5c4974455925e140456343358b2a19ec4ca43178b8e194c60f41bf94aa1d8c3e490f10fa21afc3e587b10f4a094c31d80f905aa0c741a6867f05fa11540df83170bd216944ce84ff09f630b461d86a5024d0c5e19a8c250a0226720dfc7d10d7e178c0df84f9062e1cb44cd88f109f630e227cc5e30cfe13e4352912f0ef21cb219ac6550bde502c71c87ff11d636d4a0c93630c3a11640f1833501b210ac4378e6a862f09146f285e3063a51a4a7285eb0c0e33249b1833f083a0a6437f8d47062d1de6122831d28d205bc2f5936321ea0a64192877906e6013c71641bf8fa21afc3e587a50bea36e40df93628e5b18c423786111afd138632a85ef281638e43ff861d2832010c270445585fa212c426845526c643d469e861d051203643cc463b84ea295458f8b730566195491881071b424b3216ac0f90c760b5439685a7133213d4619472d8e5a260427a8bf28e5b4b1c3ea876b0f921d2c87887cb22e219641979375264a48d46da84e906a217ac230872d0332496c8ae8b2f0312201c28e472d8e5a1d6454c474f826a46fa396cb2128d2283a306d1710bf7318c6d044558bd617d42f78b7528d22dda182d15d161506ce268845481f303e44cf84f5186903e613a860d036618ec16a83330ec61f2c3a8830522e20aec07c84f503060b2c58d42d5934213d461b41b3988a2dcc58f83330e5a1d3a07cc333057619643b1884324461f2c3e485fb0ea243c43a58efb253e0b5c16a819f01f2079491183050cb236d42718b1b27ae06ca3d9c23316591dfe08892308b4b17bc2d2472da70e30ca213c4270e5a264a3b1c66f258e19645bd47598542504a396c4ff09ea309a34ec6070185058e0b18b5d02c623545d5416382c60c9c5a58b7a8d3714ec32b8cb28d2f0a64947467b89e6264231dc95b09ea2dba306c96d09ea2efa27cc4f90a0213ec61144f9932e13e44c841d5817603040ea4603963a4f8456544e189c21dfa2eec5c104ea39b22e9c1d30a6d171e27f84fd1321109e27884268b4b1afc3b0861e8b2b140427a8c20897b0eec8a584bc8b1f1eec9f645818a1e192a286d26127f64fb20e6c2330399131e18791ba844f089ca0a447d8566041c9184455821e43ba1e6d1670c7612ea1dcd1fb0d8a51b21b2c2b306c90e5e5fe8e8c871b14ec2c043898bda18721bac53b0b36157a188c64b062252721a5c60321950c6ea4e85da862b16d41d886750d121eca116c5c70c3907d632890cd096e389a0f9c42f0f51072e0238072826f45245044123810a4d0a035c12301ca4b3c15680730032011c03583d3289e072c0ac412382460b448aa806b0b260cc40fa876327d604dc0f980e310a606a40398759003209d4061845508ca11c411642a98d0e14ba116d0bd21423cd47c78fcf045a42ec145807b01e6068c91441f38b2604dc23d8123044e01ac2c78595066207d43b193eb055207cc3ac82e784ea38ba154c06b02b108b61168f3101b23ca2116c0cb019a426a09bc1370b2616542c7806b0246089c1e98d99037a18d40ac81f3808e1a6c05b8072826f048c03580e300e600641e98e4d2879048e0358e95026e164c0de858f0452007401381f300e63b44071812302b106f623d8b6c826f02ec8dc406b826e007411481bd026e0074906815502a604cc16882ed05e201ac8aa8593066207d43b193eb259e09d413c80ab102212fc26082a9069612c44f5406b837a04dc03591550b2607d4116869100de4a846ad846b062a37ec229867b092d08b60de8137003a01ac11642a9800601ec18d8f971f563d547b68461052e03246eb422d85e20bb4168920d22aa05540a98593066207d43b193eb097e0b9c344822d25420aa46ad83150852114c23b837504ea0e244f287df054214347968d631f050e2680f8f751f82358c78c427584ea3124529437585e20b448aa815502a60dd413a8c49159d0dd6396834b1f3508b6344915504590d2e79d90371ace3f5a18dcfe7207e3d346b38fa8862b11ac1c642e78c8218cc34982e70e6e178c99b42e78c8218cc3498649062a4c3429984bf05ce339c62942e7a542178462941bd826e006c00e8763037a0c6c173931727960b74660431b8b2a1a4434586850cea330416e82c722720bda173c1bd026e007490681550b2a1d8c17386830d12330433a82dd1d2a2c8a173c58f0b26175c63381bd026e0074906801519820b7411441bd826e0074906801b22aa05540a9858f0b260cc40fa876327d6) (q (ReplayFast.packedGroup 6 0x97c93093ed054243a406b85f30be20cb435e485fa2aa34bc14144e7928e13cc4a5426f81f2139c1378b6304de32123fec6590cde1f543b587d10d7e249c3fe926127da0a8449790e885870c7c84182c31da921061938eed02f6361235bc91113fe518451c463b90c6518c31d93d48d672a5c4969461157d17ee2d28c0688fb2c444c494611801105e32c866f0f9645c48ae841685870b0c1209147063202ba16ac5e5240e3c1a07bc5fb01ee0b5446884d909a22ddc5c58b55079e53a41c88ba322862e7a16ac0f705aa11f447a84ff11290b5607b85fb01f2134416a8c03136e06dc6c2832f19150b562fd84d901ee196407c82d50cde1f543b586b3133a234c62646b396aa0e4432c80f90cde1f543b583cf29d21adc8a189cf11a632aa16ac0f717ea0f3c5aa8c1929d20e4416a447d81ee0c1632c80f9093e12ec23e8a0e85ab450c60a40f781ee0b5442f80f705aa0c149e788cb0a02221a182c0f705aa03e4467849f1b4212e418288b685ab03dc1a085fb09b203dc35993cf29d20b52359c5fb09b203dc07c8b5507221acc5b98ff516f51ace5aa839119860f3c9f28e3910f90df671c934f0caa2bea182c10707224d3a07bc0f90cb20c141be86b30cde1f2487880f709fe210444c46b386fa222c18286b286fb03e42fd830506fa17ec2688a39060b0c1444693cf0bf92236182865901f219bc3e587a522e2127c6d084b9020e0e448ae88be8bfb17f428084f511d917f644884f311190c1632c85fb01f213642fe83050cde1f2c3e4917121e23684083915d29d222b2182c5fd0bf6136432c80f91b4253a4083866f0f9645c418245fd8cb203e447c866f0f9243c43e591710f4a17ec26c8b551b420e44083912722ba2c7c5a383cf26ea17f45a248f981f2005e32c866f0f9645c43d28b551b420e44083912722ba2c42005c6590cde1f2c8b8915d24b600fc3e4874b05660b643d8853d1af638e40ff800b09fe1f1408484f5002d0df626886590cde1f543b5837d129206dc88b8b3686fb134432c866f0f921d2c3e59171056648c478281391b4a26ea07bc84111f1002e01f866f0f961ec429e8d7b1c7207fc3e280f706fa002c5dd48bfa24e22fa483c6590c1b183433748ada7e62c922fdc5fb144617ec48388ac92b7014c10949078bf6283c07c86590cda1f2c8b885fb26f6241c53745fb8bf6243427a8a1c91bf287c27d890c914b49840c4915c8bf717ec07c86590cda1f2c452889c8d6713fc46f45fb81f217ec32c866d0f9645c435989a2928b1514768492f86a2035c2f985f1065b0cb45e445fb8bf609bc50989078cb203e448345fb81f2196433687cb22e217ea483c66d0c1b18343e545fb8bf627fa452d1710c1a1acc441946111491ace782937b122d139e32c866d0f961e943ff91270f621f243a5875122e24e9435984e6917b2d541c8912711791aee9e7890285ff0bfc30e46b793a6241c4698cae860313d418046b3a1da1f2432c82b30955172e6008abf274a2c32273c0431af614f432c82b322ba07fc6c782d906fa03dc35b86b30e5e1aec27284e72832172c77682912609247e57b8b8927c22a9a481c84b12ba13cc4b04901831249822a4c5450a9109f6063827c904f0f5c41341c581ae0712263c1ad098d232628988c891ff0c2c76c475b89425032095c6850d0604ac140430f861e1d6a40fc81f0bad23f602c921491ef19fc9ae426980ba09a2462c035118923be04194d8846f196411b48a9828a22a2054c1990151209e1f4882691c3178ca6541c583320712147c0eb1705079e14781e68dd7051437548dd8bbe432246dd03327cd0e4e1c9853f0abd23664a1826f12a9235e0438021017a334246ac4f51651234e0db9116919b4b1c2d287d0870b192c1c284b7289112ae29e8e39095618aa463c4f515cd22f64b184f5172122ee49584f5156d21c61508cf6900f0a8498147df81f2216c4428867284621ba37dcaa709fe24a2201c50118b90ece1998db484df17bc37d40a184de028207cc0f90cd6201c4638599100e1f7c07c88710766100c2d3887f117622f2201c3ad1b66100c63388531c25231ea7487d8917b19446d38545231a086ca5148bba9da369c1d886890806053c29b48b98d4a4b8a457c6a503a2440a450d4e901f1225ea7487ee9127223c48a84f31231223e280888989ea2962442c885136e13f44d5488589fe140462b487f923a140452e487d970214044b1487181f221c41f78b5490e303e43ef848b0fdd1f7e07c84f9079e53a43ef485d879e1f623d1c29503ca171460444d790ba1e8c4da4415882a3bc2264c4d7099121be43789bb09fa26ba437c4ff0a023162433cbf909fe13f44c1485f919a13fc44341cf839e296c27d891490bb13fc27e89a890b7216c5be850112bd216e27f84fd12b92016530850112411f6e48f850114bd03e607c87da8f6b1ed413d445581ba09fa07cc5ad0b322014113866b01f2115419a48558bd2049a22ac54508a9213676a8da09097140427a8b7e90830cbc6da4815903245f2408c6590566043c26890f88f8f129c3de45c787561f1a22ac3b529b9089e40384f90c9e20342cc866929d2127c72f87db27aa12e42a283ab235619f49e98015044e171c16f8454844f20342cc816b22124a44113437186e214cc6668536900f201c2d089a714d9201e1e788058b5a) (ReplayFast.packedGroup 6 0x3bec28442098a02242a0bbc9071205058e2ac866b0016151c2c492f30bbe21c4129817708520ed41d782f7103201bc42f887509de0d140b1905b20de3af40f0803504121c6436a87a91e5e396485783e70e3513be005887102ee16242ef806f0a8e4d1c1da94d11236193c43a881f11b208cc27781bf056219cc3e588b70ea20c0ca6944ef80164bcc33584ef0b1122de00585470b12177c438887502ee0ed445b4875863e091440f424394d2062a086c289069e04320bbc87100164bcc2c494d10c9e19ac465824307e20bdc43a834504a64cb416d914d02c60b1c2df81bf009601440bb8f851e5e402475e8181028a4a6a121c87100de002c2c485df25e6151ca68866b1a8a0eac1a58243005a0ec44a448cb8016162443888750a8e177c037881f0466246c33987cb0ea2232a4a4c64f0cfa151c6d09339219924de14a92b090eb2384028872690e321d44388d0509d121c648d892f258e1f5448184f710e2153a497ca650a02249243ac91b10ea4f9433787d50ed624bc1a449339206457427348cb9196240a497c1bb04ee1d641a0487580164bcc2c4866b10e922f62c28c691b29058e45e8162923f3ad49f7491b8b324bcc07c48f9834638da47ac92509ea29f22c0c67d0b012366121881e91af021c04180b71fa5235601180250aad20fe243883f067214da469c6ef081609fa118c23111a349343ce40a381464b9429b41dd80960774a38408f9246298c04789f686330c640b948cf83de3462050c04f0141220644089c509e626b2440c50109ea317a43dc1070b9521d61d885be89d313a427a886589fe299a430c59919be03e241fc487089d1036440881310ca20fc43a840d10f52116121834a906720cc4228536871f21842624129a70a0134094809d089602ec1c748cb8a12439c27b43898712462c6bc44f18252112a256c61d08ee12b21a4c34909fe13d456b4349926613c449a424b849606b2189c313069206b618981ad228d13563cf8b650ba901e6005860b09aa01e22dbc5b70bde321a45fc0bb0c2116de9a88c8a8697529c13d40798b6e01e41a548b7816a13fc45b48bd89aa133445bd38d16be0ca41978b4e915b122c2f08452914b1a8433b441d883a33a244cd3e50cdd09e613c82830bc648fa240c6830cfa00548be8480912b06543584427899a109a446c37f227d06fe33e854d211206fc016488b9c32305a443c67d0a9a3b4243ec2511d9d21b601483c290b705648d0436f86ee33941b74819a79627bc6aa45d9a0ee04fc7e145d799ea05a40638f30802300442eb450f8bae1764044850e8ffb40ec766813b1fc51fa602a83c28fbf0324436448188a6120235bc81906dd1ace07380768c0317b45f645fb84560ba22f9cdaf0be30fc45aa44279896136421345cba49e218c1da85e526b64e1402787e928c6027405d80e126da454a273c4e70a0223522a7c54f039314040e4454f926213d456945098a12146628084f312e514265e284f512dd13de3488bfb09ea260a274c91909e2245a256c7a50f62449c9fa94188957246c27a8a74891b37a42a791aa86fb50d476d92bc8017002c1be896509ea2e521bec00b0682002c35d800b01f20df45d092c70f961e9445e850888fb17bc8e5437d81f2002c1be847d091a247c27f893f27c224a2246c5e900de123427f8969284a5352246c8cd171d11f607c800b10b60df66d08b55020e0e441be4417a42202742468536860b218c9278d9b022e04646c642d986664d12137c08701063ec2005c00b141e0acc32c80f924620c14490811114dd088e0c18eec81ef45541414017a49e0ed4a31820d0fd1002e07b80170446002c20b93cf04de04cc28b865901f219bc3e490f10f961ccc23e93f309fe24f416c825f0ff911f632c80f90cde1f543b587c921e21f2c8b893f30be62b7c4528b3684df105c005801704de088c07b801701f204cc27b84ff126e0b644a6426fa79e196407c866f0f9243c49f984e91901002e07b801701f212b423e865901f219bc3e490f127e617cc0058b36844703e400b826f082e4f3c32c866f0f9243c425593f3044512ae32c866f0f9243c49f98a7284df09bc00b80f90956196433787d50ed61f2487887cb0ea212b42f885f31dda05fc28c44ad8cb219bc3e59171093e12ec5aa81070722457471c8b3b09ea253a137c26f0957005c07c847d8cb219bc3e490f109fe11f49f989d088fb196433787c9095612b415988d884df105c2f4806f0cb2005c07c866f0fa203dc09985cb08fa002c59885a5166d002e32c80f90cde1f543b587cb22e204cc8ae826f0312002c88b8c848b9701bc24f84bb1fde2d5446b83a7058a0b0a28cc353222e4e32274c51909f626ea259c08701060a0223ec6590cde1f543b587c90e9643c43e59171101625244dd915d065e504c27493750c02369200bc41701f212cc2fd8659002e19bc3e591710d66172c23e84ff274a250a259c41701f212cc2fdd3cf0cb219bc3e591710d6d12ce20b80f90bd201bc32c866f0f961f448b8801708fa38e42fd84ad09fe12cc90788d88bf717ec6004417882e1f7c32c80f90cde1f2487887cb22e23684083915d27e62caa3bfc2b30efd105e4338da1020e03e420b46918a0213cc4c345f3a7e626ea2f8d3f317b50cb6348945685b3196433787c90e960acc16c87d50ed61f4435f87cb0e66))) (q (ReplayFast.packedGroup 6 0x49c18c84f5066a0c4c58193e111750cd657c93e115510c661538319062624ac9eb894086274b1c3e5875110863bec2f582331c0d060e96387cb054e1a943a89171024e0c4c27a833506ae45749f08183253e22ea1abcb3d258e1f2487887d10d7e123a19acaf927c22ab437d869b1545049e35285e10cfa0c74093846f13450c4e18c8559066a4f84189433592a24ccc4a0431992524f5c49f43139252249c484925a85b7091418942a78b4e139c131c13103fa2b62104c7cb0faa45c43a8876b06f904c609882a6839301bc1914131839229943f781c90412089c09888890caa4ecc4d541318412089c131813105b5098e104822703921fbc13192c70faa1dac3e5875122e2058c27b84e706fa28a2131c209044e4b1c3e490f10f961e9432a81631306251c19a81310bc625bc13183190abd0cd61ab8946847735f48b7928e839308240e482270a0213cc27393e1066a08ec0988934866b08241138ad927c213cc2808431086e156c49a8131100a11f44e342238cde38e429e833483930724104822702c6088c27992dd047720142c88e388447089c433850109fa2214437897106522d0a0e4c4e70412089c1118ad903fe072412985c30a0213cc27e823b0a321a6c4e389c122b60ca411990f50bd651fa131d15b06521eca11dc86f12e22024405865522b60ca409786bd050a08ec91190f501aa492c2308199263507261048263044e4f840e44263844612f45098655065230f413144bd8a022502111c1630d2108262d38209143219640b18a37122a002c33787cb0ea2280c9f0921b13d204c41118a288413169c10487ef0a02241c48644a1a4b60acca108da528260cbc992914f0bf2068c28e8d8486af4f84498416582ca2d52055c1d101560d5a247d3db2732427a237d3e106910b6e96387cb05b6153a20ec0290f8d0dc62a9841c862b12842b2421b84360c5218dc67d18ce47dc00a847125021a04342867f170e0d6c4068370861f19f418d430986120c3a188d1c10621109e1f188c4884b037c47743838e220baa09bc13709f624220b1c0a509f2058a19ac7cb0f920c661c8945c82c7058c49742ff944a249419a8a7282630914470801b003e04c432383191b2d058e0b181ce826304c4237841e845b09140b7416382c6094c1a680a50fde1944a13887f045a4b1c3e490f10fa21afc32a8a61104620846da93f7281617bc17f422da58e1f4435f87cb0f621954402853d045a38e21bbc651284d08b62f7822c82c7058c15383770706089c9f089f887072cac1bbc2a702c6139c11393cd13d24f340e44367a5120b3a153c0a510fd058e05282a709c2058a196c5a71515058e0528163065a195496383670f960e443d28da110fe041c2b3855f1212189c28092311405058e1bb8a7313f22a2c5328a2514260e6c0b1874523d50dde26b8377279a2c9a1bbc9e909fa27aa1b3c655097e041c1bb432d93f20c5e54593e114250a9e05282a685b72d2427342a790fe1f6c6c8888f1211098e49385011535058e4fc8a8b274a284a077c48f00da03ba052c241014a1fbc2a2816322124ed42818da1020e142427b84e71dba23d2120c7ef29d213ba10ec49f0fb902ce0ea85110a6211a405941f998622c520bbc5f513b5029644b80a481570bb40e88262814b029405584bd02c619ac10e85e7054e4e046b88f0102ee0b6c12082e482ef029410e82a70cd6179c9c08d71064212f40b1864f03f244bc33f817685cb127c1d587bc843b0b9410e80a502c64adc26542e5814a1a9479e8d2326ae14bc7298536843b314c0fcc163015607e4213831683f31a9417681d10f3214da0bbc5e727020a9c7808281048216fc0fc40ab814a12f40b184ef0a8a05dc153821d1ae23c0405582418bce0c8414080870a8a0874333864f1a8a0eac1208c3f266e109490b82e482ef02ac0b184ef0a8a029425e847f239e162479e817716aa1c042e340ab897a029414c891b110a448c43740a582c613bc2a284bd0c9e02942f3832104f60a0c10e8d7100a238d472c80ab29161d8c88442418cfe090433d40aba65a0efc1288383272902960e787ef16aa058c27780ab0d4a1fbc25e847f014a0d9c196856b0d0a1ada2b5c0a502c615148e785890b8e02fc307854f21d61fcc656436783a20d5e3cc88b88157058c25e84ef08fe1fbc1ab91cf16aa246c052856b0156153a1abc2ed0a8a15dc1d583bb288e17f41ab83670bbd17f6352864f0d2610946ea45df85da1a941b986850d3e00843f64589857e34fa277c163033a1fba265c49f0cd230ba1b5cda1093e108c3de4359867a0942172c35906d60b9216dc4cb05b60bb40ad44bd8b121fbc0b1867d0a8e0eeca6883ab0d3d0cd632c877e82c71fbc0b181ce82ef039403b8f0100e6046425f4163a9d2246c0b183351d42140c25e8177141e4cbc33787c921e2492450944bd8cd64bcc45e85be866b53a419a43778cde1f2c8b88932866b0ddc19a84d90bf90ddea7481630c9e177c1bb83210bce44bc21286410c7e005425e821d233e01d41a58d710dc64f2c203828286ef246c33582f92172058c327837711e215ac5aa43778bbe246c33987cb0ea2153c2848805046a13ba196d44700ee44a4071832d06ed177e48d86730f961d440b1866b25e616fc2c483ab0bbe355465a8607083d177e32785df11e208cc277c8f51206) (q (ReplayFast.packedGroup 6 0x366e082bd29ce12749cf833d063a0bbc33e85cd1cf2074c15681830d2608a41b9864f018620d41bc8211001a058c20341838d4a060a0e9cdc10b9a153433382bd273e19f405c81d30d0e1cd432541d3817602e46e082bd29ce4e7c19e831d0d2619443278173090200a428a841f079e074c243841506e6003c22944818ca202ec05c81730052107c29a89b2880f193c10886511186346c69686951511023e08f868d1dfe0ce422781311186023c0014229a56e4d4a015c01f090204748e48229003e120401584070e5100ae00f848104521b64383829500ba19f433f802b0dbe137400a86e3068a09441ae845f0dba3b3c35a925f03ca17148ca889504a6302226ec4050e5108a60158228890319fc8aa80730176039c8ce848089af197c8b644c396aa0eac8c044bd9692163a256c22727990e261c48a3e8957526c880852e89470c7c1228cd0841b0834105802c870718e43238383287112860678068891f0a1c91e447d83c2310ca4f43ff87fe511a237c0830112113a234c13d027e3a9222ac4c1226d11461a28014889b080c15a91dc886f130c26081ee855f057415788a28863115c21587be884b285c5214415803621b2204c5f50a19092e12581732779090692782408787089c87a428d80ba0a321c4c2a113e10a360f2828d18110d8625c83ab1da90c86190836107110ece3228d4509450e2622a87b486fb455422642d78cd20b5a0e8c469182d02ae0e880aa86e3198c4524357a7b6146c84f434b8cda1f4435f8388868f0c14052431386260672193c7d90b7241620b2c2ab04ea170482c40ab8156059445c411195ba044449d40bfa7fe02fc05e8abb0d16145473f83468627127c721816a85ff283c10189f48447088c44d42d785820ba215dc4230eb50a9e13f828303d60d62138ce71069509ae278845084cf220c27a88a68447080c44e42098cfa535a0bfc087010609fa0b7c0e708a505b6661819c82c317bc2564025803200941e1944082af021c0ab400d8d3a0032093ce27020700ac9aa40d98422058a05ac5a701b2002c15380b50206049c9f0816124b607f40b6840882c30a9c06c800b016a040c093865901b219bc9f087d50ed6002c153925b06ca07f40b6816109ea062488b8ac082db0c7c122928f0e4e0dc4041809b058a236c9c1842482c34f8432c866f0faa1dac3e4874b21e210c449641278cb219bc3ea876b0f9243c409382670cb219bc3ea876b0f9243c42f08161048a13d45879413065e0a6459692ff251d058632c866f0faa1dac27a8b0f28260a8454e412792862554a099375246a0a842f5895128d2249a081c0b50b9e040c13580d9016a173c9f0810304e2002c96387cb0faa45c43b5812702c22b640c481fd0d2e0d520b0c2cb059e0ac40fe823a824f13d4554410381b24f8400582a712b224a44b48801048a4b1c56c83710faa07f43b582fe816b0364005810304a605fc093865906ca19bc3e587d50ea21dac05a8161108205b40c4911682c3196433787cb0f921d2c1b285750df21d448b88f05056619642e183331df64a7c59782d70f3a058492c872a816b036432c866f0faa1dac3e4874b21e21f2c3a8925b03fa0a9c00585e1016a05bc104806f273508264bf8803082905be32c866f0f9243c44c7896b0626262a093c17f0206036400581270f761f2c963939712d22e9427f806f15b22e3c0fe88871b4205bc0fb80fd058d049e093822309ba0824135c4f51731082610492c684471d4406c80b512ae25a44b0922309c64aea093c0d916d2256496387cb0faa13d48b887510ed6049a0bfc10304a6036400585c3265e19bc3e587c90faa1d44878874b0ed6173c111826b21ce3bb4193945b057645941a9835100ba079414680d5181205fc4aa85f926e9040e06c800b054e040c33787cb0f921f548b8875121e21d2c3b5835727c22af41be836507660d4c0c48431927a1fec20ad23509410ece5628ab115860c4e2a6831286fb2abc4948aa506fa2a8a1abc0d9020619bc3ea876b0f961d441ab8223082a0ecc77683271809105606c80b5187a249a1d9ca950eb22c221abcaf515f62bcc4038a92866b1cbc3ce42ff8e4e08ec04d82c4824f049c5b04223882a2c52093cb9916a20df44b041038caa1964093932e81b3169c06c810305fe196411142ff82060bfc06c8335076614f471c83910cde1f2c8b884990f8a0acc111cb9d09f625a2081c2a705fe194419a80d90d4a0d5c673826702da088c32c81030b210cd606c82ff066a283c5d393d10c190cd606c835705fe0ddc54242ff866a036417f435786ae0eca204c8c712790ece06c826686af0364093940324b50cd606c8408824f4f8455740d9a58e049c06c83210fa20a9c2f485a4824f049c19a8a83024e0cd406c8321054e1a9427f92b310aa29ba19ac1271241036619a8127258e1f4435f87cb0f621e941a683b305fa0d5c29e87ff0bde4fdca03861d01b2521a1abc357024e27d21abc12706ad0ece96387c921e21f2c32a84f506ae2b9429e8e39072210c41d986fb28ba2a4a218d2c70f961e943ff853d0fa21afc3d88a950bde4fdca0381ff280a18721abd2c70f961e949e68a0f0a7a1ffc32a85ef0b910cd609392c70f961e942ac89090ffe283c9f089388633036488d4127824e060e25584fb276d049e093837709d1049e15381830a9a) (ReplayFast.packedGroup 6 0xd3c0cb85b320ed06a6294814724ea1d7a058c33501623abc2ec821320e20c0c05b80bb035209fc8108e5320da02c4757828d01ce41d47468f5b0d8a094c12d82570eda41148358619223241f42e185d11d4e41ca109c303016e02ec0d4827f2042394c83680b11d5e0a341d78f5b04a6096c12b904520d6015c109856d07150f5622b9072875f02c41d4c5d91d5d0c0e21481a901ce41d421790730872526c838427f81623abc018907703520a3407390750ebe1b1c369827f20e20ea4181427f81623abc83b8031051a1d7c36386d301ce41d405c843918c2495c13f40b18172036c0718f1d204202c40c3827e8163036c78e80e720ea0ebc838843920ee038c8108529051a031463086d70db61c543c1848501622f9c09ec13d1f850ebe072906d0352039c83a80bb1b9e37441bf83f308aa0cea1d4c429085e526c8394303818a02e492b827f012506a6073907520f20c0c0d4438b81ce41d419dc61b20f50c0e28f9076855f10a421c8421070241c2103c4291c3106a619a9079055e06a483982071d5e0394836828b050a41f473c906a840f0c0c83680e9035241cc073907508b20a3406282070d9e1e0c6894207a04200c4146833a8353039c83a8459051a081c3c4878724e648ec36981a920da037c07480e51e3a4084757803106771d7c83b41a9851a039c83a8dcf1ba20a24145828520de41f4835833b1e3a10bc922904503d60ea483880571cf63abc071838b035240821d4c41309da131c7ff438b817602dc1bf83f3005a0f5489f858d21990cee14680db01ba3abc5e58ebe840f0a340739075018a1214217842b1e3a41c406f906d0516081a157c2af066b3c7406f906d0607039c83a86190c3641f483d8585117d0abe073907520f2116414680c500f63f0c02d81a3055d081e30d820720f90abe3cd8785090a062e214842f03150a36073907520ee0f9c1ec83e51d5e41c483d80e506860a06836861920f909fe1278f7683c703940c9c61b20d9062e634907281db061c671927081cf03840738f1d1d5e078c0c5819320fa039c75780ed20ee08d61f083eb20e2081e1a1907a81db03ac81081bd0d961c5436386d30d8a0cec0f180e71d5e03ac81080e11e3a03b483680c5040e3ddc0c392631abe070413e904504a60d3c8358e3f03d641bc17e8dcd0bee3ffa103c6c70da6064c83e80e71d5e038478e803101d64084076906d018a02e4103824f01220a7c13e82530469093e0be80af1ffd09367ad924504a6095c11ad0451ba641aa103c6c70da6039c75780e11e3a03b48369073040e0fbc83884331aa63a74922825304ae1564822895b20d5081e07380eb055d078e0738eaf01d640840a39076832741dc0c9907101da41b414580e71d5e01640708f1d006201ec0759021018a0f843af86c503c641e423081990f35078e07380e11e3a03ac810819320e23abc01883e10ebe1b14076906d0516039c757805901c23c7403d80eb204203140f180b9016e117c8398c69090e1d8a0f1c79b037b06547e141a9a4ae3dda0c9c0ed20da0a2c0738eaf01c23c74018807b01d6408483b81471f86064c22f910120e5064e0ca80c511f906466a18d410d2505d62cd84bc820b08d42f783030eaa1d5c31187e51b6903060fe891a80bb18fc2f3805d255a15c41d780c125ce111c8aa86df0de6186c31740c18d0a03047ae9202818319f4633808d802a1cb4988811c80bb19f433f808d00ba082c128405d8cfe19f404693370d0a190c31f86370c8210a42f3825307160ebc1d4885f0d4e1b2436c805d01820a0c3549217007610ec9b991310de61c1c0cf89368183111c13286f30dbe18649528706811b18fc9a386850cfa179c129808d050237842838105088e34bc8fb8015242e1b7437186c90dee0644192820703c6093c72286b10b8a0a4402d8c08811b1a142f3856d28820234060827f1a6a4b6c22940c18ada10a412992e70182064c8e68721220e005437086a70dba1b8c381929d08f60dec44f81750db21e042e283348327179c0c940c18bce094c06081938cfa15b4633844a8323225435a40c1a5ce473439080150d4e1b7436f86b50dc64a740c980d50e0e11ec2e2845f051a1b62046c5e70ada4b5c91c867d085203040c8808d00524e145b6936d25ce06c40d4844b0e424a7437086dd0dbe1ad435887030dc61c1c0de86e5014e035402d92fd1ab102362f3856d2882082c129820d080e4b9c20a841f0322473439080150dc61b7436f86b5183606c494e824d01aa515404687a30db1107e2b68387089510560d483870029101e2b685e71a6a114c20287210e510e364ea84f519350e2e32785770d06192a123ccc50d3908a60718c4083a70114990848b22a9060e32b838d272d058e00e838a80ff01fc66b411182222a7a047c211150e370a006cdc1048e0af4006822b067a20da006c2bd067a4fa46e082bd29ce12749cf833d063a0bbc006818303a61a3432886870c9e356c11482110c0e1a740b18407011e0dca203c00f01da113a0e9c67d093a15340c1800d03a608440b185e111e20af476889b283a7127415e833d1b2a23742c394a48307060c35282ef1929060e006849d05de060c2cc88dd0949060e18e833d273e1274114800d0a9a199c6e08247057a539c177867d02e602bc39a82eb003600a4325867b0d1a230c6ad85871a81))))) (q (q (q (ReplayFast.packedGroup 6 0x25428b807b00be00c40ae86cb0e2a388c20c8f1c818b02bc7ff9077012a145c03d8001169a1bf489d878d0d96136c25480c510a23aba062c07b1d1a53d478e40af906a02bc83b800920e2025428b807b0002408429880c51d5e057401886cb0efa136c254811e818b011c20740af810a00042388093835e030a018c0370ebd002602a9077012a145c03d8001024e00c475783f300e253cc2548fc3001241d406284db0f2a23248f380af012500260188eaf07e63f0c09394f3012a039c78e913d2042002403d8dcf1ba204e47a884452226144c0e480af05fa3ffc0be8df08063049c04a803120ea0fbc98c94f3096e04e49ea80dc82730fbc2328001092500c60738f1d024e062c03d907707ce3a3436787830d961c5436386d3018e025428b848508b2116c22b907920fa41cc9958089049a3ffc8368e2300624082073d07700f6396483a813d1d5e034c1f3813901cd04f602a800110b1049e04a851700f6000407880fb1f863ffc0cd81271e3a20c472c9075027a49bc37e878301ce3c0475740e79cb241d4000883120ee025428b80d307ce039a09ec07b07ae0fcc75780d301ce04e63c4927300d1049e7e180fb1ffe0dfc03d812507ae0fcc1cb8eae824b3f0c07d8fff033603fc07e80f120ee025428b807b1b9e3744937923322761c4c3658e23204244f47578e8d07ce0fac086d07520f6119489b40ed87c241da074d1931d5d039e214844107aa1212072d0751d5e0f9c83b40df9d1a031c67640679d5e01ec03340dd8b8209d483d4095812a26ca05dc1cb1d5d02c688888e8812b041c03d84a9012a41d483b80b11f86031406e8eaf01a602ec473815d163a265c0da84db0f2a1df48f386cb169a3a34092870d031d02ee05d837f096e025483a80dd1d5e034c83b80b11f86031403d80011b9e3744294851f204241e423881ab275244fc06f8fff169a44ec3658e8d024a3c748228083086e21340eb40df80aa021407d93d9256902ee06e8eaf012a41d483b80b11f860314254807b20e252ec36291e701be14a405d40df80f65244a5d40dd816200040e540c580020f641f390711d5e015403940bba0422d3441a8ffe816317c45aa83b1079e1edc3ec907a815352ec215837b23ae1b1a04acb55012a00045f040958002119472e4093969a3ffa03dc3a901ba408403d88531eed01f608f811b01fe12e203dd07702723f0a01ec429077900ee77e81268063116c22c907d24ee41e2002c4390079000604a80011e3a036c5e580011e3a036c757805901be41b40029079012a40840cc80e720ea148c22c80b1051a031405c803b20d600c412984a1021a1b14365906f0e2a0c340e38fff053a1cea01dc059033211643099273094100c60008f1d01b63abc02c80df20da001483c80952042066407390750a46116405886470c7a19240628dcf03ee0924188830b1ffe41bc03e834f292d00060029079012a40840cc80e720ea148c22c828d018a01ec18184850f0e1e143c586d30e2a02ec0e281c3012604cc000803b006202a48228eaf081641b414d8096817702ec7bb8095204202e412740bb81ce41d40029079012a40842918459051a031401c818701da41c405d92ef012502ee0739075017610a42178e1920e502560029079016202ec05c833901d23c74836813d1eee0514382809504a6095c072906b1ffe067c0fb8249030203d45d94095828a1b5405c80bb06723c740718eaf0062039c83a80c51a5607cc04a9071040e41ca0a2c13d1eee02e405d83391e3a038c757828d24e63a340a29076827b001483c88351ffe067c058813d03da02e405d83391e3a01ec0718eaf006203a483680e720ea001483c8459051a39ec2eb86c705120a2c14286d320de41f483588ff061609242e8825303e641ca09ec0b901760ce478e807b01c63abc01880e920da039c83a800520f2116414680c5208a39ec2eb825b0d8e0a2c14286d320fa41ac0f98095055e41ca077d30b1a5503b621c92ef18c1039605886470c7a19246e7825304ae03ba002c0b101ce41d40029071027a039475794bb0d8a479c7e18b4d1bda3ffa072c13d000a41c414680e720ea031407280db01c641b478e902120ee3f0c294819501da18647bb907d008e064c36a92330f2e2d3426d8fff09524cd20c9c0b10c7a039c83a8dcf18c234ac0be825304ae3ffc8358309256904f61d480e32042037609e9076800b039c83a800508b641f41a1907b1f86064c75785d901b9064e07381e320e9037683d80e720ea02ec05b80dd2042394c0c940ef862241aa06eceaf01ba1b148f387af169a03c49958ffe81bb3abc14684a0800b41dc06e80ef1d5e176400240ef816202dc025837f058a30fc8ce400581ba3abc7e180e720ea03bc8108529051a03141fd80ef20420654058828d01ce41d40628ed30f5e2d3416880051ffe380c1a681a881df02c414680bb01720ce478e8e8d0d8a479c7e18b4d0e2e3ffa06ec0bb016e41bc06e8f1d01de40840718e5320da0a2410981a11f85084e757803100f60a34062816881df41bc0da82131d5e03941b6907704263abc072906d069e0a240cb80dd1e3a0a3407390750a5204f403d87df10d621a407787f08427065c06e8f1d00f60a340739075018a0164018907703521d7c36291e70f360cac7318fc281bb039c83a80db01be0374757906d2042) (ReplayFast.packedGroup 6 0x2545f3851720da41d462392bf07fa41ec05090708097065c0048f7700f6061c0028d5f012a0704129906d069a3a4a01cc07f20de065c83b801320e602040048f77052e0244838809b1e3a00e40648005009603a407fc0590201012e0048f7701363c74064807f20de0a5c0cb9077002641cc040804b1d5e01649218a151f85012e1eb8009012241c40da8001009601c60ac8070813702448389077036a03fc086809b1d5d043600083e7298641d207fc07f20de0a5c0cb9077002641cc04080091eee03fc75780590066033c080d1b30ebd03fe0489071036a0024072c3f310b5024604880bb80b63f0a053c43324a102460099073010241dc03f906f032e0a5c0488eaf00123ddc05380af1e3a032421994c5263502be1eb9154814f004c839808120ee01fc8378197052e024475780091eee12c41c880a701ae032406a90751e3a41b402292bf04e641ec1fb8725208a15e425f8c2a8143004c839837b00123ddc258804107420e742ae842901424112053c01320e602040cb829701223abc1bd80091eee12c402092430ee60e7421484331a923c72048c05907c2033c8d9803080ff41dc83c801320e600247bb8001036202bc2338dfb20d60244838804109620dec0538eaf00b20f8406780310d8e49cc3b8839d08663c740418ccb20fa06f403f40a780123ddc83b809120e212c483c801320e601ec00080a720fa4b0c6658f1d010a10cc92880f51ffd029e0048f77012241c402090790362000405784671bf641ac0da801320e60a440538ccd010a020c7ff8a8d1e3a1f9c21987d6814f004c839906b0b8a41c4000906d0176100439090451bbe1cc42088e57014d02ee836861720f5024605780e920f206c400080af08ce37ec8359077002641cc04080091eee01ec0678091046a41f41488bb91f85024606780091eee00cc83c81b1000202bc2338dfb20d641dc3af86c70da6396478e8187012209f41298d2320d902be0028f1d20f2000404181b126d1026e00483d710b5022e8aa8f1c800b00247bb81870009013e40680010c2a44b483e401381163c7404d8045009e41e483b80091eee01ec000809f087a110483a907107b2147c25884db00123ddc00987948137013c83c808b1e3a02eca3a9074809f00247bb80af1ffe03d40458f1d20ee00046e78dd101fe10f4220844320ea41c4027809b1d5e034c375817b204206ac0ad928a813703fc0458f1d009e026c0048f7720ee110483884b1008210f483a83d9097e110c21480e5015e3ffc07a807b070e0404822810d1776264c37883f90eee41ec2ae83a4821b41d408683f91a724a94140410d80123ddc822907720e212c425f907b0af215745ea816718e1040607f808b1e3a10f483a800125ce212419d906c809f00240458f1d01fe110425f907100023ddc0578fff01ea10a421e9075013a00247bb9077096201041ec807b008a013c757904529761b1c3b891d9074a504497c40ff88da51cc0458f1d0002027a072c2fd08da02bc7ff808b1e3a41dc0048f7700f600048c49071008212c407283792041039607a817b24a617da057c089000202bc83c846d012502be072808b1e3a02bc83a80bb20ee00247bb8d49088241c425f84b1122d0396057907520ee00247bb851f08b201ec7e184f511f102ee75780d301c902be04594751e39022e83b80091eee00e404590210192061c07f800520f202bc7ff910120e212c47e1874f0a2e4a4a057c08b204200247bb8187000a02ec83b408b8116043483c800106f1022e83b80091eee01ec06f90710962022c7e186ad1ffe02bc92a408b81be41c4235808b00123ddc6e79075000a10e40c08fff034e3f0c08080fb20f231a463388ad0a2904060b9879f0112009c00d8101037e319a092c73d20f103fe08680091eee00e483b807b000203240cc81870a4232f4002842907ee03fa086ceaf018e039207fc46b0925039683b80091eee3abc019807b00c21b14009d1e71cea3f0a002c07b000a004c072810d1d5e1ee412980ff00ae04948368257263a41aa092c001055903fe1298001055a03fa086c0df0009004e002807b00123ddc01c907520ee41cc21780131d5e037e00090fa80270f9c06f4005a0ea41c400283d920ed001683a907100f600247bb907718c21b5437680cd09622eec009800481ff3abc822807b283a41b2072c3d70702000407f80e508c641d2072c47707ae002493380e481ff0f5c000843b1e02039207dc0091eee01ec00081a324da1bd409186d324ae4082073cfc301bb00247bb92710dea1b4c21a9256818b49c47e140bb80123ddc05d8eaf019e22a48809070817706d400481591f863ddc07a807b0a0a41c45dd80af97d61ba204ac0d510790146214842f077e014478e405f80123ddc03d81ab035e3f0c8108fff02f62a42023d4bb234e10c2004cfc3001241c403d804701f63ffc02f80951d5e00dc5fe8066812b011c0578001012a46b40a7902120ea017c07d8fff033641dc28b807b169a1bf4919878d0e26136c27f8be6815f000404a804701fe03f4014801b0042009c6e7846507ee441489f8125037e131478e94eb0a56144c4188449107d017e07f80fd0052002483890771b9e37441eb83d907be0432023c00920e241dc000804707ae0f8405d4047801202bc7ff80c500be3abc023922080bf4084004907120ee)) (q (ReplayFast.packedGroup 6 0x1ee15e82ea80e34b1c3e59171059e139a033c64f271d018e4fd89e104062882030c6951515017e11188aa80b70c5437f405183b636fa027c1130149012e17680aa808f19445aa8e5f093e330c1d38209033901169c2809d271609aa020c5ef1b9100e60688ddf006a25ea00fc3290785004e19791c2800b0aac10880070026001401c804127c2011482882fb0556084401c8041000e004c00293e1008a0594193801f008e38f200fd3e1008a007c2a090fd008f1954509401f8266414417b82d120b2011c31185610f4a1eec9b1801f0c41011e099905105ee0b4482c8d150ff2007e00f83f91d51011615089fe8083001c009800500722b644ef4039800a1de427a8908803f15eca5d86c50b1647ec1129042800b0014a6685c0800b00141c48013000e0aac85082fb05ee00e416890a1042241644f88a0b0402010475c81531f063f2c11f819524661c4c00f8655151501061688133019e01847e586c523ce3b4a01cc2ab00260e2485082f705a20bec099821120b227941aa902b0ed24c3c0aa86bf1f063f2c75c803f01e604b489d86cb13e2018406990e8803f1fe40c48a4c800b0e24155800505f64272002c389000e004c00f89e5055600142e090ac800b0f5c09986730faa1dac1aa9287032e1f4435f87cb0e664bac30f852708b60a5c01c825f105a035c002403981ae20e441d8005800a1b9a00fc38904220aac82b4013800e089c17b82ab0b4e0e242d3821120a22424004c4f514ed001e49184f514f500165e487830a021212000c00520420024214800120e2001c1f790750026017c839400980f60104757800707ae00247bb8033000241c41f7907501a6018c3678783002641cc22b83f120f641dc0029021090a147c83c81ab009d000600383d700123ddc0208eaf006600043638066800300247bb9077096201ec0208eaf002641cc1bd800700660f5c054907507ea41ec213904500021dc41ce842908664e7478e400780823abc003907101da001c838804100123ddc03d9077097e12c40ad88e4800f00e483a801320e6007c1a1907d08be0104757907707ce001c83c851f008d001e01c907500823abc83b83e7000e0dfc0099073001201ec260815b11c612ec028400780823abc01c907501a6004c839801f068641f422f837f00123ddc0198005204201ec000842920ee0f9c03186cf0f06121428f9079035611c49d4815b1bf6001c05840398002119424984291f8600040388f1d08ca00e402290788073010475780c700123ddc019807b034603ec9368fff0dea0604a5f401f80823abc000907b00b641d48868fc300e23c7400f80091eee03cc40680411d5e0014810801300f6000474686c523ce49bc0968b4d297a068c1688fff20de41e466580390096001c5284071888e391a02dcfc300f60104757907b07d200247bb803301a6018c36291e7000a4084000926d169a068c7ff907908e2048a020c0df20ee016c83a801320e600247bb807b20e201041bd83d9085612c41ce876f0eea1db43be8ea70b8601c41fc907b01f2137a038c0091eee41c4009907300b641d4215907709620f64038837d183d01c600484be80b7464c7e1907720e20fdc0008179208a022c0048f7701e6016c009907306f601040029021010201fc35586f500e101fe009907306f610cc0048f770962010404283a301e60014810807b03fe045403f86e8810b00247bb800520421dbc03fd1e700e339d40924047800a4084009907300123ddc03d803301a6011c03190710d9e1e0c242842900bf10bc71a8f1c809700040428ccb002635d48884045800a1cf481040398a5a1242002c045007241d406b801320e6001422e8199010200247bb807b237a3f0a022cfc30072001483a852301ae066403d8001008a41b402592330e26215a025c00924e23dda022c0091eee03cc002803920ea148c06b819900f60a740e38713246649a201ccfc3002641cc0048f7724e200e475780dd1e3a0fdc8aa4039a2761b2c00481411eed007e1f59076800b06d4009907300123ddc83b800508ae117c83a907d003e00e475780330ebe1b148f380c4807306d40099073000a115c83a800907ee00e483880091eee41dc25881b5002641cc03d8fc302b203cc8d080a71e39007e83b800900020f5c11a8eaf007241c41ef907b254a007c038403982b21412002c03920fa41dc00282351d5e004c83980af01ce3c72002c03920fa01fc837819720ee41e40099073010200247bb8001000a3abc01980cf0ebe03fc36386cb05120a4c369871520da1d1c025805f035e3c742948fff04ca41d40bd88a9156a41c2002c03920fa01fc837907720f206d4009907300123ddc0008dcf1ba2011405d809105120a4c8368747073e06bc8228fff02b203d40bd80050bfe141483d90710aba0dec52583a10eee1bc2002c0091eee41e401c907d000201fc8378045017602441498747035e3ffc0bd80f5032e41dc0da9075000a230478e80e520e1011683c847520ee06d40048f7700f6035c06480d520ea3c748368045257e09cc83d92e702b2464c0e990450af2468483884950aba36cc25888f2812341e401c907d08ea01fc837819720ee004c839808100123ddc000931b0f361b4c387804b1e3a020c048817b01263ffa048c197002641cc040931b0da61e6c387804b1e3a490c3b9807b1792) (q (ReplayFast.packedGroup 6 0x95c6d6409b93b217bc4ee4099803626ca041c11f0ca2528a03cc7f709ea20a2010c0b5044e01e401093e112a901e605a84ad167101ae3358004804302d411393e109f62822005c65100de2d546d08e5f0042179c9e783ab001619f42a3806b01fa045c84480b3111501aea6885e7041a2114016400b8042006c9e7800b1101008603c8c6700f2022405b83151cbe36845aa801b00de127c328867d004219942a6888700d60502010c07900421e7a03cc0b701ae020c04c80790a22144c0614079816e2d5422383150bd23684010801b093e14c4262809b116644ac33281d527060b0c26a807881af006c06b80b70bd201bc328844f22263d4206bc67f08a102de6d0802117262d5204dc88d098901ae0f7855501c900ee0378855004240445d44029a6520a0a011c02d058a4efa010ccc31125006e24f84b9093e006c63780150096368200ac01b002a00a4037910908e200840ce83d100461a0c340831b16da4a049b7817f036220fc2cb402387a219a424f865103de3bf497b8def0439008688484710036005401480210cd2127c3288cc3079e0f24467868106362db406b84ba8037005405b8b5500d60f3c3ec8021016e026c00d813116aa0dfc24f806b079e368432886690052005401183f307de0fc4037862f108e44cc0a8803b0d1214dc292406b8036026c00a8bd9028605aa00dc09b005219a424f8cc30bd22d5425d816d076e0e9c00d815300d60ba2011c02301062354095864a803701bc25980150052127c6c9837f0a0611c49d483c100361a045b69131250206c441f401b893e194400d848c80cf0154025401580ce53a402e86810042127c6d084b907564f4c00a918307a6364c18d80d7a50220cc902406796aa00a424f806701d902de08280290cd2127c328809b157602fc17882e90d0245e40b5409b9b42023624f8fef16aa012e00d811a8077155c467801d04e100a65aa8e5f05820afc03780291b42046c0b580b70096538a014ce5f057e0b04014837f005900a605e84ca8043008415f82c11cbe00a40448387005900a60108647057e0b0472f85e30bb6021c016837f16a900866d080210cd219f489985470bc601bc24f8651007612cc7f5858080432d5400dc4a7004202141e5801b04da03a404283f1003636bc1e7813d0582009c334809a8037021400d8027027a00a43d6811e805300a4042813d023e0eb40dc8131020a1492014c0850cd20fcc1e584a7079e131409e811f0ca2023401480f3173619a425380d681e7047409186b481af0b0431f9281251a0baa046c3cb250219440ec86b51736129c1e78382810b035c25382c1003600840138669071e1074a58808506360232042c0d7083a19a401480210036009c1c78471296203cc09e811f094e0824160808506b24bdc6b9856f076a25140378321054e4a043408e590a6d03ce25382c1005219a45b6808d80ce5282042c13d01ae107400d94b1023e129c04691a1028e008497b808505f5023606b813d023e03cc00d80210052129ca58841d04120b049c983c1128a1f3c04640f38036009c1da821481af04f4253802900360084013866900ea03cc3f48651071e0dac104847101ae19fc341868506364dbc12886031ba9035e00d80750ca219a41b58147094e0b0466082eb02c60b0432884a706d644d400d807504ce043413a80d702b5058e1ae930f01ae07620adc0cf0b5229fa086c7fd08d204320a3c4a705820b5c08e8cc081e71f04327813d003601d416080290042009c334811f076a0e3c1b5854927260e1407992ad0636375209ec027004200a476a84e882470d748a08b6c821b3a640a38fb8820b3c3417986a30cc219d4082810d1b4213a2086c6610c9a108c08f8163093e330c25c83b7279e048c6b6813d0b0603cc26241058d46198433a8f0d05e6099c0ad85b5039e1fbc330864d16aa3684082810c82b7073c0ad85f30fdd056e5d487ee82b317cc0a7ccc3039d051648584f5140d03ce0b1849f0236008407e90cd11ee221c079831b10f9050686682c5058d027e4e684ff1905027604e809f00de141a09ec423023e4ea4062413988e61842096c6ef16b60a0a094d2f71c3d049e6658372805700ac5b640458c760c542e583b50bca04640224125857604a2091c3ff225212fa08ac2270cdd03068ab87cd2746030433741138666133a086c0550846046c9d885692199041635086410c6e12e433b84ab288e005438082171b3d021632f8084814b07f4083924f0149040628580a4817f0bc405f40ff8b4e187207dc00d260100c61f08030802f218c00b40f3870e11ac9b787c281db0ec417240e98d4a1652073c04d082d03962f188d881bf0b7448f40dd801a11fa06bc66322ce44cc5aa8fb50a2211946c340d38d020c4a067c91309ea2922064c0350772123a05dd2af28be07f429c809281434b1c3e886bf0bea43d49b880a127b613ec05d40c78e12029a062c49f098902ee0d2845905120c62058c53b0fc61e842bf40af868a0c7c16d40ab84ba07349f640a986660412053c651093e0f441044077a34201dca23816e814317d42d093dc81370bec2fd4095818e383c3c740939b360292048c4290261022e1d88860810b19442d784d70a8a19d48a886810d460eec1d591ab05e902061d993d480ff003405a407d8762369c029807c8033008c00c8f63041d) (ReplayFast.packedGroup 6 0xde32782530422001c70d8dc304aa37fa016c037005a009c2c585931cca186473b4037800e00b42c58e1a805b001c01680271c2218542c98e1c805b009c30b861b0b26399a013c027079e00b2013c103004d00c600380b319fa33cc12a8cf8805b52a4013c46500aa009c1fa8e6c804f009c030805507ae00c401b800707ea0fbc70d8dc30086034403286c50d8e479c8fd86d3298e378c0268dff0072170c94c802d1cee171472d404d9b86001c70d868f0d1a07c402680eb01c2368c1418d0f1b9a0a7c0be8d82809b44941b18d65021a2d346c1402d800e0fd470d939329d610a49228d0e804f01541eb803707de010c03083f51b86001c70d80d100ca1b3435c86c70da653042bd8059006218c431a868f0d0e1a3440683c903b6064405780e1009a025c0138e5b1bc60dec14380c903c2050416880f126c200b41a6833f03f60a9404f8253239d02be6e180071c36193c347864d0d1a0a0c6878005150e03642149244812f001c70d80d1004e378c14380c905a24d841a682a50196094c6d58d0e804f18cc115822f051e009c16f815d23450186326864f19ba01842dc40558c9e19342e08cdd00aa39b2018c03100c30184327864d193d018666e8e6d079e015634786870d1a033c04b80cd00aa017e0ed8190806300c401b8cb719ba39b488680970272001c66e8e1b1b8639047398e7701a200d414481a508c2051a012c68f0c6a420c00381570c9e1934328868d004900c601b80070c9e18c431a868f0c9a194434684670062021c04480bd02ae420c2ed8515004b0094098840c806328c40038cb71c36337401b80d11c82443472780430c9e1a3c343864d1b460dcc01886cd0d7211e412980048063019401880608087017c6678043197d00de0578036813f18c434681d10ba900de01b864f0c9a1f641e78134806f04d41eb809f000e1a3c343868d07ea530466e8e1b1cda00dc0b6819128da1b140bb8d65027e099a0bbd1e71aca05446d18133032a194493780f1216905b609a83f5148d04ee3018210826b353c067810319ba025c03041038c9e193413a409f813e02bc71240cd8c9e19441f78ab2815f015c003864f0d1e19443468211020635741e284470051027e327864d1dfa084404f8c9f1c5d027e0038e050c9a194430b8e31013e02bc11383ec815f193432782750ca2062c24580af151229c41cd8a62815f193c31a868f01f20cb416d8a17015e388204fc0070d1e1a1c1b7409787d60f8472740619c960f8c736405f806e00d46db403d844e0be2003c06100be00f4003862d0c6a0ba41ad94a480c3001c2c5805f007a01841b482ed019a368c6b282670d1e1a1c346813b026a33745db819080c3001c327864d094a38ba02fc05f0c9e025c108803d000e193432880cd00c22a1c06c80b514d6027c45789b2819b023c003409f8c9e193406785c104ea061a02fc64f012e0844326805e812f00f440680070c9e193404780970b8238bc17c809f07a6513a04fc651297226ca04bc3cf000d023e327864d09490186327864d290a370a01ec0071a0608e496783cf0c9a193c00282530ca2033c2e082751c5e39946878cdd05f60f740998e4f007a090a003c64f0c9a16e400340218d0e52aca5a40118c9e194426480211161003e327864d011d001e326800702ee0184a54816d0fa21afc3e587510c621a34008809f001e343c0c585171d6a378c2e1829926c6188422d8193141a033422d8295169213fc27e80970daa1b4436d92850ef61e0c30284850caa469499d41939d6a378c119865119122ccc9eb8adb04ca09841228d0f1b862f5c06681e1060e31ac77d8d26831719444d9409f80c21944327809e830f133473640618c9e19343ec80610c6205dc3468011030e39e473b85f50c9e2a2a0c3c6310d1a05dc60b84730ba901862ce8061027239da030c59d0a76195c318865102ee1a34008829900c24e5c3e587a5030e17d43fc8375166e316423b83911692114c1328ade830f43f40fe809080c313f42ce80610f9605b2030c59d0d1a18c432b801105321e9403082650bea1fe41ba84770722114c53240618f4a193c2fa80611b7105de32880f90c1639dc2db8177030e13fc4e941878ca216dc27f860082ef17b427f817683032a1c68d417b9cca33740bd80ce80c71934327821100bf194417c8db1150e018c02f80b514d62044505417f8c9e282a0bdcb6507ba393a040d46310c602020bcc2a12885029692d80a506c905ce04c80b48197032c12d82a4804b0094245846e824b17946828093060a09041da812482df01b417c416d822a22620b5c8d122f505a6331916682cf166c29d81150fa21e442bf4165a8763b542a5857103ea15ca0b1c5ef18e9017602e8e80822b058c5aa83911b42041c00d8227022a189431192c702ca059c578855f0f561d2400d82cb1541059e0b28227258e0c5a0b2c163044e4b1c9e78a7d044e4b1c1804163844e4b1c0dd40a189d24f3c449407980f202820adc07904d1051e03c8168828701e48d8414180f21aaa09ec0790d5d04ae30d8e2882470ecc1b084ba81fb080c7ab93a281e71d7408282f481db19bc3e5917101da0b3c43d80e881db19bc3e59171255e2f72074c0f90cde1f2c8b892af01cb25cc2808bc481af13fc63b40c3993245dc64740b7a7f227b2059c0b304b2096c6f540b39b52)))) (q (q (ReplayFast.packedGroup 6 0x26c200bc10514f60064008801d002e073c273890306ee03e40524017802e0ed402e810710c22ce41b288de803b26cc02e800e8033000c0088a7d0caa00644d9801d13460d0400782b30bca030447887530fc6534c0548efb022608cc2f58d5502c613fc4e1401d869200660088a7d003a0064067401d8116369c6618107020207f4038401980221aec2d68011014a4f3c2734011816a29da007c9a518a214044d84009938613fc63a400780122472001c0070006193c34786870c9a19443468011023e003c1e78018801f30a40074011800e003c1fc800f0042054c003864f0c9a217400840198fb2017a003c64f0c9a353c13a801d001e001c70b801180061a3c343868d00bd001e06780030c9e19340138d4f04ea393c1ec8e648007193c32685dd000639bc0038e15001e004420086191cc100460018e6f000e385430b8e6c800718cc31684c5001e0084346868f0022193c10880491aba07ac4698153000e00a406d8efd109e0cc4001862d0c6a332c1758038802300440ed80190006003c1fc8e6c80330044001800f07ee076c0038e150c363982008c003001e0fe43288019023e1a34003868f004a0a0c008864f0c9a0602012c0190dde003a00cc00300220084007864f0d1e1a1c326868d02a6346c0c88a890aba0fcc6984003801e001c347868d003203dc00140199a96003a001c00f22aa003c010801902a60044012800300a20044327864d150d000e0038d1b1a4a096c0014025819e003c327864d0ca22bbc56e8111073252cc69840198022008400780070c9e1a3c32686510d1a1f3c8d08283118600bc0c040118042003c00c815501c6001c327868f0c9a1a340088025005a04b4377833705f6036422984011cd900b6010800f00320554326803c804b00840078229003100460128021001e00640aa8011055200b435940118042003c00c884f02aa001c347868d002252ac1418473067100b600783f705510096010800f0032055407185eb0d1a140c0d580250d3234f407c824712090096003868f0d1a00840078019109e038c0d5874704f605543288025005a1fac018402d916a134456f4025804a003c00c88531a750096010800f0032213c07181ab0e8e140c0aa80250bd6076c34c4025800e1a3c346827b0ca2076c70a8dbf1bf2095445a8adf021e2a8200cc6510bd600b42818033006e34f411e802d08ea001c318868f0d1a00d4043808900323ac42ed8024806b00b40198107006a00e401082ed001e01b42f58503006e34f43288ccb03f2076c0038e3b1c2a0d3c6ce4039801e01b4003868f0d0e1934056880d024d00de01a802d0042003c003868f0d0e1934406822702de332c5914035806600b428185eb0c9e033c0ed80350d32174a01ac03303b6003c003864f0c9a385473685bd22aa352c2bd85871a1636fc23e8ddc80670084007864f0d1e1a1c326868d0066033c01a81530b5a17040c84035801e1a343e78077026100ce01a8021005e34ec01983cf120900d6010802f005a003c003868f0d0e19340368033101a089c6658373015900ce010802f001e1a3c343868d07f20642017c00f0ca2054c08f402d83161a1c29940218042062a013c00f0c9e1944a594021801e193c32880211c52009c067802d07b652cc712402da682009e0078741000e38140958021803a20340108488803b193c32685c10c9a193c173400f805a009c003864f0c9a003c2bd8039003a331c6f58dcb295e489c8fd86c5005e0f5c62485c11c3500be003864f0ca2347c03280691b5a00bc019813325ee0484692401d8c9a00e4007857b005a009c003864f0d1e1a3401a821125ee094c301801d03be00dca57804d1bb20a1ca4f928523f61ce436282a5069a010c1eb8c490b823992026c04d079e033a026c64f0c9a0f5c2e08826808719440328069006604cc0908d28806f003c0138036807300e498f802703d6357402b8053005e193c1088253001e010c01b868d08a6193c328804d1a0e392469b839507ae063404a404d8c3618640268e4f0b0a3942026c35f0d8e1b4c6958d0f0b0a3442021c0071c22331c67e8e0b01de0d7a01cc00f000e00d401c808f1c3500e600380351b5a00b46e581e1198e009ca57864d001e15ec32785c107ae347c36291fb043e1614a644035801e009c01a803799aa186c30c8cdd0b0a338201ac00f005a009c01a8dd90c3618646f185851bcd00d6007864d006e00d42bd80270c9e531c38f91fb0da61b14a3683d71892170473280af06be28f47274037804e36ec30d86191b8616146e2400f805a009c003864f0c9a19442dc87d919ba386c7328de3295e0a1c30c8e7702f60f5c01b92d31cb600e46e180c91a3e0b4436693610d720d341528253001e03644d988af00c500e63278211263e094c6878e7b261607ca01bc64d0c9e1f642dc8e65000e386c30c8e77050e52bc34786870ca21a346ff803703ca00e40fe8043071a2a246dc87ab0e9201341688bad0e3a00cc0998129032101363268a11000e386c9b0834d255e10b2021c64d0c9e16e43ec8dff006e182c2e187a70462364492d817e807300dc0038e1b0c9e1a3c326868d1b8609ec38d8a8701920b4405a402d804e001c327868f0c9a1a3410c802d0b721f6475a8e1b1cca00dc01c8dc304f62a1c4f989f10c32060a01cc0070c9e1a3c34681e90275) (q (ReplayFast.packedGroup 6 0x1cdc2c38e0713e900ce05a85590cd6089c108905f0b7204543e587a50ac2150429c85671b7200bc3e886bf05a208640b58033208e1c7c91d80350bd639e407f8ea720b900d6335941e806704543e587a51b720b441104031807e0b440008231060e31ac07a815b0a7e517c24d8004805f02d411381150f962d240a2402d83fe002200ac5e90029000e00180d2804f000c13c402180060c3a00fc0031c4d007600194a08033000c866401780064f6200ac003225d004e0018e70801f0ddc0054009a58e1f543b587c921e21f2c3a8943522b604bc8f79303003e067c14880d508c23022002c00514f6002400b93ff143a00c453e832f140e005c350800f06a247143b287690a0645c435f852f22ba11dc08386210b320f34274400f940e29f4018865d065e0acc00b86a10546003c91a9375264a17e42818533036a12bc1a987430ece050c3a681a31b49003e0188a7d065e281c3f087e522e21dac8ae835303122462004c00f04cd00162748005002e19ac004800b001200462ac806a800b1644004800f000a2c3c59d889d068e07f4450866f0f961f4439986bf0022011431d80ab1539004627380058b22003c0028891137e0d1c0fe88a10cde1f2c8b88366800b00140088081002204c41058501001e23b44398122802300249e7813103fa004408a87cb0faa45c43b582cf0a02153c4808bfa80234f3c45080a510950016004866b000a0044007801511f5003e0998021019e004c00e800f198604c40fe807d002226fc59d92a90229003e0078a07003200740108013002e16440678027137e26c46c085b109a210144e0935f1af207f402789c2804f10a4503801d0062004c0108a7d019e13fc01693c3170a21dc2d8822700f231ca00ec021019e00740138cc31345009e273801d802602d41138021019e00746618262803b004c05a8a7d095a007449a81150faa1dac3e886bf0f9645c411380310b2226c400c81b3134a0b3c16594d30bd207f4158823b02c2270a00ec013016a008408a87cb22e2033c27f810b059e07f40988cc314cd004e013801d0066004c004801d161e042c0178ac10042033c00b802722ee30341018bd2803b007401a8037002606dc0178017004e002433191670ef202dc2cc83550eca1e948b885611b12281a01bc02114fa004c0db802f004e033c00b8517006e36ba00ec013036e00840678017004e45dc53e93c3065e007201bc5990b6a030c2048ae2806b004c01080cf09fe2e14661884a802700bc0138935004229f4067801722ee270432d8009130e252c2fa82a102ea004c4df89610b6a05a2017c0271232002400b8021019e45dc53e802f161e2cf40db865b0bea15f4a078325065e2c0c57c831f0cc60dc406f807a8067008406780091816086c13b402f821629f40178031036e371c5164031801228ea017c0170d4200a444740279102271401080cf1986035a012d28f04721c9a010c02114f60094503810b004e164426c8031006606dc9af8d8b262a19c411b936b1f1a07f43e587d3056e0ae4048870b0d82052436181a1005e063a019c5910012302c2d6935f03fa04c46828093076a179460685470696303a018c4d90b220094503810b001202d42d5811505c21f2c3e887d30f4a1c2c8b88b4923fe1afc3608109243207f41028091026200c40db8bb115820c7c2f48a7d119a059c607822d181900c60a5814d029200c41c9813c80631b5438287a9031e066c0b84027934604cc01281850012009c1c880310b22136453e93df22d608dc9b5935f0c4e0adc3e587d503fa1e94385876b012213fc51c8b8517a206dc1aa8353044e0c942af86c3031e057c93091af15ad00c601083ec805f205c0b8402780420fb40998025030a00242c884d914fa4f7c8b5936b26be0ac43e587d10faa07f43b58131004e16ac27f8b4914722f4456b81b7047617a418f835518ea058c3b0402789b204cc01281850b2200849af81fd07ae009a016c4ff18e1009e09884ff05aa31c2012c02107ae252c4e2859109b219c43e58793004a00644d8935f21f207f40078629096a0e441cc82d5137d009601089c50b22136433887cb22e2252c0998da116aa397c083804b22ba2582010c919002e219435081330042023407940219b42219200ec57d1679005e20d89188013005c00e8a7b022a29f43e587c90caa45c43d890f10042009c5038009137a2b842568501191e316c4d983b5093202ec51782bd063a003406e8c911925002601780090b86281c013802d004a13a2017c02f00121a940138017003a29ec08a87c921e21f2c3d88a7d0cfe0af418e8dc101ba182411988eb0a863262017c0090b86281c0138017003a29ec08a87cb22e229f432a813103fa0b2407482b1063a37040f58d7304950026503801d14f629f400b8227001204c40fe882b005e0034072402f8806270a004c003002e00b42f2887911e2002402384e88013281c0138025001100b653b8a07004e005c00e8a7b044e1de456c40298006339a013c017003613a2012c01d14f629f432a8017044e03b40fe81250261008628b801700420af419e831d001a19a46cc82eb01324fc2010c017003a29ec1138a7d0a2e4eec01080cf09a6120c02081150f9243c43e886bf09f626cc9e38975039e0d5c407849f1aa2270408380c68043053c4d9401d85de005a00cc10b021e) (ReplayFast.packedGroup 5 0x364f889e113be4ff44fa4007800e003433093070b5e15141e886890d0236848a585710ae60b4c0fa400d8cc2041400393070b5e151434486810d1636840b2857304de3fb2003c49f0436198426140039b4200045aa8067000e2aec33c83f10005002e1f380ce80130fac0674007a62602fa002c0e70145000600d803f1b42397c24f8b550cca041c1c88039000200d46618315019e001427a8033004a002c33f82c5002e3b444438085001a14e4003800922ba1974159873f0c5613941e3400b807e00dc01a800509ea00e40008b550722006c0168019001e001c00a800b006211340064015806e00fc00d8035000a13d40168019001e001c01c800116aa0e446d081070cca031400682b5059a00c400a803d05c5003e332849f0bc215340078020803300fc01b8035000a13d40128033062a006c3328b55093e397c6d08c67220210fc220867d014e153400c801f0012016c32e811b002622e42878653005e17ac0bc8030807300fc5aa83b50069006e01a803f279e00fc66180cf003600e4000853b0b3e001427a8031033a003407e8008803700fc01b801b0cfe00d400a800a803700d400284f5005a001427a803f004a330c06780390082168c00080b105b2006c0044041a79e00fa000c001151100fe00083ec807b000404d403980020e3201bc001192900d60008880806700044094031800224ea017c001131900b6000897c804b00044ee400d8002254a004c00112cd001e54780018142001c05a8037016a000409881fd044e000456c8b26800302d4000801b006202d42ac800925ee0034000831f057a01fc12281ad0945003605a800903fa003408a87cb22e24abc000801b29a5002601a80010066009401985c3001a00bc06780b5022a1f2c113800104a600241cc84ff0ac6249448887f5005a243a004ca391456003405a81150f9645c4113800104a64abc0ff8a73104a002201bc01b000100d6000801b016900ce000867d002a05ca018c0b5022a1f4435f87cb044e00042f48a0502c206ea017ccc309d1004677e88d6801b02d4000801b1345000600880b5022a1f2487887cb0f621e9411382d1069a00bc000853d0ffe1a5432a85ef281623ac6da9419034a079c31584eb0009000600280b5044e00040178ad909ea249a000c2ff005e004405a855900020bb4111800d13c604543e5917113be4af408589088003004405a802f022a1f2c3a891710f92000434a82ff0caa059c00689e313e600cc4ef8031257900ce00880b500020bfc00687370ab203642f0859328dd00062ac8011016a0364108802f022a1f2c3d282270cd6158482f85390b72199c07d80330002))) (q (ReplayFast.packedGroup 3 0x2418a9180801305640038ba8800b041415580070422045c08c849f02b219840828003000a002c3db867502a61a242628b55175211c41bf8f692216005c1a28425026e4194755800920c1002e0028119093e0564330800b00e61d8c262400b893e001433084c508e2002c8d485148017001c0ac849f0b760f440028661098a11c47588ed516aa0d0c2c18ba90b3208440018815001e004c7038137001a002c8264005822e046424f8159020e001c33081050d42459c98c8b55175200140ee8cdb0b3205441c883150a2214dc2dd8815088a4de41918017103a20bc915881a801f11c40ac84970a29002e73e800b0e45) (q (ReplayFast.packedGroup 2 0x16ec2c18082800b056400381050006001400486a11752336c014803b0a220d140154009820a001c00280090022045c08c849f0cc20f44262800b0aa2005c5aa400b893e19842628105000e0014004801107a23b541e981170232000c011834516da0074009851500de02e4978809d004d002624f81590cc2) (ReplayFast.packedGroup 0 0x27480011b42000c330800502b2001c082849f1fde0bd403a811d0f6e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37512 : (runProg 6 (evenMask 217) (s37512,get4 s37512 0) p37512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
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
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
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
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h64 h75 h78 h84 h87 h90 h99 h107 h108 h109 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s37512 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4064 u78 78),(R Z7328 u108 108),(R u1 Z3 1)⟩,⟨Z881,(R (R (R Z5076 u20 20) u84 84) u90 90),Z881,Z881⟩,⟨Z1863,Z5611,Z1863,Z1863⟩,⟨Z2839,Z6488,Z2839,Z2839⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4716,(R Z7627 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1127,(R (R Z5173 u20 20) u84 84),Z1127,Z1127⟩,⟨(R u56 Z2044 56),(R Z5773 u127 127),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3195 126),Z6720,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4883,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,(R Z5330 u90 90),Z1461,Z1461⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6064 u28 28),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3441,Z6926,Z3441,Z3441⟩⟩,⟨⟨Z657,(R Z4979 u78 78),Z657,Z657⟩,⟨(R u65 Z1692 65),Z5458,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,Z6284,Z2635,Z2635⟩,⟨Z3668,(R Z7124 u108 108),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4145 u20 20) u84 84),(R Z7413 u28 28),(R u65 Z28 65)⟩,⟨(R Z941 u20 20),(R (R Z5096 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1920,(R Z5655 u109 109),Z1920,Z1920⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),(R Z6534 u28 28),(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨Z296,(R (R Z4755 u20 20) u84 84),(R Z7695 u28 28),Z296⟩,⟨(R u56 Z1197 56),(R (R Z5207 u90 90) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 Z2117 121),(R (R Z5837 u109 109) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3302 126),(R Z6783 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z490 u90 90),(R (R (R Z4917 u20 20) u78 78) u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u126 Z1541 126),(R Z5358 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2461,Z6122,Z2461,Z2461⟩,⟨Z3501,(R Z6972 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5001 u78 78) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1736,(R Z5498 u127 127),Z1736,Z1736⟩,⟨(R u56 Z2671 56),Z6340,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3756,(R Z7163 u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4260 u90 90),Z7488,(R u1 Z44 1)⟩,⟨Z1054,(R (R Z5123 u20 20) u84 84),Z1054,Z1054⟩,⟨Z1957,Z5693,Z1957,Z1957⟩,⟨(R u121 Z2959 121),Z6594,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4795 u90 90),(R Z7783 u108 108),(R u71 Z331 71)⟩,⟨(R u121 Z1277 121),(R Z5239 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 (R u99 Z2226 99) 107),Z5976,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨Z3337,(R Z6852 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z557,(R (R Z4938 u78 78) u90 90),Z557,Z557⟩,⟨Z1591,(R (R (R Z5396 u90 90) u109 109) u127 127),Z1591,Z1591⟩,⟨(R u57 Z2516 57),Z6162,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3564,Z7026,Z3564,Z3564⟩⟩,⟨⟨Z779,(R (R Z5031 u78 78) u109 109),Z779,Z779⟩,⟨Z1761,Z5525,Z1761,Z1761⟩,⟨(R (R Z2718 u84 84) u120 120),Z6392,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3832,(R Z7213 u75 75),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4405,(R Z7535 u108 108),(R Z162 u20 20)⟩,⟨Z1103,(R (R Z5144 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u7 Z1997 7),(R (R Z5731 u109 109) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6674 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4837 u127 127),(R Z7850 u108 108),(R u71 Z364 71)⟩,⟨Z1376,(R Z5285 u109 109),Z1376,Z1376⟩,⟨(R u46 Z2297 46),Z6026,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3385,Z6893,Z3385,Z3385⟩⟩,⟨⟨Z602,(R (R Z4958 u78 78) u109 109),Z602,Z602⟩,⟨Z1640,(R Z5435 u109 109),Z1640,Z1640⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z6220 u75 75) u108 108),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3613,Z7067,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5058 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1833,(R Z5562 u109 109),Z1833,Z1833⟩,⟨(R u126 Z2806 126),Z6440,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3882,(R (R Z7287 u75 75) u108 108),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4081 u78 78),(R Z7353 u28 28),(R u1 Z7 1)⟩,⟨(R Z887 u20 20),(R (R (R Z5081 u20 20) u84 84) u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1874,(R Z5625 u109 109),Z1874,Z1874⟩,⟨(R (R Z2872 u120 120) u127 127),Z6500,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4737 u78 78),(R Z7639 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5181 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2061,(R Z5782 u127 127),Z2061,Z2061⟩,⟨(R u126 Z3201 126),(R Z6744 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z446,(R (R (R Z4904 u20 20) u78 78) u84 84),Z446,Z446⟩,⟨Z1481,(R (R Z5339 u90 90) u127 127),Z1481,Z1481⟩,⟨(R Z2423 u43 43),Z6084,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3447,Z6937,Z3447,Z3447⟩⟩,⟨⟨(R u46 Z665 46),(R Z4985 u78 78),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5467,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u99 Z2647 99),Z6294,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3691,(R Z7131 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4159 u20 20) u84 84) u109 109),(R Z7440 u108 108),(R u65 Z32 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z5104 u20 20) u84 84),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1924,Z5665,Z1924,Z1924⟩,⟨(R u57 Z2947 57),(R Z6550 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4761 u20 20) u84 84),(R Z7723 u108 108),(R u7 Z305 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5214 u109 109),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2136,Z5855,Z2136,Z2136⟩,⟨Z3318,Z6795,Z3318,Z3318⟩⟩,⟨⟨Z514,(R Z4922 u78 78),Z514,Z514⟩,⟨Z1557,(R (R Z5365 u90 90) u109 109),Z1557,Z1557⟩,⟨Z2472,(R Z6130 u28 28),Z2472,Z2472⟩,⟨Z3519,(R Z6982 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z739 71),(R Z5006 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1744,(R Z5508 u127 127),Z1744,Z1744⟩,⟨(R u56 Z2678 56),Z6354,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3780,Z7170,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4319,Z7504,(R u65 Z64 65)⟩,⟨(R Z1070 u87 87),(R (R (R Z5130 u20 20) u84 84) u109 109),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1966,Z5700,Z1966,Z1966⟩,⟨(R u121 Z2963 121),Z6610,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4800,(R Z7792 u108 108),(R u7 Z336 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5248,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2254,Z5988,Z2254,Z2254⟩,⟨Z3353,(R Z6874 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4942 u78 78) u90 90),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5418,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u121 Z2541 121),(R Z6172 u75 75),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3570,(R Z7032 u108 108),Z3570,Z3570⟩⟩,⟨⟨Z784,(R Z5040 u78 78),Z784,Z784⟩,⟨(R u107 (R u99 Z1793 99) 107),Z5537,(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6404,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3858,(R (R Z7244 u75 75) u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4421,(R Z7561 u108 108),(R Z166 u20 20)⟩,⟨Z1108,(R (R Z5150 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u71 Z2013 71),Z5741,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6688,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4845,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1391 u75 75),Z5293,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u46 Z2304 46),(R Z6036 u75 75),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3412,Z6898,Z3412,Z3412⟩⟩,⟨⟨Z618,(R (R Z4965 u78 78) u127 127),Z618,Z618⟩,⟨Z1649,(R Z5442 u127 127),Z1649,Z1649⟩,⟨Z2589,Z6234,Z2589,Z2589⟩,⟨Z3617,Z7076,Z3617,Z3617⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5062 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1837,(R Z5576 u127 127),Z1837,Z1837⟩,⟨(R u126 Z2818 126),Z6448,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z3976 u78 78),Z7295,(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4108 u78 78),Z7367,(R u1 Z15 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5086 u20 20) u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1888,(R Z5630 u109 109),Z1888,Z1888⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6514,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z268,(R (R Z4743 u78 78) u109 109),(R Z7656 u108 108),Z268⟩,⟨(R u7 Z1145 7),(R (R (R Z5189 u20 20) u84 84) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2078,(R Z5818 u109 109),Z2078,Z2078⟩,⟨(R u126 Z3208 126),(R Z6753 u75 75),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z459,(R (R (R Z4908 u20 20) u78 78) u84 84),Z459,Z459⟩,⟨Z1490,(R Z5346 u90 90),Z1490,Z1490⟩,⟨(R u107 Z2432 107),Z6098,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3470,(R Z6949 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z705,(R Z4991 u78 78),Z705,Z705⟩,⟨Z1712,(R Z5482 u109 109),Z1712,Z1712⟩,⟨(R u99 Z2656 99),Z6308,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3706,(R Z7136 u28 28),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4171 u20 20) u84 84),(R Z7457 u108 108),(R u1 Z36 1)⟩,⟨(R (R Z969 u67 67) u87 87),(R (R Z5110 u20 20) u84 84),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u46 Z1929 46),(R Z5671 u127 127),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z2951 121),(R Z6566 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4774,(R Z7739 u28 28),(R u7 Z315 7)⟩,⟨Z1235,Z5222,Z1235,Z1235⟩,⟨Z2151,(R Z5868 u127 127),Z2151,Z2151⟩,⟨Z3322,Z6818,Z3322,Z3322⟩⟩,⟨⟨(R Z519 u43 43),(R Z4926 u78 78),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1564,(R Z5376 u90 90),Z1564,Z1564⟩,⟨(R (R Z2502 u108 108) u110 110),Z6138,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3525,(R Z6996 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5013 u78 78) u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1752,(R Z5513 u109 109),Z1752,Z1752⟩,⟨Z2695,(R Z6362 u28 28),Z2695,Z2695⟩,⟨Z3803,(R Z7185 u75 75),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4340 u109 109),(R Z7512 u28 28),(R u65 Z68 65)⟩,⟨(R Z1075 u87 87),(R (R Z5134 u20 20) u84 84),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z1975 u110 110),(R Z5709 u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6626,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4809,(R Z7833 u108 108),(R u7 Z340 7)⟩,⟨Z1341,(R Z5257 u127 127),Z1341,Z1341⟩,⟨Z2258,Z6000,Z2258,Z2258⟩,⟨Z3372,Z6885,Z3372,Z3372⟩⟩,⟨⟨Z584,(R (R Z4947 u78 78) u90 90),Z584,Z584⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5423 u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z6180 u75 75),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,(R (R Z7043 u28 28) u75 75),Z3591,Z3591⟩⟩,⟨⟨Z803,(R (R Z5046 u78 78) u127 127),Z803,Z803⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z5543 u109 109),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨Z2761,(R Z6412 u28 28),Z2761,Z2761⟩,⟨Z3862,(R (R Z7261 u75 75) u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4472,(R Z7589 u28 28),(R Z189 u67 67)⟩,⟨Z1116,(R (R Z5155 u20 20) u84 84),Z1116,Z1116⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5762 u109 109),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6700 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z387,Z4861,Z387,Z387⟩,⟨Z1430,(R Z5302 u127 127),Z1430,Z1430⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6044,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3420,(R Z6905 u75 75),Z3420,Z3420⟩⟩,⟨⟨Z625,(R Z4969 u78 78),Z625,Z625⟩,⟨Z1655,Z5447,Z1655,Z1655⟩,⟨Z2607,Z6248,Z2607,Z2607⟩,⟨Z3633,(R Z7085 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5067 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1847 99),(R Z5586 u127 127),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u56 Z2828 56),Z6460,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3997,Z7301,Z3997,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4123 u20 20) u84 84),(R Z7394 u108 108),(R u65 Z20 65)⟩,⟨Z917,(R (R Z5091 u20 20) u84 84),Z917,Z917⟩,⟨Z1897,Z5643,Z1897,Z1897⟩,⟨(R u56 Z2888 56),Z6524,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z289,(R (R Z4750 u78 78) u127 127),(R Z7688 u28 28),Z289⟩,⟨Z1182,(R Z5196 u90 90),Z1182,Z1182⟩,⟨Z2083,(R Z5823 u109 109),Z2083,Z2083⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6762 u75 75),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z481,(R (R (R (R Z4913 u20 20) u78 78) u84 84) u109 109),Z481,Z481⟩,⟨Z1498,(R Z5353 u90 90),Z1498,Z1498⟩,⟨(R u46 Z2455 46),Z6112,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3491,Z6957,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z714 7),(R Z4996 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1726,(R (R Z5487 u109 109) u127 127),Z1726,Z1726⟩,⟨Z2666,Z6328,Z2666,Z2666⟩,⟨Z3729,(R Z7148 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4229,(R Z7475 u108 108),(R u1 Z40 1)⟩,⟨Z1044,(R (R Z5117 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1937,Z5688,Z1937,Z1937⟩,⟨(R u121 Z2955 121),Z6584,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4785 u90 90),(R (R Z7764 u28 28) u108 108),(R u71 Z320 71)⟩,⟨(R u57 Z1245 57),Z5228,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z5964 u75 75),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3326,Z6837,Z3326,Z3326⟩⟩,⟨⟨Z550,(R Z4933 u78 78),Z550,Z550⟩,⟨Z1577,(R (R Z5390 u90 90) u109 109),Z1577,Z1577⟩,⟨Z2507,Z6152,Z2507,Z2507⟩,⟨Z3547,(R Z7005 u108 108),Z3547,Z3547⟩⟩,⟨⟨Z771,(R Z5019 u78 78),Z771,Z771⟩,⟨Z1757,Z5519,Z1757,Z1757⟩,⟨(R (R Z2714 u84 84) u120 120),Z6380,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3823,(R Z7200 u75 75),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4372,Z7520,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R (R (R Z5140 u20 20) u84 84) u109 109),Z1082,Z1082⟩,⟨(R u7 Z1986 7),(R Z5716 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3022 57),Z6664,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4818 u109 109),(R Z7844 u108 108),(R u7 Z344 7)⟩,⟨(R Z1365 u28 28),Z5270,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2262,(R Z6016 u108 108),Z2262,Z2262⟩,⟨Z3378,Z6889,Z3378,Z3378⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R Z4953 u78 78),(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨Z1634,Z5429,Z1634,Z1634⟩,⟨Z2560,(R (R Z6196 u28 28) u75 75),Z2560,Z2560⟩,⟨Z3608,(R Z7058 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R Z807 u78 78),(R Z5052 u78 78),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1829,Z5547,Z1829,Z1829⟩,⟨Z2769,Z6430,Z2769,Z2769⟩,⟨Z3868,(R (R Z7279 u75 75) u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z194,(R Z4636 u109 109),(R Z7594 u28 28),Z194⟩,⟨Z1123,(R (R (R Z5168 u20 20) u84 84) u109 109),Z1123,Z1123⟩,⟨Z2031,(R (R Z5767 u109 109) u127 127),Z2031,Z2031⟩,⟨(R Z3121 u108 108),Z6712,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4867 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5319 u90 90) u109 109),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6054,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3427,Z6920,Z3427,Z3427⟩⟩,⟨⟨(R Z651 u109 109),(R Z4974 u78 78),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1659,Z5452,Z1659,Z1659⟩,⟨Z2612,Z6264,Z2612,Z2612⟩,⟨Z3654,(R Z7103 u108 108),Z3654,Z3654⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1854 99),Z5598,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u56 Z2833 56),(R Z6478 u108 108),(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨(R (R (R Z4052 u20 20) u78 78) u84 84),Z7308,(R (R (R Z4052 u20 20) u78 78) u84 84),(R (R (R Z4052 u20 20) u78 78) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4067 u78 78),Z7332,(R u1 Z4 1)⟩,⟨Z882,(R (R (R Z5077 u20 20) u84 84) u90 90),Z882,Z882⟩,⟨(R Z1870 u108 108),Z5613,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2840,Z6492,Z2840,Z2840⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4733 u20 20) u78 78) u84 84),(R Z7633 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1128,(R (R Z5174 u20 20) u84 84),Z1128,Z1128⟩,⟨(R u56 Z2047 56),Z5774,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3197 126),(R Z6727 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4887,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5332 u90 90) u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2401,Z6068,Z2401,Z2401⟩,⟨Z3443,(R Z6928 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u46 Z659 46),(R Z4980 u78 78),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u65 Z1694 65),Z5459,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u99 Z2642 99),Z6286,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3670,Z7126,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4147 u20 20) u84 84),(R Z7419 u108 108),(R u65 Z29 65)⟩,⟨(R Z942 u20 20),(R (R Z5098 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1921 u109 109),Z5656,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u57 Z2939 57),(R Z6536 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4756 u20 20) u84 84),(R Z7696 u28 28),(R Z297 u78 78)⟩,⟨(R u56 Z1202 56),Z5208,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 Z2119 121),Z5843,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3303 126),(R Z6789 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R (R Z4919 u20 20) u78 78) u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5361 u90 90),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2463,Z6124,Z2463,Z2463⟩,⟨Z3503,Z6976,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z723 7),(R Z5002 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1737,Z5499,Z1737,Z1737⟩,⟨(R u56 Z2672 56),Z6342,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3757,(R Z7167 u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4276 u90 90),Z7490,(R u1 Z45 1)⟩,⟨Z1056,(R (R (R Z5126 u20 20) u84 84) u127 127),Z1056,Z1056⟩,⟨Z1960,Z5696,Z1960,Z1960⟩,⟨(R u121 Z2960 121),Z6596,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),(R Z4797 u90 90),(R Z7787 u108 108),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨(R u121 Z1279 121),Z5242,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 (R u99 Z2232 99) 107),Z5980,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨Z3341,Z6855,Z3341,Z3341⟩⟩,⟨⟨Z559,(R (R Z4939 u78 78) u90 90),Z559,Z559⟩,⟨(R Z1600 u87 87),(R Z5401 u90 90),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u57 Z2518 57),Z6164,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3566,(R Z7027 u108 108),Z3566,Z3566⟩⟩,⟨⟨Z780,(R (R Z5032 u78 78) u109 109),Z780,Z780⟩,⟨Z1762,(R Z5531 u127 127),Z1762,Z1762⟩,⟨Z2719,Z6394,Z2719,Z2719⟩,⟨Z3833,(R (R Z7217 u28 28) u75 75),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z163,Z4408,Z7536,Z163⟩,⟨Z1104,(R (R Z5146 u20 20) u84 84),Z1104,Z1104⟩,⟨(R u71 Z2007 71),Z5736,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3048 121),Z6680,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4838,(R Z7851 u108 108),(R u71 Z365 71)⟩,⟨Z1378,(R Z5286 u109 109),Z1378,Z1378⟩,⟨(R u46 Z2299 46),Z6028,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3386,Z6895,Z3386,Z3386⟩⟩,⟨⟨Z605,(R Z4960 u78 78),Z605,Z605⟩,⟨Z1641,Z5437,Z1641,Z1641⟩,⟨(R Z2584 u58 58),(R Z6224 u75 75),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3614,Z7070,Z3614,Z3614⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5059 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1834,(R Z5564 u109 109),Z1834,Z1834⟩,⟨(R u126 Z2807 126),Z6442,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3883,(R (R Z7288 u75 75) u108 108),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4083 u78 78),(R (R Z7358 u28 28) u108 108),(R u1 Z10 1)⟩,⟨Z897,(R (R (R Z5082 u20 20) u84 84) u90 90),Z897,Z897⟩,⟨Z1876,(R Z5626 u109 109),Z1876,Z1876⟩,⟨(R (R (R Z2873 u87 87) u120 120) u127 127),Z6502,(R (R (R Z2873 u87 87) u120 120) u127 127),(R (R (R Z2873 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z247,(R Z4738 u78 78),Z7641,Z247⟩,⟨(R u7 Z1139 7),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2067,(R Z5785 u127 127),Z2067,Z2067⟩,⟨(R u126 Z3203 126),(R Z6748 u75 75),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z452,(R (R (R (R Z4905 u20 20) u78 78) u84 84) u90 90),Z452,Z452⟩,⟨Z1484,(R Z5340 u90 90),Z1484,Z1484⟩,⟨(R Z2424 u43 43),(R Z6086 u108 108),(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3452,Z6938,Z3452,Z3452⟩⟩,⟨⟨(R u46 Z667 46),(R Z4986 u78 78),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5469,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u99 Z2649 99),Z6296,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3692,(R Z7132 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4160 u20 20) u84 84) u109 109),Z7442,(R u65 Z33 65)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z5105 u20 20) u84 84),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1925,Z5666,Z1925,Z1925⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6552 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4762 u20 20) u84 84),(R Z7727 u108 108),(R u7 Z306 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5215,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u46 Z2141 46),(R Z5859 u127 127),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3319,Z6797,Z3319,Z3319⟩⟩,⟨⟨(R Z515 u43 43),(R Z4923 u78 78),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1558,(R (R Z5372 u90 90) u127 127),Z1558,Z1558⟩,⟨Z2488,(R Z6132 u28 28),Z2488,Z2488⟩,⟨Z3521,(R Z6988 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z740 71),(R Z5008 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1746,Z5509,Z1746,Z1746⟩,⟨Z2680,Z6356,Z2680,Z2680⟩,⟨Z3783,Z7172,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4321,Z7507,(R u65 Z65 65)⟩,⟨(R Z1072 u87 87),(R (R Z5131 u20 20) u84 84),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R Z1971 u110 110),(R Z5701 u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2964 121),(R Z6614 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4802,Z7796,(R u7 Z337 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5251,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2255,(R Z5992 u28 28),Z2255,Z2255⟩,⟨Z3355,(R Z6878 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R Z571 u28 28),(R (R (R Z4944 u78 78) u90 90) u109 109),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R Z1605 u87 87) u127 127),Z5419,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u121 Z2542 121),(R Z6174 u75 75),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3572,(R Z7033 u108 108),Z3572,Z3572⟩⟩,⟨⟨Z790,(R (R Z5041 u78 78) u127 127),Z790,Z790⟩,⟨(R u107 (R u99 Z1796 99) 107),Z5538,(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6406,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3859,(R Z7246 u75 75),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z178,Z4441,(R Z7568 u28 28),Z178⟩,⟨Z1110,(R (R Z5151 u20 20) u84 84),Z1110,Z1110⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5745,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z3071,(R Z6692 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z369 71),Z4847,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1393 u75 75),Z5296,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2306,Z6038,Z2306,Z2306⟩,⟨Z3413,Z6899,Z3413,Z3413⟩⟩,⟨⟨Z620,(R Z4966 u78 78),Z620,Z620⟩,⟨Z1650,Z5443,Z1650,Z1650⟩,⟨Z2598,Z6236,Z2598,Z2598⟩,⟨Z3619,(R Z7078 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5063 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1838,Z5577,Z1838,Z1838⟩,⟨Z2825,Z6450,Z2825,Z2825⟩,⟨(R (R Z3979 u20 20) u84 84),(R Z7297 u28 28),(R (R Z3979 u20 20) u84 84),(R (R Z3979 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4116 u78 78),(R Z7384 u108 108),(R u1 Z16 1)⟩,⟨(R Z913 u84 84),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1893,(R (R Z5631 u109 109) u127 127),Z1893,Z1893⟩,⟨(R (R Z2877 u87 87) u127 127),Z6516,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨Z269,(R Z4745 u78 78),(R Z7674 u108 108),Z269⟩,⟨(R u7 Z1146 7),(R Z5193 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2079 u120 120),(R Z5819 u109 109),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R (R Z6754 u28 28) u75 75),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z462,(R (R (R Z4909 u20 20) u78 78) u84 84),Z462,Z462⟩,⟨Z1495,(R Z5350 u90 90),Z1495,Z1495⟩,⟨(R u107 Z2434 107),Z6100,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3471,Z6950,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z707 7),(R Z4992 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1715,(R Z5483 u109 109),Z1715,Z1715⟩,⟨(R u99 Z2658 99),(R Z6312 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3708,Z7139,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4172 u20 20) u84 84),Z7458,(R u1 Z37 1)⟩,⟨Z1023,(R (R Z5111 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1931,(R Z5681 u109 109),Z1931,Z1931⟩,⟨(R u121 Z2952 121),(R Z6568 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4777,(R (R Z7755 u28 28) u108 108),(R u7 Z316 7)⟩,⟨(R u57 Z1239 57),Z5223,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2154 46),(R Z5871 u127 127),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3323,(R Z6825 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z546,(R Z4927 u78 78),Z546,Z546⟩,⟨Z1566,(R Z5377 u90 90),Z1566,Z1566⟩,⟨(R (R Z2503 u108 108) u110 110),Z6146,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3528,(R (R Z6997 u28 28) u108 108),Z3528,Z3528⟩⟩,⟨⟨(R Z754 u75 75),(R Z5014 u78 78),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1753,Z5514,Z1753,Z1753⟩,⟨Z2700,(R Z6364 u28 28),Z2700,Z2700⟩,⟨Z3805,(R Z7186 u75 75),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4356,Z7514,(R u65 Z69 65)⟩,⟨Z1076,(R (R Z5136 u20 20) u84 84),Z1076,Z1076⟩,⟨(R Z1976 u110 110),Z5710,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3018,Z6628,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z341 7),(R Z4812 u127 127),Z7834,(R u7 Z341 7)⟩,⟨Z1358,(R Z5260 u109 109),Z1358,Z1358⟩,⟨Z2259,Z6008,Z2259,Z2259⟩,⟨Z3373,Z6886,Z3373,Z3373⟩⟩,⟨⟨Z586,(R (R Z4950 u78 78) u90 90),Z586,Z586⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5425,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),(R Z6184 u75 75),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3593,(R (R Z7049 u75 75) u108 108),Z3593,Z3593⟩⟩,⟨⟨Z804,(R Z5047 u78 78),Z804,Z804⟩,⟨(R u107 (R u99 Z1808 99) 107),Z5544,(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨Z2764,Z6416,Z2764,Z2764⟩,⟨Z3863,(R Z7262 u75 75),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4524 u109 109),(R Z7591 u28 28),(R (R Z190 u67 67) u84 84)⟩,⟨Z1118,(R (R (R Z5156 u20 20) u84 84) u127 127),Z1118,Z1118⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5763 u109 109),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6702,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4862,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1439,(R Z5313 u90 90),Z1439,Z1439⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6046,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3422,(R Z6906 u75 75),Z3422,Z3422⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4971 u78 78) u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1656,Z5448,Z1656,Z1656⟩,⟨Z2608,Z6252,Z2608,Z2608⟩,⟨Z3635,(R Z7091 u108 108),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5068 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1848 99),(R Z5590 u109 109),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u56 Z2829 56),Z6464,(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z4012,(R Z7303 u108 108),Z4012,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4124 u20 20) u84 84),Z7402,(R u65 Z21 65)⟩,⟨Z935,(R (R Z5092 u20 20) u84 84),Z935,Z935⟩,⟨Z1900,(R Z5649 u127 127),Z1900,Z1900⟩,⟨(R u56 Z2897 56),Z6526,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z292,(R (R Z4751 u20 20) u84 84),(R Z7692 u28 28),Z292⟩,⟨Z1184,(R Z5197 u90 90),Z1184,Z1184⟩,⟨(R u57 Z2100 57),(R Z5830 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6765,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z4914 u20 20) u78 78) u84 84),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1499,(R (R Z5355 u90 90) u109 109),Z1499,Z1499⟩,⟨(R u46 Z2456 46),Z6114,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3495,Z6958,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z716 7),(R Z4997 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,Z5492,Z1729,Z1729⟩,⟨(R u56 Z2667 56),Z6332,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3732,Z7150,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4231,(R Z7484 u108 108),(R u1 Z41 1)⟩,⟨Z1046,(R (R (R Z5119 u20 20) u84 84) u109 109),Z1046,Z1046⟩,⟨Z1951,Z5689,Z1951,Z1951⟩,⟨(R u121 Z2956 121),(R Z6586 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4789 u90 90),(R Z7766 u28 28),(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),Z5231,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2185 u108 108) u110 110),Z5968,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3327,Z6838,Z3327,Z3327⟩⟩,⟨⟨Z551,(R Z4935 u78 78),Z551,Z551⟩,⟨Z1578,(R (R Z5391 u90 90) u109 109),Z1578,Z1578⟩,⟨(R u57 Z2509 57),(R Z6154 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3548,Z7014,Z3548,Z3548⟩⟩,⟨⟨Z772,(R (R Z5020 u78 78) u127 127),Z772,Z772⟩,⟨Z1758,(R Z5520 u127 127),Z1758,Z1758⟩,⟨(R (R Z2715 u84 84) u120 120),Z6382,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3827,(R Z7203 u75 75),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4380,(R Z7522 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R (R Z5141 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u7 Z1987 7),(R Z5725 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3029 57),Z6666,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4824,(R Z7845 u108 108),(R u71 Z361 71)⟩,⟨Z1368,Z5272,Z1368,Z1368⟩,⟨(R Z2264 u43 43),Z6020,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3380,Z6890,Z3380,Z3380⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R Z4954 u78 78),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1637,(R Z5430 u127 127),Z1637,Z1637⟩,⟨Z2570,(R Z6200 u75 75),Z2570,Z2570⟩,⟨Z3609,Z7059,Z3609,Z3609⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z5053 u78 78) u127 127),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1830,(R Z5550 u127 127),Z1830,Z1830⟩,⟨Z2770,Z6432,Z2770,Z2770⟩,⟨Z3875,(R Z7281 u75 75),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4644 u109 109),(R Z7595 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1124,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1124,Z1124⟩,⟨(R u56 Z2036 56),Z5768,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R Z3123 u108 108),Z6713,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4877 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5326 u90 90) u127 127),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6056,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3428,(R Z6922 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z653,(R Z4975 u78 78),Z653,Z653⟩,⟨(R u1 Z1666 1),(R Z5453 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,Z6272,Z2613,Z2613⟩,⟨Z3661,(R Z7108 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z859,(R (R (R Z5073 u20 20) u84 84) u90 90),Z859,Z859⟩,⟨Z1856,(R Z5600 u109 109),Z1856,Z1856⟩,⟨(R u56 Z2834 56),(R Z6480 u108 108),(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨(R Z4055 u78 78),Z7309,(R Z4055 u78 78),(R Z4055 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4068 u78 78),(R Z7339 u108 108),(R u1 Z5 1)⟩,⟨Z884,(R (R (R Z5078 u20 20) u84 84) u90 90),Z884,Z884⟩,⟨Z1871,Z5615,Z1871,Z1871⟩,⟨Z2851,(R Z6494 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4735 u78 78) u90 90),Z7635,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5177 u20 20) u84 84) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,(R Z5778 u127 127),Z2052,Z2052⟩,⟨(R u126 Z3199 126),(R Z6731 u75 75),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z436 u75 75),Z4889,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5334 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2404,Z6080,Z2404,Z2404⟩,⟨Z3445,Z6934,Z3445,Z3445⟩⟩,⟨⟨(R u46 Z661 46),(R Z4981 u78 78),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u65 Z1695 65),(R Z5465 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u99 Z2645 99),Z6288,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3689,(R Z7128 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4149 u20 20) u84 84),(R Z7430 u108 108),(R u65 Z30 65)⟩,⟨Z943,(R (R (R Z5101 u20 20) u84 84) u127 127),Z943,Z943⟩,⟨(R Z1922 u109 109),Z5659,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u57 Z2941 57),(R Z6538 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4758 u20 20) u84 84),(R Z7701 u108 108),(R Z298 u78 78)⟩,⟨(R Z1203 u20 20),Z5209,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5846 u127 127),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3306 126),Z6791,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R (R (R Z4920 u20 20) u78 78) u84 84) u127 127),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1553,(R (R Z5362 u90 90) u127 127),Z1553,Z1553⟩,⟨(R u46 Z2467 46),Z6126,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3505,(R Z6978 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5004 u78 78) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1738,(R Z5502 u127 127),Z1738,Z1738⟩,⟨Z2674,Z6348,Z2674,Z2674⟩,⟨Z3776,(R Z7168 u108 108),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4313,(R Z7491 u28 28),(R u65 Z62 65)⟩,⟨Z1058,(R (R Z5127 u20 20) u84 84),Z1058,Z1058⟩,⟨Z1962,(R Z5697 u127 127),Z1962,Z1962⟩,⟨(R u121 Z2961 121),Z6600,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z334,(R (R Z4798 u90 90) u127 127),Z7788,Z334⟩,⟨(R u121 Z1280 121),(R Z5246 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),Z5984,(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨Z3351,(R Z6859 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z561,(R (R Z4940 u78 78) u90 90),Z561,Z561⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5403 u90 90),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u121 Z2535 121),Z6166,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3568,Z7030,Z3568,Z3568⟩⟩,⟨⟨Z782,(R (R Z5034 u78 78) u109 109),Z782,Z782⟩,⟨Z1763,(R Z5534 u109 109),Z1763,Z1763⟩,⟨Z2735,Z6398,Z2735,Z2735⟩,⟨Z3835,(R Z7227 u75 75),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4416,Z7537,(R Z164 u20 20)⟩,⟨Z1105,(R (R (R Z5147 u20 20) u84 84) u127 127),Z1105,Z1105⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5737 u127 127),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6682,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4839,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1389,(R Z5288 u109 109),Z1389,Z1389⟩,⟨(R u46 Z2300 46),Z6030,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3388,Z6896,Z3388,Z3388⟩⟩,⟨⟨Z606,(R Z4962 u78 78),Z606,Z606⟩,⟨Z1643,Z5439,Z1643,Z1643⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6226 u75 75),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3615,(R Z7072 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5060 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1835,(R (R Z5565 u109 109) u127 127),Z1835,Z1835⟩,⟨(R u126 Z2815 126),Z6444,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3886,(R (R Z7289 u75 75) u108 108),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4084 u78 78),(R Z7360 u28 28),(R u1 Z12 1)⟩,⟨Z909,(R (R (R Z5083 u20 20) u84 84) u90 90),Z909,Z909⟩,⟨Z1879,(R Z5627 u109 109),Z1879,Z1879⟩,⟨(R (R Z2874 u87 87) u120 120),Z6504,(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩⟩,⟨⟨Z259,(R Z4740 u78 78),(R Z7650 u28 28),Z259⟩,⟨(R u7 Z1141 7),(R (R Z5185 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2071,(R Z5788 u127 127),Z2071,Z2071⟩,⟨(R u126 Z3204 126),(R Z6750 u75 75),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z453,(R (R (R Z4906 u20 20) u78 78) u84 84),Z453,Z453⟩,⟨Z1485,(R Z5342 u90 90),Z1485,Z1485⟩,⟨Z2425,Z6092,Z2425,Z2425⟩,⟨Z3454,Z6940,Z3454,Z3454⟩⟩,⟨⟨(R u46 Z670 46),(R Z4989 u78 78),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u65 Z1703 65),Z5471,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u99 Z2651 99),Z6300,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3696,(R (R Z7133 u28 28) u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4165 u20 20) u84 84),(R (R Z7449 u28 28) u108 108),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R (R Z5107 u20 20) u84 84) u109 109),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u46 Z1926 46),Z5668,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2949 121),(R Z6560 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4764 u20 20) u84 84),(R Z7728 u108 108),(R u7 Z308 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z5217,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u46 Z2147 46),Z5864,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3320,(R Z6802 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R Z517 u43 43),(R Z4924 u78 78),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1559,(R (R Z5374 u90 90) u109 109),Z1559,Z1559⟩,⟨Z2489,Z6134,Z2489,Z2489⟩,⟨Z3522,Z6990,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z745 71),(R Z5010 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1749,Z5510,Z1749,Z1749⟩,⟨(R u56 Z2683 56),Z6358,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3787,(R Z7179 u75 75),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4323,(R Z7508 u108 108),(R u65 Z66 65)⟩,⟨(R Z1073 u87 87),(R (R Z5132 u20 20) u84 84),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R Z1972 u110 110),(R Z5704 u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6620,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4803,(R Z7808 u108 108),(R u7 Z338 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5254,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2256,Z5996,Z2256,Z2256⟩,⟨Z3357,(R Z6879 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4945 u78 78) u90 90),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1606,Z5420,Z1606,Z1606⟩,⟨(R u121 Z2544 121),(R Z6176 u75 75),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3575,Z7034,Z3575,Z3575⟩⟩,⟨⟨Z791,(R Z5042 u78 78),Z791,Z791⟩,⟨(R u99 Z1797 99),Z5540,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2755,Z6408,Z2755,Z2755⟩,⟨Z3860,(R (R (R Z7253 u28 28) u75 75) u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z185,(R Z4467 u127 127),(R Z7578 u28 28),Z185⟩,⟨Z1113,(R (R Z5152 u20 20) u84 84),Z1113,Z1113⟩,⟨(R u71 Z2018 71),(R Z5746 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6694 u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4851 u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1426,(R Z5297 u127 127),Z1426,Z1426⟩,⟨Z2310,Z6040,Z2310,Z2310⟩,⟨Z3415,Z6900,Z3415,Z3415⟩⟩,⟨⟨Z621,(R Z4967 u78 78),Z621,Z621⟩,⟨Z1653,Z5444,Z1653,Z1653⟩,⟨Z2602,Z6240,Z2602,Z2602⟩,⟨Z3620,Z7080,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1843 u35 35),(R Z5580 u127 127),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u56 Z2826 56),Z6452,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨(R Z3988 u90 90),Z7298,(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4120 u78 78) u127 127),(R Z7388 u108 108),(R u1 Z17 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5088 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1894,Z5639,Z1894,Z1894⟩,⟨(R u56 Z2884 56),(R Z6518 u108 108),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z270,(R Z4747 u78 78),(R Z7682 u108 108),Z270⟩,⟨(R u7 Z1148 7),(R Z5194 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2080 u120 120),(R Z5821 u109 109),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3230,(R Z6755 u75 75),Z3230,Z3230⟩⟩,⟨⟨Z464,(R (R (R Z4910 u20 20) u78 78) u84 84),Z464,Z464⟩,⟨Z1496,(R (R Z5351 u90 90) u127 127),Z1496,Z1496⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6104 u75 75),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3472,Z6954,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4994 u78 78) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1723,(R Z5484 u109 109),Z1723,Z1723⟩,⟨(R u99 Z2659 99),Z6316,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3725,(R Z7141 u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4176 u20 20) u84 84),(R Z7464 u108 108),(R u1 Z38 1)⟩,⟨Z1032,(R (R (R Z5114 u20 20) u84 84) u127 127),Z1032,Z1032⟩,⟨(R u46 Z1933 46),(R Z5685 u109 109),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u121 Z2953 121),Z6572,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4783 u127 127),(R Z7757 u28 28),(R u7 Z317 7)⟩,⟨(R u57 Z1242 57),Z5224,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2160 u58 58),Z5956,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3324,Z6830,Z3324,Z3324⟩⟩,⟨⟨Z547,(R (R Z4929 u78 78) u109 109),Z547,Z547⟩,⟨Z1572,(R Z5380 u90 90),Z1572,Z1572⟩,⟨(R Z2504 u110 110),Z6148,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3545,(R Z6999 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z758,(R Z5015 u78 78),Z758,Z758⟩,⟨Z1755,Z5515,Z1755,Z1755⟩,⟨Z2706,Z6368,Z2706,Z2706⟩,⟨Z3806,(R (R Z7192 u28 28) u75 75),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4369,Z7517,(R u65 Z70 65)⟩,⟨Z1077,(R (R (R Z5137 u20 20) u84 84) u127 127),Z1077,Z1077⟩,⟨Z1977,Z5711,Z1977,Z1977⟩,⟨(R u57 Z3019 57),Z6656,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4813,(R Z7837 u108 108),(R u7 Z342 7)⟩,⟨(R Z1363 u28 28),(R Z5267 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2260,Z6010,Z2260,Z2260⟩,⟨Z3375,Z6887,Z3375,Z3375⟩⟩,⟨⟨Z589,(R (R (R Z4951 u78 78) u90 90) u127 127),Z589,Z589⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5426,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),(R Z6188 u75 75),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3594,(R Z7051 u75 75),Z3594,Z3594⟩⟩,⟨⟨(R Z805 u78 78),(R Z5049 u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5545,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2766,Z6420,Z2766,Z2766⟩,⟨Z3864,(R Z7263 u75 75),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z4548,(R Z7592 u28 28),(R (R Z191 u67 67) u84 84)⟩,⟨Z1119,(R (R (R Z5165 u20 20) u84 84) u109 109),Z1119,Z1119⟩,⟨(R u71 Z2023 71),(R Z5764 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3118 u108 108),Z6708,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u1 Z392 1),Z4864,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5314 u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6048,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3424,(R (R Z6913 u75 75) u108 108),Z3424,Z3424⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4972 u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1657,Z5449,Z1657,Z1657⟩,⟨Z2610,(R Z6256 u28 28),Z2610,Z2610⟩,⟨Z3637,Z7093,Z3637,Z3637⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5069 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1850 99),Z5594,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u56 Z2830 56),Z6472,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨(R (R (R Z4049 u20 20) u78 78) u84 84),Z7305,(R (R (R Z4049 u20 20) u78 78) u84 84),(R (R (R Z4049 u20 20) u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7407 u108 108),(R u65 Z22 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5094 u20 20) u84 84) u109 109),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1903,(R Z5652 u127 127),Z1903,Z1903⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z6530,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4752 u20 20) u84 84) u90 90),(R (R Z7693 u28 28) u108 108),(R Z294 u78 78)⟩,⟨(R u56 Z1191 56),(R (R Z5200 u90 90) u109 109),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2105 u43 43),(R (R Z5831 u109 109) u127 127),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6767,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z488 u78 78),(R (R (R Z4915 u20 20) u78 78) u84 84),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u126 Z1530 126),(R Z5356 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u46 Z2458 46),Z6116,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3498,(R Z6961 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z719 7),(R Z4998 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1734,(R Z5493 u127 127),Z1734,Z1734⟩,⟨Z2668,(R Z6334 u108 108),Z2668,Z2668⟩,⟨Z3753,Z7158,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4240,(R Z7485 u108 108),(R u1 Z42 1)⟩,⟨Z1047,(R (R Z5120 u20 20) u84 84),Z1047,Z1047⟩,⟨Z1954,Z5691,Z1954,Z1954⟩,⟨(R u121 Z2957 121),(R Z6588 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4791 u90 90) u109 109),(R Z7768 u28 28),(R u71 Z324 71)⟩,⟨(R u121 Z1274 121),(R Z5234 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2187 u110 110),Z5972,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3333,(R Z6839 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z553,(R (R Z4936 u78 78) u127 127),Z553,Z553⟩,⟨Z1580,(R (R Z5392 u90 90) u109 109),Z1580,Z1580⟩,⟨(R u57 Z2512 57),Z6158,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,Z7022,Z3550,Z3550⟩⟩,⟨⟨Z774,(R (R Z5029 u78 78) u109 109),Z774,Z774⟩,⟨Z1759,Z5522,Z1759,Z1759⟩,⟨(R Z2716 u84 84),Z6384,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3829,(R Z7204 u75 75),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4392 u109 109),(R Z7525 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5142 u20 20) u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z5728 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3031 57),Z6668,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4825 u127 127),Z7848,(R u71 Z362 71)⟩,⟨Z1369,Z5275,Z1369,Z1369⟩,⟨(R Z2265 u43 43),Z6022,(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3382,(R Z6891 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R Z597 u75 75) u108 108),(R Z4955 u78 78),(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨Z1638,Z5431,Z1638,Z1638⟩,⟨Z2576,(R Z6212 u75 75),Z2576,Z2576⟩,⟨Z3610,Z7062,Z3610,Z3610⟩⟩,⟨⟨(R Z810 u78 78),(R (R Z5056 u78 78) u127 127),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1831,(R Z5559 u109 109),Z1831,Z1831⟩,⟨Z2771,(R Z6434 u108 108),Z2771,Z2771⟩,⟨Z3880,(R (R Z7283 u75 75) u108 108),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4648 u109 109) u127 127),(R Z7596 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1125,(R (R (R (R Z5171 u20 20) u84 84) u109 109) u127 127),Z1125,Z1125⟩,⟨Z2041,Z5770,Z2041,Z2041⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6717,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4881 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1447,(R Z5327 u90 90),Z1447,Z1447⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6058,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3430,Z6923,Z3430,Z3430⟩⟩,⟨⟨Z654,(R Z4977 u78 78),Z654,Z654⟩,⟨(R u1 Z1668 1),Z5454,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2620,Z6276,Z2620,Z2620⟩,⟨Z3663,(R Z7114 u108 108),Z3663,Z3663⟩⟩,⟨⟨Z864,(R (R (R Z5074 u20 20) u84 84) u90 90),Z864,Z864⟩,⟨Z1857,Z5601,Z1857,Z1857⟩,⟨Z2836,Z6484,Z2836,Z2836⟩,⟨(R (R Z4057 u78 78) u90 90),(R Z7316 u108 108),(R (R Z4057 u78 78) u90 90),(R (R Z4057 u78 78) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4075 u78 78),(R Z7349 u108 108),(R u1 Z6 1)⟩,⟨(R Z885 u20 20),(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1873,(R Z5616 u127 127),Z1873,Z1873⟩,⟨Z2863,(R Z6496 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4736 u78 78),Z7638,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5178 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2058,Z5779,Z2058,Z2058⟩,⟨(R u126 Z3200 126),(R Z6738 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z440,Z4894,Z440,Z440⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5338 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2415,Z6082,Z2415,Z2415⟩,⟨Z3446,(R Z6936 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z663,(R (R Z4983 u78 78) u109 109),Z663,Z663⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5466,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2646,Z6292,Z2646,Z2646⟩,⟨Z3690,(R Z7129 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4152 u20 20) u84 84),(R Z7434 u28 28),(R u65 Z31 65)⟩,⟨Z958,(R (R Z5102 u20 20) u84 84),Z958,Z958⟩,⟨(R Z1923 u109 109),(R Z5664 u109 109),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u57 Z2946 57),(R Z6548 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4760 u20 20) u84 84) u109 109),(R Z7719 u108 108),(R u7 Z304 7)⟩,⟨Z1222,Z5212,Z1222,Z1222⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5852 u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3317,Z6794,Z3317,Z3317⟩⟩,⟨⟨Z499,(R (R Z4921 u78 78) u90 90),Z499,Z499⟩,⟨Z1554,(R Z5363 u90 90),Z1554,Z1554⟩,⟨(R u46 Z2469 46),Z6128,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3517,Z6980,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z733 71),(R Z5005 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1743,(R Z5505 u127 127),Z1743,Z1743⟩,⟨(R u56 Z2677 56),Z6352,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3778,(R Z7169 u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4316,(R Z7502 u28 28),(R u65 Z63 65)⟩,⟨Z1067,(R (R Z5128 u20 20) u84 84),Z1067,Z1067⟩,⟨Z1963,Z5698,Z1963,Z1963⟩,⟨(R u121 Z2962 121),Z6608,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4799,(R Z7791 u108 108),(R u7 Z335 7)⟩,⟨(R Z1282 u90 90),Z5247,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2253,Z5986,Z2253,Z2253⟩,⟨Z3352,(R Z6870 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z564,(R (R Z4941 u78 78) u90 90),Z564,Z564⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R Z5407 u90 90) u127 127),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u121 Z2538 121),Z6168,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3569,(R Z7031 u108 108),Z3569,Z3569⟩⟩,⟨⟨Z783,(R (R (R Z5035 u78 78) u109 109) u127 127),Z783,Z783⟩,⟨Z1764,Z5536,Z1764,Z1764⟩,⟨(R (R Z2740 u54 54) u61 61),Z6400,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3854,(R (R Z7234 u75 75) u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4420 u127 127),(R Z7553 u108 108),(R Z165 u20 20)⟩,⟨Z1107,(R (R (R Z5149 u20 20) u84 84) u109 109),Z1107,Z1107⟩,⟨(R u71 Z2012 71),Z5738,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3059 121),Z6686,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4842,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1390 u75 75),(R (R Z5291 u109 109) u127 127),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u46 Z2302 46),Z6032,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3390,(R Z6897 u108 108),Z3390,Z3390⟩⟩,⟨⟨Z609,(R Z4964 u78 78),Z609,Z609⟩,⟨Z1644,Z5441,Z1644,Z1644⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6232 u75 75),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3616,Z7073,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5061 u20 20) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1836,(R Z5571 u127 127),Z1836,Z1836⟩,⟨(R u126 Z2816 126),Z6446,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z3898 u78 78),(R Z7290 u75 75),(R Z3898 u78 78),(R Z3898 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4092 u78 78) u109 109),(R Z7366 u108 108),(R u1 Z13 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5084 u20 20) u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1885,(R Z5628 u109 109),Z1885,Z1885⟩,⟨(R (R (R Z2875 u87 87) u120 120) u127 127),Z6512,(R (R (R Z2875 u87 87) u120 120) u127 127),(R (R (R Z2875 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z267,(R Z4741 u78 78),(R Z7651 u28 28),Z267⟩,⟨(R u7 Z1143 7),(R (R Z5188 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2074,(R Z5817 u109 109),Z2074,Z2074⟩,⟨(R u126 Z3206 126),(R Z6752 u75 75),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z456,(R (R (R Z4907 u20 20) u78 78) u84 84),Z456,Z456⟩,⟨Z1487,(R (R Z5344 u90 90) u109 109),Z1487,Z1487⟩,⟨(R Z2427 u43 43),Z6094,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3469,(R Z6942 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4990 u78 78) u127 127),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1704 65),(R Z5472 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u99 Z2655 99),Z6304,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3703,(R Z7135 u28 28),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4168 u20 20) u84 84),Z7456,Z35⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5108 u20 20) u84 84),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1928,Z5670,Z1928,Z1928⟩,⟨(R u121 Z2950 121),(R Z6562 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4767 u20 20) u84 84) u127 127),(R Z7736 u28 28),(R u7 Z314 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5221 u127 127),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u46 Z2149 46),(R Z5865 u127 127),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3321,(R Z6808 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z518 u43 43),(R Z4925 u78 78),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1560,(R Z5375 u90 90),Z1560,Z1560⟩,⟨(R (R Z2501 u108 108) u110 110),Z6136,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3524,(R Z6992 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5011 u78 78) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1750,Z5511,Z1750,Z1750⟩,⟨Z2694,Z6360,Z2694,Z2694⟩,⟨Z3789,(R (R Z7184 u75 75) u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4328,Z7510,(R u65 Z67 65)⟩,⟨Z1074,(R (R Z5133 u20 20) u84 84),Z1074,Z1074⟩,⟨(R Z1974 u110 110),(R Z5707 u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6622,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4807,Z7817,(R u7 Z339 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5256,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2257,Z5998,Z2257,Z2257⟩,⟨Z3359,(R Z6884 u75 75),Z3359,Z3359⟩⟩,⟨⟨Z583,(R (R Z4946 u78 78) u90 90),Z583,Z583⟩,⟨Z1614,Z5421,Z1614,Z1614⟩,⟨(R u121 Z2547 121),(R Z6178 u75 75),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3589,Z7036,Z3589,Z3589⟩⟩,⟨⟨Z802,(R Z5043 u78 78),Z802,Z802⟩,⟨(R u107 (R u99 Z1799 99) 107),(R Z5541 u127 127),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨Z2758,(R Z6410 u28 28),Z2758,Z2758⟩,⟨Z3861,(R (R Z7255 u28 28) u75 75),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z4469,(R Z7588 u28 28),(R (R Z188 u67 67) u84 84)⟩,⟨Z1114,(R (R Z5153 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u71 Z2019 71),(R Z5761 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6698 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z386,(R Z4860 u109 109),Z386,Z386⟩,⟨Z1427,Z5301,Z1427,Z1427⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6042,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3417,(R Z6903 u75 75),Z3417,Z3417⟩⟩,⟨⟨Z623,(R Z4968 u78 78),Z623,Z623⟩,⟨Z1654,(R Z5446 u109 109),Z1654,Z1654⟩,⟨Z2605,Z6244,Z2605,Z2605⟩,⟨Z3632,Z7081,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5066 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1845 99),(R Z5583 u127 127),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u56 Z2827 56),(R Z6456 u28 28),(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3996,Z7299,Z3996,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4121 u20 20) u84 84),(R Z7392 u108 108),(R u1 Z18 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5089 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1895,(R Z5642 u127 127),Z1895,Z1895⟩,⟨(R u56 Z2885 56),(R Z6520 u108 108),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z271,(R Z4749 u78 78),(R Z7684 u108 108),Z271⟩,⟨(R u7 Z1149 7),(R Z5195 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2081 u120 120),(R (R Z5822 u109 109) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3231,(R (R Z6760 u75 75) u108 108),Z3231,Z3231⟩⟩,⟨⟨Z470,(R (R (R Z4911 u20 20) u78 78) u84 84),Z470,Z470⟩,⟨Z1497,(R Z5352 u90 90),Z1497,Z1497⟩,⟨Z2454,Z6108,Z2454,Z2454⟩,⟨Z3488,(R Z6955 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z713 7),(R Z4995 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1724,(R Z5486 u109 109),Z1724,Z1724⟩,⟨Z2661,Z6320,Z2661,Z2661⟩,⟨Z3727,Z7143,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4197,Z7466,(R u1 Z39 1)⟩,⟨Z1038,(R (R Z5116 u20 20) u84 84),Z1038,Z1038⟩,⟨(R u46 Z1935 46),(R (R Z5686 u109 109) u127 127),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z2954 121),Z6580,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4784 u90 90),(R (R Z7763 u28 28) u108 108),(R u71 Z318 71)⟩,⟨(R u57 Z1244 57),(R Z5227 u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2171,(R Z5962 u75 75),Z2171,Z2171⟩,⟨Z3325,(R Z6835 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z548,(R Z4930 u78 78),Z548,Z548⟩,⟨Z1574,(R (R Z5381 u90 90) u127 127),Z1574,Z1574⟩,⟨(R (R Z2506 u108 108) u110 110),Z6150,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3546,(R Z7000 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z770,(R Z5017 u78 78),Z770,Z770⟩,⟨Z1756,Z5517,Z1756,Z1756⟩,⟨(R Z2713 u120 120),Z6370,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3818,(R (R Z7198 u75 75) u108 108),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4371,(R Z7518 u108 108),(R u65 Z71 65)⟩,⟨Z1079,(R (R Z5138 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z5713,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),(R Z6660 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4816,(R Z7839 u108 108),(R u7 Z343 7)⟩,⟨(R Z1364 u28 28),(R Z5269 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2261,Z6012,Z2261,Z2261⟩,⟨Z3376,Z6888,Z3376,Z3376⟩⟩,⟨⟨(R (R Z594 u75 75) u108 108),(R Z4952 u78 78),(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨Z1633,Z5427,Z1633,Z1633⟩,⟨Z2556,(R Z6192 u75 75),Z2556,Z2556⟩,⟨Z3596,Z7056,Z3596,Z3596⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z5050 u78 78) u127 127),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1818,Z5546,Z1818,Z1818⟩,⟨Z2767,Z6428,Z2767,Z2767⟩,⟨Z3866,(R Z7270 u75 75),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R Z4557 u109 109),(R (R Z7593 u28 28) u108 108),(R (R Z192 u67 67) u84 84)⟩,⟨Z1121,(R (R (R Z5166 u20 20) u84 84) u109 109),Z1121,Z1121⟩,⟨Z2030,(R Z5766 u109 109),Z2030,Z2030⟩,⟨(R Z3120 u108 108),Z6710,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z396 1),Z4866,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5317 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6052,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3425,(R Z6915 u75 75),Z3425,Z3425⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4973 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1658,Z5450,Z1658,Z1658⟩,⟨Z2611,Z6260,Z2611,Z2611⟩,⟨Z3641,(R Z7097 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5071 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1851 99),(R Z5597 u127 127),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u56 Z2831 56),Z6476,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨(R (R (R Z4051 u20 20) u78 78) u84 84),Z7306,(R (R (R Z4051 u20 20) u78 78) u84 84),(R (R (R Z4051 u20 20) u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4131 u20 20) u84 84),Z7409,(R u65 Z23 65)⟩,⟨(R Z940 u20 20),(R (R Z5095 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1919 u109 109),Z5653,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z6532,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4754 u20 20) u84 84),(R Z7694 u28 28),(R Z295 u78 78)⟩,⟨Z1196,(R Z5206 u90 90),Z1196,Z1196⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5834 u109 109) u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6775 u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R (R Z4916 u20 20) u78 78) u84 84),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u126 Z1535 126),(R Z5357 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2459,Z6120,Z2459,Z2459⟩,⟨Z3500,(R Z6967 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z720 7),(R Z5000 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1735,Z5495,Z1735,Z1735⟩,⟨Z2669,(R Z6336 u108 108),Z2669,Z2669⟩,⟨Z3754,(R Z7159 u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4248,Z7486,(R u1 Z43 1)⟩,⟨Z1049,(R (R Z5121 u20 20) u84 84),Z1049,Z1049⟩,⟨Z1956,(R Z5692 u127 127),Z1956,Z1956⟩,⟨(R u121 Z2958 121),Z6592,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4793 u90 90),(R Z7772 u108 108),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),Z5237,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2188 u108 108) u110 110),Z5974,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3335,(R (R Z6844 u28 28) u108 108),Z3335,Z3335⟩⟩,⟨⟨Z555,(R (R Z4937 u78 78) u90 90),Z555,Z555⟩,⟨Z1582,(R (R Z5395 u90 90) u109 109),Z1582,Z1582⟩,⟨(R u57 Z2515 57),Z6160,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3563,(R Z7023 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z777,(R (R Z5030 u78 78) u109 109),Z777,Z777⟩,⟨Z1760,(R Z5524 u109 109),Z1760,Z1760⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6386 u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3830,(R (R Z7211 u75 75) u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z141,Z4404,(R Z7529 u28 28),Z141⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5143 u20 20) u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R Z5730 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3046 121),Z6672,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4828,(R Z7849 u108 108),(R u71 Z363 71)⟩,⟨Z1372,(R Z5276 u127 127),Z1372,Z1372⟩,⟨(R Z2266 u43 43),Z6024,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3384,Z6892,Z3384,Z3384⟩⟩,⟨⟨Z599,(R Z4956 u78 78),Z599,Z599⟩,⟨Z1639,Z5433,Z1639,Z1639⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6216 u75 75),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3611,(R Z7064 u108 108),Z3611,Z3611⟩⟩,⟨⟨Z811,(R (R (R Z5057 u20 20) u84 84) u90 90),Z811,Z811⟩,⟨Z1832,(R Z5560 u109 109),Z1832,Z1832⟩,⟨(R u126 Z2803 126),(R Z6436 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3881,(R Z7285 u75 75),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4667,(R Z7619 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1126,(R (R Z5172 u20 20) u84 84),Z1126,Z1126⟩,⟨(R u56 Z2042 56),Z5772,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6719,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4882 u109 109) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1458,(R Z5328 u90 90),Z1458,Z1458⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6060,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3437,Z6924,Z3437,Z3437⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4978 u78 78) u127 127),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5456 u109 109),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2634 u35 35),(R Z6280 u108 108),(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3665,(R Z7118 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z873,(R (R (R Z5075 u20 20) u84 84) u90 90),Z873,Z873⟩,⟨Z1860,(R Z5609 u109 109),Z1860,Z1860⟩,⟨Z2837,Z6486,Z2837,Z2837⟩,⟨(R (R Z4060 u78 78) u90 90),(R Z7322 u28 28),(R (R Z4060 u78 78) u90 90),(R (R Z4060 u78 78) u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37512 ok37512)
