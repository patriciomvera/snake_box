import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s31420 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981896874993221643) (lf 90117) (lf 90117)) (node (lf 11879686309) (lf 1035927976967716918) (lf 11879686309) (lf 11879686309)) (node (lf 16040714443) (lf 138001058676774) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161204) (lf 999900283486847014) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 221195) (lf 14630469672) (lf 221195) (lf 221195)) (node (lf 1107989974287311026) (lf 8265096218100487585864) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 104576584816600607743361050) (lf 138004682096720) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3293455)) (node (node (lf 116558434312338) (lf 981879283881033772) (lf 116558434312338) (lf 116558434312338)) (node (lf 106115557171377) (lf 125352782151780) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007331) (lf 74772696924168) (lf 15504007331) (lf 15504007331)) (lf 3178833)) (node (node (lf 794689) (lf 14227947604) (lf 794689) (lf 794689)) (node (lf 1646665) (lf 1103478675661520916) (lf 1646665) (lf 1646665)) (node (lf 69826438324327) (lf 6494001592850987663380) (lf 69826438324327) (lf 69826438324327)) (lf 3391869))) (node (node (node (lf 1335431) (lf 125351439925259) (lf 1335431) (lf 1335431)) (node (lf 4228243495) (lf 9150485882748046737466) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 1103489672657010736) (lf 14698586323) (lf 14698586323)) (node (lf 2056413) (lf 104465953325118) (lf 2056413) (lf 2056413))) (node (node (lf 385035) (lf 1117002666804314152) (lf 385035) (lf 385035)) (node (lf 11585104751532957909018) (lf 109959619362888) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241869901) (lf 828743704423596040) (lf 6241869901) (lf 6241869901)) (lf 3277089)) (node (node (lf 1677893641) (lf 123157516910646) (lf 1677893641) (lf 1677893641)) (node (lf 13624729795) (lf 1130500272620437512) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 666609716033650700) (lf 61029808136231) (lf 61029808136231)) (lf 3391835)) (node (node (lf 10773096719422698307588) (lf 136354743648356) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1663051) (lf 134703462531094) (lf 1663051) (lf 1663051)) (node (lf 958563) (lf 891803990382395414) (lf 958563) (lf 958563)) (lf 123154362793995))) (node (node (node (lf 10000343173) (lf 10201579544) (lf 10000343173) (lf 10000343173)) (node (lf 91880723694654925561987088) (lf 9150485886046581620800) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510330671253) (lf 16845832272) (lf 121510330671253) (lf 121510330671253)) (node (lf 14093884496544902398014) (lf 1071961172301512766) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 927837191354318982) (lf 119858310889516) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 105565801365676) (lf 1008918475173527628) (lf 105565801365676) (lf 105565801365676)) (node (lf 69825498701915) (lf 7231862342004387381256) (lf 69825498701915) (lf 69825498701915)) (lf 3309873)) (node (node (lf 120407194820755) (lf 12483280954) (lf 120407194820755) (lf 120407194820755)) (node (lf 117111478853827) (lf 1130534357481406472) (lf 117111478853827) (lf 117111478853827)) (node (lf 9076870067985174806694) (lf 693631313797922828) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457381)) (node (node (lf 56628540203047) (lf 864791191127326774) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921925) (lf 1103489671180615706) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023651) (lf 130849266401302) (lf 2023651) (lf 2023651)) (lf 12886007872))) (node (node (node (lf 1630343) (lf 8412724187497681911832) (lf 1630343) (lf 1630343)) (node (lf 12282388643) (lf 8412724209487914467392) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332377) (lf 1130525565414785092) (lf 53332287332377) (lf 53332287332377)) (lf 3547567)) (node (node (lf 1204243) (lf 7527172396562072010796) (lf 1204243) (lf 1204243)) (node (lf 105015911309487) (lf 1117009264277127252) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510288977) (lf 101164197216264) (lf 6510288977) (lf 6510288977)) (lf 3547567)) (node (node (lf 253975) (lf 126457259802696) (lf 253975) (lf 253975)) (node (lf 8412670170696942895236) (lf 1103490769752735756) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13355992207901063921738) (lf 747678904554274836) (lf 13355992207901063921738) (lf 13355992207901063921738)) (lf 3342703)) (node (node (lf 1333088032240467976) (lf 918834386655871030) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1062970472097464460) (lf 138001058660388) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007253) (lf 792723700276658212) (lf 2007253) (lf 2007253)) (lf 1106026)))) (node (node (node (node (lf 155659) (lf 1026937269984591883) (lf 155659) (lf 155659)) (node (lf 11611185293) (lf 7379562422871689527354) (lf 11611185293) (lf 11611185293)) (node (lf 1071978770998051014) (lf 1130511269750145062) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056315) (lf 891803991053746214) (lf 2056315) (lf 2056315))) (node (node (lf 81000834017446539126980612) (lf 868392) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106115288719513) (lf 954873080621727816) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610245066955) (lf 1130534363252768862) (lf 122610245066955) (lf 122610245066955)) (lf 3277079)) (node (node (lf 84022336846697872777953286) (lf 1008900882987483180) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1153027620231151800) (lf 1103458883646619656) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13134604257418382426148) (lf 1071931485487562760) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3293521)) (node (node (lf 2617548835) (lf 125358956118106) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852103) (lf 1103492969312894996) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438291503) (lf 747678907372978196) (lf 69826438291503) (lf 69826438291503)) (lf 3506557))) (node (node (node (lf 1597603) (lf 100065759117336) (lf 1597603) (lf 1597603)) (node (lf 11879702695) (lf 918836587021303866) (lf 11879702695) (lf 11879702695)) (node (lf 1728707) (lf 134701986218032) (lf 1728707) (lf 1728707)) (node (lf 2105565) (lf 107764488208452) (lf 2105565) (lf 2105565))) (node (node (lf 647215) (lf 1117009263874179112) (lf 647215) (lf 647215)) (node (lf 105016045559963) (lf 8412670172889455689804) (lf 105016045559963) (lf 105016045559963)) (node (lf 794717) (lf 738665108095549448) (lf 794717) (lf 794717)) (lf 3227943)) (node (node (lf 101715094446217) (lf 136351656640566) (lf 101715094446217) (lf 101715094446217)) (node (lf 15235375299) (lf 1130507969201946632) (lf 15235375299) (lf 15235375299)) (node (lf 16040911075) (lf 792710503452557324) (lf 16040911075) (lf 16040911075)) (lf 3539291)) (node (node (lf 94569074278532) (lf 15436071014) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979639883) (lf 16442327062) (lf 58829979639883) (lf 58829979639883)) (node (lf 974931) (lf 96762392346646) (lf 974931) (lf 974931)) (lf 1008889888475185176))) (node (node (node (lf 11074117765) (lf 9150449835259330035736) (lf 11074117765) (lf 11074117765)) (node (lf 106114751783085) (lf 8486421113790339317824) (lf 106114751783085) (lf 106114751783085)) (node (lf 9003002017000365523092) (lf 1130512370872401982) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249018049) (lf 909834882237677636) (lf 17249018049) (lf 17249018049))) (node (node (lf 3288473613) (lf 11543593004) (lf 3288473613) (lf 3288473613)) (node (lf 35738356211759) (lf 1035940072937799756) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913288357382577569822) (lf 828753600028393480) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3522871)) (node (node (lf 119857371898002) (lf 119859653066816) (lf 119857371898002) (lf 119857371898002)) (node (lf 117111747322053) (lf 137998104707084) (lf 117111747322053) (lf 117111747322053)) (node (lf 2040039) (lf 7305658327697637818380) (lf 2040039) (lf 2040039)) (lf 3408231)) (node (node (lf 88859811120685952419553286) (lf 8043681236124437119030) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388872717) (lf 1103492969715548186) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056403) (lf 855785094605422618) (lf 2056403) (lf 2056403)) (lf 14228185172))) (node (node (node (lf 40134926082057) (lf 9150611964845915668504) (lf 40134926082057) (lf 40134926082057)) (node (lf 837769598262853778) (lf 9150611986836148224064) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526963769417) (lf 138001997496390) (lf 66526963769417) (lf 66526963769417)) (lf 3227913)) (node (node (lf 10403094675) (lf 9150485875051465343020) (lf 10403094675) (lf 10403094675)) (node (lf 864796144299327646) (lf 119855224012890) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 140752589668572) (lf 855758701897170952) (lf 140752589668572) (lf 140752589668572)) (lf 3162439)) (node (node (lf 4228112411) (lf 116561923440716) (lf 4228112411) (lf 4228112411)) (node (lf 56630151028807) (lf 137998105182220) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315742797) (lf 6125012668180596998164) (lf 7315742797) (lf 7315742797)) (lf 3424627)) (node (node (lf 12550791341) (lf 8265096208204882935862) (lf 12550791341) (lf 12550791341)) (node (lf 5436465227) (lf 1130512369127571492) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 891802891542118436) (lf 8121147447) (lf 8121147447)) (lf 1032203)))) (node (node (node (node (lf 548883) (lf 1026940568519524363) (lf 548883) (lf 548883)) (node (lf 103915728511117) (lf 9150449853951027707962) (lf 103915728511117) (lf 103915728511117)) (node (lf 101553310987325458780586000) (lf 134701315129382) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007675) (lf 7305766433879904206896) (lf 1007675) (lf 1007675))) (node (node (lf 94567664820356) (lf 1116992771199516712) (lf 94567664820356) (lf 94567664820356)) (node (lf 105565532897432) (lf 8412724213885960978504) (lf 105565532897432) (lf 105565532897432)) (node (lf 9224371956933029675210) (lf 7305541231908302716936) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244315)) (node (node (lf 10256632915856606773254) (lf 1035922480751755308) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1597507) (lf 137997836271624) (lf 1597507) (lf 1597507)) (node (lf 15369789605) (lf 6051198665889813790732) (lf 15369789605) (lf 15369789605)) (lf 3424597)) (node (node (lf 15235063971) (lf 14630764634) (lf 15235063971) (lf 15235063971)) (node (lf 44535120437257) (lf 1103512760522489876) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911023) (lf 882786896731209748) (lf 16040911023) (lf 16040911023)) (lf 3408255))) (node (node (node (lf 1409359877) (lf 112160387203096) (lf 1409359877) (lf 1409359877)) (node (lf 1564847) (lf 981886980462428218) (lf 1564847) (lf 1564847)) (node (lf 1744981) (lf 1130525564072607792) (lf 1744981) (lf 1744981)) (node (lf 2007229) (lf 12348751952) (lf 2007229) (lf 2007229))) (node (node (lf 1433745) (lf 136347495776296) (lf 1433745) (lf 1433745)) (node (lf 12819325107) (lf 954875279644983372) (lf 12819325107) (lf 12819325107)) (node (lf 15101305051) (lf 891787497707847688) (lf 15101305051) (lf 15101305051)) (lf 3408169)) (node (node (lf 101165338624136) (lf 112162668904506) (lf 101165338624136) (lf 101165338624136)) (node (lf 46734412161093) (lf 1130512367248523272) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911047) (lf 76971182833676) (lf 16040911047) (lf 16040911047)) (lf 3318163)) (node (node (lf 1026915284114751620) (lf 7379535399074901999670) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416455883) (lf 134706147213334) (lf 120410416455883) (lf 120410416455883)) (node (lf 811059) (lf 909834881834975254) (lf 811059) (lf 811059)) (lf 100059182333963))) (node (node (node (lf 13221798021) (lf 900803495471939608) (lf 13221798021) (lf 13221798021)) (node (lf 12953460909) (lf 8412670166292385923136) (lf 12953460909) (lf 12953460909)) (node (lf 135254830104774) (lf 134702925807678) (lf 135254830104774) (lf 135254830104774)) (node (lf 3162371) (lf 108857557385286) (lf 3162371) (lf 3162371))) (node (node (lf 5435957257) (lf 8264961094718503436332) (lf 5435957257) (lf 5435957257)) (node (lf 69823216672799) (lf 981901275455766612) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101321375) (lf 747672310840082440) (lf 15101321375) (lf 15101321375)) (lf 3473723)) (node (node (lf 221205) (lf 12885770304) (lf 221205) (lf 221205)) (node (lf 117111478853765) (lf 747674511809495052) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876169) (lf 882806691430170636) (lf 1876169) (lf 1876169)) (lf 3391851)) (node (node (lf 1035927981061849222) (lf 900819988146356278) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114897932) (lf 137999044771866) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1728691) (lf 7453376403172240179226) (lf 1728691) (lf 1728691)) (lf 15033491552))) (node (node (node (lf 79791760605869320014209030) (lf 1026915279751708712) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11437260579116744491030) (lf 1116998269160849472) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12691792317210304249880) (lf 134703731048522) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3178765)) (node (node (lf 14161240211) (lf 8412634126500250615852) (lf 14161240211) (lf 14161240211)) (node (lf 1581121) (lf 1026943868799320160) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 882780299124572168) (lf 1859683) (lf 1859683)) (lf 3293511)) (node (node (lf 6375858207) (lf 126457528238156) (lf 6375858207) (lf 6375858207)) (node (lf 12027736546106338197510) (lf 1103512759985618956) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315497005) (lf 7305604288900155785236) (lf 7315497005) (lf 7315497005)) (lf 3424633)) (node (node (lf 12483674284) (lf 8412697182392592056374) (lf 12483674284) (lf 12483674284)) (node (lf 5302214727) (lf 134701180977188) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 7305703377987562766374) (lf 16712130791) (lf 16712130791)) (lf 102261695397899)))) (node (node (node (node (lf 1204357) (lf 1026943867054456843) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 8265042167208377647162) (lf 1433647) (lf 1433647)) (node (lf 12396644407632368042000) (lf 1130525563401519142) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 893021) (lf 96762929479728) (lf 893021) (lf 893021))) (node (node (lf 112161729912964) (lf 1116998268757737512) (lf 112161729912964) (lf 112161729912964)) (node (lf 136352328261784) (lf 9150611991234194735176) (lf 136352328261784) (lf 136352328261784)) (node (lf 9224371956382669815962) (lf 5682263782215928414216) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3490077)) (node (node (lf 48929945346069) (lf 109963377180726) (lf 48929945346069) (lf 48929945346069)) (node (lf 13356277955) (lf 1130493675550572552) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 7010429357724455305228) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178841)) (node (node (lf 1466531) (lf 136354475212896) (lf 1466531) (lf 1466531)) (node (lf 110514274869385) (lf 137999849668630) (lf 110514274869385) (lf 110514274869385)) (node (lf 1958065) (lf 81369766690836) (lf 1958065) (lf 1958065)) (lf 3539327))) (node (node (node (lf 4630618117) (lf 125354526933016) (lf 4630618117) (lf 4630618117)) (node (lf 16040583343) (lf 102263037968442) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400632900) (lf 134703463465030) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445858999802391134396) (lf 7453376422963449479230) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1695879) (lf 105564659515436) (lf 1695879) (lf 1695879)) (node (lf 9224227824150620029082) (lf 8412724216084984234060) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305037) (lf 7305604282303086018568) (lf 15101305037) (lf 15101305037)) (lf 3457325)) (node (node (lf 6107160603) (lf 125356808634426) (lf 6107160603) (lf 6107160603)) (node (lf 55531042086981) (lf 134699301928968) (lf 55531042086981) (lf 55531042086981)) (node (lf 15503777959) (lf 7010456379322219577356) (lf 15503777959) (lf 15503777959)) (lf 3514795)) (node (node (lf 56627600613411) (lf 9150422830154240180278) (lf 56627600613411) (lf 56627600613411)) (node (lf 119860593524939) (lf 1130494776270176282) (lf 119860593524939) (lf 119860593524939)) (node (lf 2007267) (lf 108857020432406) (lf 2007267) (lf 2007267)) (lf 1026915279751708683))) (node (node (node (lf 319495) (lf 8265096191712208519192) (lf 319495) (lf 319495)) (node (lf 1466419) (lf 954868682575216704) (lf 1466419) (lf 1466419)) (node (lf 16510599366) (lf 1103490773510832196) (lf 16510599366) (lf 16510599366)) (node (lf 3252619) (lf 130849266401360) (lf 3252619) (lf 3252619))) (node (node (lf 9731940489) (lf 8264979109117012951084) (lf 9731940489) (lf 9731940489)) (node (lf 106115691405487) (lf 1026937271729553492) (lf 106115691405487) (lf 106115691405487)) (node (lf 1843297) (lf 792708307113869320) (lf 1843297) (lf 1843297)) (lf 3350935)) (node (node (lf 761869) (lf 116561655005256) (lf 761869) (lf 761869)) (node (lf 125908377182341) (lf 1130500272888872972) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030211084363) (lf 891789697402585100) (lf 61030211084363) (lf 61030211084363)) (lf 3539307)) (node (node (lf 22542605918217) (lf 8043699250522946633782) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886822541) (lf 1130494776941264932) (lf 130305886822541) (lf 130305886822541)) (node (lf 958565) (lf 7305658340891777351716) (lf 958565) (lf 958565)) (lf 15435874311))) (node (node (node (lf 900799099506311300) (lf 12885426216) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105015777091751) (lf 918844282260521032) (lf 105015777091751) (lf 105015777091751)) (node (lf 50033349713947) (lf 1130534361910591562) (lf 50033349713947) (lf 50033349713947)) (lf 3162383)) (node (node (lf 117108257235091) (lf 8265096202707324796972) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115691421873) (lf 123153758896224) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504023779) (lf 8781541966586139164680) (lf 15504023779) (lf 15504023779)) (lf 3342667)) (node (node (lf 532511) (lf 119860995244116) (lf 532511) (lf 532511)) (node (lf 13893165251) (lf 1130488178797658132) (lf 13893165251) (lf 13893165251)) (node (lf 15906676941) (lf 6493992585651732906004) (lf 15906676941) (lf 15906676941)) (lf 3539321)) (node (node (lf 26941055082509) (lf 8412724203990356328502) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 1130534359360454692) (lf 7449731143) (lf 7449731143)) (node (lf 16577781943) (lf 891813892429758502) (lf 16577781943) (lf 16577781943)) (lf 918844280247222279))))) (node (node (node (node (node (lf 155653) (lf 1026932871938015243) (lf 155653) (lf 155653)) (node (lf 12685025453) (lf 1035927978309894198) (lf 12685025453) (lf 12685025453)) (node (lf 14966972615) (lf 1103486373450989606) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988264583256) (lf 1071957877524906022) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 614411) (lf 15033172008) (lf 614411) (lf 614411)) (node (lf 1107986675685277862) (lf 8412670170690432434248) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 122610379350219) (lf 134705073340504) (lf 122610379350219) (lf 122610379350219)) (lf 3326223)) (node (node (lf 954846693886673028) (lf 8412724198492798189612) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 141300197695665) (lf 1117018060370149476) (lf 141300197695665) (lf 141300197695665)) (node (lf 1035953273856082082) (lf 999873890375827464) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3211601)) (node (node (lf 6510092313) (lf 136353669906516) (lf 6510092313) (lf 6510092313)) (node (lf 44535120453701) (lf 134702523645972) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076833871) (lf 828753600833699860) (lf 61030076833871) (lf 61030076833871)) (lf 3416479))) (node (node (node (lf 1597575) (lf 125352782102539) (lf 1597575) (lf 1597575)) (node (lf 7449468967) (lf 900822188511789114) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 1130512369932877872) (lf 14295916739) (lf 14295916739)) (node (lf 2056381) (lf 104465953390654) (lf 2056381) (lf 2056381))) (node (node (lf 385031) (lf 109959619084328) (lf 385031) (lf 385031)) (node (lf 1414197357364863002) (lf 1117002667207360584) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 761947) (lf 7305577260705321746440) (lf 761947) (lf 761947)) (lf 3195173)) (node (node (lf 5972893717) (lf 125356540198966) (lf 5972893717) (lf 5972893717)) (node (lf 14161600707) (lf 134702523547656) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219142) (lf 666609716570521612) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3440987)) (node (node (lf 88255274378863047984037892) (lf 15301853284) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 50033081294923) (lf 138001997414422) (lf 50033081294923) (lf 50033081294923)) (node (lf 958547) (lf 91265370996758) (lf 958547) (lf 958547)) (lf 10201653272))) (node (node (node (lf 11074084997) (lf 837753100688637976) (lf 11074084997) (lf 11074084997)) (node (lf 11215841098488869093392) (lf 900825487046672448) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1098999269653364932) (lf 16443179096) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 14093884496544365527102) (lf 891820483728162884) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1187857) (lf 123156845821996) (lf 1187857) (lf 1187857)) (node (lf 1564735) (lf 1026932872340865100) (lf 1564735) (lf 1564735)) (node (lf 69825498701903) (lf 7305649318299359805448) (lf 69825498701903) (lf 69825498701903)) (lf 3359031)) (node (node (lf 120409073901723) (lf 109964048269376) (lf 120409073901723) (lf 120409073901723)) (node (lf 117111747289283) (lf 1103463281961631756) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892581) (lf 693631314334793740) (lf 1892581) (lf 1892581)) (lf 3506533)) (node (node (lf 88858040197222780681601030) (lf 9150449851752004452406) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921869) (lf 1130511268944838682) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023635) (lf 828753601236353050) (lf 2023635) (lf 2023635)) (lf 12885426187))) (node (node (node (lf 1122313) (lf 1008889886529028120) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 1008911876761583680) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865737) (lf 1130534361507938372) (lf 66526426865737) (lf 66526426865737)) (lf 3383707)) (node (node (lf 1543675923) (lf 7822320301741961707564) (lf 1543675923) (lf 1543675923)) (node (lf 105015911309471) (lf 9150593986731289870426) (lf 105015911309471) (lf 105015911309471)) (node (lf 12986944728738600517712) (lf 101164197281800) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178821)) (node (node (lf 516127) (lf 13422641224) (lf 516127) (lf 516127)) (node (lf 8412670172895966150788) (lf 1130512367516958732) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13355992209000575549514) (lf 101165002047508) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 3482023)) (node (node (lf 1333091880732508168) (lf 9150503894947532996662) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 8707854107422429315212) (lf 1103486373316771876) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023543) (lf 855785095276511268) (lf 2023543) (lf 2023543)) (lf 868363)))) (node (node (node (node (lf 286731) (lf 116555346771979) (lf 286731) (lf 286731)) (node (lf 12684992653) (lf 8043645209526441345082) (lf 12684992653) (lf 12684992653)) (node (lf 53331750412361) (lf 1130512369261789222) (lf 53331750412361) (lf 53331750412361)) (node (lf 1040507) (lf 891803991590617126) (lf 1040507) (lf 1040507))) (node (node (lf 112709673787525) (lf 16643981352) (lf 112709673787525) (lf 112709673787525)) (node (lf 136902151184567) (lf 8412697192288196706376) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066907) (lf 5460866824533992112136) (lf 122610245066907) (lf 122610245066907)) (lf 3293463)) (node (node (lf 10256524826167014998022) (lf 1026915280154820652) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1153027620231151792) (lf 1130480481410842632) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 107598678076771388835266596) (lf 8781650052977196253192) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342673)) (node (node (lf 11208532131) (lf 126458467762266) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453641) (lf 134700107169812) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503516619794991923246) (lf 747678907909849108) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3539325))) (node (node (node (lf 873787397950718084) (lf 102264782405656) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12819243183) (lf 8265096210403906191418) (lf 12819243183) (lf 12819243183)) (node (lf 1728659) (lf 138000521101360) (lf 1728659) (lf 1728659)) (node (lf 2105533) (lf 108863999836230) (lf 2105533) (lf 2105533))) (node (node (lf 81605370723245044590002182) (lf 119855223881768) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12685107379) (lf 8486457149184428113996) (lf 12685107379) (lf 12685107379)) (node (lf 6241820749) (lf 747672307484508168) (lf 6241820749) (lf 6241820749)) (lf 3260711)) (node (node (lf 101165338624136) (lf 12214845494) (lf 101165338624136) (lf 101165338624136)) (node (lf 8338874188302428700867) (lf 1103489669972656136) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007367) (lf 882782497342144524) (lf 15504007367) (lf 15504007367)) (lf 3162463)) (node (node (lf 125355869642914) (lf 16643981418) (lf 125355869642914) (lf 125355869642914)) (node (lf 99739700883462732043010058) (lf 16844980246) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974899) (lf 96762929217558) (lf 974899) (lf 974899)) (lf 1116976279532273688))) (node (node (node (lf 13221601413) (lf 864774699795087384) (lf 13221601413) (lf 13221601413)) (node (lf 11879702701) (lf 9150503900445091135552) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269653250196) (lf 1103492972131467326) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2105569) (lf 107758045757508) (lf 2105569) (lf 2105569))) (node (node (lf 5435957261) (lf 136350985551916) (lf 5435957261) (lf 5435957261)) (node (lf 69823350956087) (lf 1117004865827848268) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321435) (lf 7231871349203642138632) (lf 15101321435) (lf 15101321435)) (lf 3359035)) (node (node (lf 119859250970779) (lf 123158187999296) (lf 119859250970779) (lf 119859250970779)) (node (lf 125907840344261) (lf 1130488178260787212) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892553) (lf 747674509863337996) (lf 1892553) (lf 1892553)) (lf 3424615)) (node (node (lf 88859811120685952352403462) (lf 8265042165009354391606) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928551661581) (lf 1130514567479771162) (lf 59928551661581) (lf 59928551661581)) (node (lf 2056371) (lf 891813891624452122) (lf 2056371) (lf 2056371)) (lf 14227767307))) (node (node (node (lf 79790579942186610048679940) (lf 83571340296216) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1499191) (lf 1035933475868033088) (lf 1499191) (lf 1499191)) (node (lf 53332287234073) (lf 134703462678598) (lf 53332287234073) (lf 53332287234073)) (lf 3260681)) (node (node (lf 12013707411) (lf 900814491930394668) (lf 12013707411) (lf 12013707411)) (node (lf 864796144299262110) (lf 1117012562812010586) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 140752589668572) (lf 8191210127429340741640) (lf 140752589668572) (lf 140752589668572)) (lf 3211591)) (node (node (lf 6375596059) (lf 119860458373196) (lf 6375596059) (lf 6375596059)) (node (lf 12027628456416746422278) (lf 134699570364428) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7315742765) (lf 828747003763834900) (lf 7315742765) (lf 7315742765)) (lf 3252619)) (node (node (lf 12550774947) (lf 8412670160794827784246) (lf 12550774947) (lf 12550774947)) (node (lf 5436465223) (lf 1103492970386636836) (lf 5436465223) (lf 5436465223)) (node (lf 8523800679) (lf 891802892078989348) (lf 8523800679) (lf 8523800679)) (lf 1035927978913873974)))) (node (node (node (node (lf 548899) (lf 119853881704459) (lf 548899) (lf 548899)) (node (lf 103915460010125) (lf 7527172404258653405242) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396576851988690042896) (lf 137999850012710) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056411) (lf 7305793455477668479024) (lf 2056411) (lf 2056411))) (node (node (lf 112159850864772) (lf 900822184887795752) (lf 112159850864772) (lf 112159850864772)) (node (lf 136352328261814) (lf 1008916274808094792) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956933029675162) (lf 7453115184498247565320) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326235)) (node (node (lf 1253401) (lf 1116987273641803820) (lf 1253401) (lf 1253401)) (node (lf 4765294659) (lf 1103466580228128776) (lf 4765294659) (lf 4765294659)) (node (lf 125909316706469) (lf 6124985642184786214924) (lf 125909316706469) (lf 125909316706469)) (lf 3473749)) (node (node (lf 1368227) (lf 125359358771296) (lf 1368227) (lf 1368227)) (node (lf 48933166948361) (lf 137999044263958) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407076245678) (lf 891794095449096212) (lf 131407076245678) (lf 131407076245678)) (lf 3441023))) (node (node (node (lf 2483101701) (lf 116558433779736) (lf 2483101701) (lf 2483101701)) (node (lf 1958063) (lf 981886981804605498) (lf 1958063) (lf 1958063)) (node (lf 48933972369429) (lf 1130534360165761072) (lf 48933972369429) (lf 48933972369429)) (node (lf 1941725) (lf 7305793463174249873470) (lf 1941725) (lf 1941725))) (node (node (lf 1695889) (lf 136347898544168) (lf 1695889) (lf 1695889)) (node (lf 105015911276699) (lf 8412697194487219961932) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853205) (lf 74772159578120) (lf 14832853205) (lf 14832853205)) (lf 3457321)) (node (node (lf 12349284488) (lf 116560715481146) (lf 12349284488) (lf 12349284488)) (node (lf 55530505183301) (lf 1130514566271811592) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911015) (lf 6051225687487578062860) (lf 16040911015) (lf 16040911015)) (lf 3342687)) (node (node (lf 125355869642884) (lf 8043618185729653817398) (lf 125355869642884) (lf 125355869642884)) (node (lf 120410282221763) (lf 138004682096662) (lf 120410282221763) (lf 120410282221763)) (node (lf 679987) (lf 107757508788246) (lf 679987) (lf 679987)) (lf 123154362794024))) (node (node (node (lf 1105927) (lf 9150485864056349065240) (lf 1105927) (lf 1105927)) (node (lf 11879686289) (lf 8486457142587358347328) (lf 11879686289) (lf 11879686289)) (node (lf 14899888326) (lf 138001460691006) (lf 14899888326) (lf 14899888326)) (node (lf 3187075) (lf 999907975236288582) (lf 3187075) (lf 3187075))) (node (node (lf 401425) (lf 8412535047308448284716) (lf 401425) (lf 401425)) (node (lf 96111964126363120197550110) (lf 9150593983432754987092) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967070927) (lf 8191102041038283653128) (lf 14967070927) (lf 14967070927)) (lf 3522875)) (node (node (lf 221197) (lf 136352327729216) (lf 221197) (lf 221197)) (node (lf 125908377247941) (lf 1103473177566429196) (lf 125908377247941) (lf 125908377247941)) (node (lf 16711983305) (lf 909828289194442764) (lf 16711983305) (lf 16711983305)) (lf 3441003)) (node (node (lf 1035927981531652230) (lf 9150485880549023481910) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 112713566560397) (lf 1130525562596212762) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224480056518695862450) (lf 891797393983979546) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 15033171979))) (node (node (node (lf 110511187435657) (lf 1116987273641295912) (lf 110511187435657) (lf 110511187435657)) (node (lf 11437512784544503578662) (lf 7822338331533634011208) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 138002265931850) (lf 1794139) (lf 1794139)) (lf 3195149)) (node (node (lf 945853788618653843) (lf 918828889097732140) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 4362592305) (lf 9150621011627589025888) (lf 4362592305) (lf 4362592305)) (node (lf 6913040483) (lf 882780299661443080) (lf 6913040483) (lf 6913040483)) (lf 3342663)) (node (node (lf 12819095707) (lf 13691076684) (lf 12819095707) (lf 12819095707)) (node (lf 13490512067) (lf 1130534357749841932) (lf 13490512067) (lf 13490512067)) (node (lf 1941733) (lf 693635711844433940) (lf 1941733) (lf 1941733)) (lf 3449251)) (node (node (lf 12483657890) (lf 8486484158687564480566) (lf 12483657890) (lf 12483657890)) (node (lf 6375989323) (lf 1103503965503078436) (lf 6375989323) (lf 6375989323)) (node (lf 2040055) (lf 792724799788285990) (lf 2040055) (lf 2040055)) (lf 900825483422728199)))) (node (node (node (node (lf 1335429) (lf 123152416636939) (lf 1335429) (lf 1335429)) (node (lf 3288719399) (lf 8412616119798322495546) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 1103512761730449446) (lf 1728595) (lf 1728595)) (node (lf 1711434936395595868) (lf 1071953475720118320) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 253969) (lf 981894675969933352) (lf 253969) (lf 253969)) (node (lf 1531963) (lf 1026930674659786824) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 6051198663690790535176) (lf 1810525) (lf 1810525)) (lf 3522845)) (node (node (lf 1677910025) (lf 112162400469046) (lf 1677910025) (lf 1677910025)) (node (lf 13624713411) (lf 1103473177297993736) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 7231790286609372577804) (lf 1892455) (lf 1892455)) (lf 3227993)) (node (node (lf 1859747) (lf 15033417824) (lf 1859747) (lf 1859747)) (node (lf 13490512009) (lf 138000520839190) (lf 13490512009) (lf 13490512009)) (node (lf 1941681) (lf 999880487445659668) (lf 1941681) (lf 1941681)) (lf 83571943604235))) (node (node (node (lf 4630683653) (lf 126454038577176) (lf 4630683653) (lf 4630683653)) (node (lf 1450033) (lf 1116994970625966138) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632852) (lf 138001998348358) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826438225983) (lf 891817185193279550) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1433759) (lf 109962706092076) (lf 1433759) (lf 1433759)) (node (lf 12953559227) (lf 8486511192379956658252) (lf 12953559227) (lf 12953559227)) (node (lf 14832804045) (lf 693629115311538184) (lf 14832804045) (lf 14832804045)) (lf 3522861)) (node (node (lf 6107127827) (lf 126456320278586) (lf 6107127827) (lf 6107127827)) (node (lf 97926090784102505085681668) (lf 137997836812296) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 127008828350631) (lf 7231817308207136849932) (lf 127008828350631) (lf 127008828350631)) (lf 3375461)) (node (node (lf 30239724216359) (lf 7379562420672666271798) (lf 30239724216359) (lf 30239724216359)) (node (lf 119860459299010) (lf 1130500273828397082) (lf 119860459299010) (lf 119860459299010)) (node (lf 2007251) (lf 108857557303318) (lf 2007251) (lf 2007251)) (lf 94565113888779))) (node (node (node (lf 581639) (lf 954846691000483864) (lf 581639) (lf 581639)) (node (lf 3959873587) (lf 8265123235300205346880) (lf 3959873587) (lf 3959873587)) (node (lf 135254830104774) (lf 1103492972534120516) (lf 135254830104774) (lf 135254830104774)) (lf 3318163)) (node (node (lf 11879456909) (lf 837764095804915756) (lf 11879456909) (lf 11879456909)) (node (lf 106115691405471) (lf 1035944470984310868) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690018385) (lf 855785093397463048) (lf 53332690018385) (lf 53332690018385)) (lf 3408193)) (node (node (lf 1279072873453092876) (lf 119860189937736) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 8412670172896167502018) (lf 134702523580428) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 109412288176133265261609034) (lf 891789697939456012) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3244399)) (node (node (lf 26940786663433) (lf 8265060179407863906358) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062970472097464516) (lf 1103478676735262756) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 958549) (lf 747687704002871332) (lf 958549) (lf 958549)) (lf 15436144742))) (node (node (node (lf 900803497552822404) (lf 13422362664) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 135802102669479) (lf 9150503904843137646664) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961290) (lf 16442392656) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3211535)) (node (node (lf 117108257235077) (lf 954857686116761644) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115691389105) (lf 1117015861346893920) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789635) (lf 909801896888844296) (lf 15369789635) (lf 15369789635)) (lf 3391821)) (node (node (lf 532505) (lf 123159530176596) (lf 532505) (lf 532505)) (node (lf 15503777987) (lf 1103472078591655956) (lf 15503777987) (lf 15503777987)) (node (lf 15906676909) (lf 7231862348601457147924) (lf 15906676909) (lf 15906676909)) (lf 3187075)) (node (node (lf 59926672416805) (lf 9150593966940080570422) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449862223) (lf 1103478676869480486) (lf 7449862223) (lf 7449862223)) (node (lf 2023607) (lf 909828290939273254) (lf 2023607) (lf 2023607)) (lf 954873081225707592))))) (node (node (node (node (node (lf 286725) (lf 112157300195339) (lf 286725) (lf 286725)) (node (lf 11879686285) (lf 100064014712886) (lf 11879686285) (lf 11879686285)) (node (lf 16040714439) (lf 1130507971215212582) (lf 16040714439) (lf 16040714439)) (node (lf 206716307144792) (lf 882796791798988838) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1155085) (lf 15301640232) (lf 1155085) (lf 1155085)) (node (lf 1107989974287311014) (lf 954873079279550536) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 122610379350171) (lf 138003608223832) (lf 122610379350171) (lf 122610379350171)) (lf 3162391)) (node (node (lf 116558232961156) (lf 1008900881645305900) (lf 116558232961156) (lf 116558232961156)) (node (lf 869299194305118384) (lf 136347898544234) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876069) (lf 1071931485487497224) (lf 1876069) (lf 1876069)) (lf 3244369)) (node (node (lf 10625756967207314849808) (lf 14228111444) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 48933166964805) (lf 101165002874900) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438324303) (lf 7231871355800711905300) (lf 69826438324303) (lf 69826438324303)) (lf 3441021))) (node (node (node (lf 1335443) (lf 10200875032) (lf 1335443) (lf 1335443)) (node (lf 7449600047) (lf 8486421110491804434490) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 1103492971191943216) (lf 14295916691) (lf 14295916691)) (node (lf 2105589) (lf 891820490707484740) (lf 2105589) (lf 2105589))) (node (node (lf 385055) (lf 1026932871938015272) (lf 385055) (lf 385055)) (node (lf 1414197357163462682) (lf 8043735291414593568844) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 6510321749) (lf 666607517010395144) (lf 6510321749) (lf 6510321749)) (lf 3162407)) (node (node (lf 48929945329673) (lf 126456051843126) (lf 48929945329673) (lf 48929945329673)) (node (lf 15235342531) (lf 138001058430984) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012121219110) (lf 8191020978444014092300) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3473755)) (node (node (lf 125905692565667) (lf 15435907174) (lf 125905692565667) (lf 125905692565667)) (node (lf 50032947060803) (lf 134703730999318) (lf 50032947060803) (lf 50032947060803)) (node (lf 1007735) (lf 882802288551657494) (lf 1007735) (lf 1007735)) (lf 864774695634010119))) (node (node (node (lf 13221568645) (lf 8412580072309605793816) (lf 13221568645) (lf 13221568645)) (node (lf 11215908654132681342992) (lf 7822338327135587500096) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1098999269653364884) (lf 138004682702958) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2105593) (lf 891820484265033796) (lf 2105593) (lf 2105593))) (node (node (lf 1140957193) (lf 125355869110316) (lf 1140957193) (lf 1140957193)) (node (lf 35738356244535) (lf 9150611993433217990732) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913153249393756454942) (lf 738665111048454152) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3408183)) (node (node (lf 120409073868947) (lf 112163071557696) (lf 120409073868947) (lf 120409073868947)) (node (lf 125907840311491) (lf 1130484879725854732) (lf 125907840311491) (lf 125907840311491)) (node (lf 16711999717) (lf 7305649320498383061004) (lf 16711999717) (lf 16711999717)) (lf 3539301)) (node (node (lf 88859811084653856798556166) (lf 7527172402059630149686) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 42336231399437) (lf 1103490770692259866) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 7305658335394219212826) (lf 2023603) (lf 2023603)) (lf 13422878792))) (node (node (node (lf 22541666230281) (lf 9150593950447406153752) (lf 22541666230281) (lf 22541666230281)) (node (lf 12550824099) (lf 9150593972437638709312) (lf 12550824099) (lf 12550824099)) (node (lf 48933972287513) (lf 1130514570432561222) (lf 48933972287513) (lf 48933972287513)) (lf 3178761)) (node (node (lf 1812127763) (lf 8265042159511796252716) (lf 1812127763) (lf 1812127763)) (node (lf 7084410014100092207262) (lf 1008926171754922074) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 140752589668572) (lf 7305766411889671651336) (lf 140752589668572) (lf 140752589668572)) (lf 3195205)) (node (node (lf 778271) (lf 136352864600136) (lf 778271) (lf 778271)) (node (lf 8412670172896167501956) (lf 1130514566540247052) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1941613) (lf 81369766215700) (lf 1941613) (lf 1941613)) (lf 3359091)) (node (node (lf 1333091880732491784) (lf 918834387998048310) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1062970472097415308) (lf 1130507971080994852) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8523817079) (lf 101166076264484) (lf 8523817079) (lf 8523817079)) (lf 16644104312)))) (node (node (node (node (lf 548875) (lf 1117009264881107028) (lf 548875) (lf 548875)) (node (lf 103915728511141) (lf 8486367067296275890234) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750395977) (lf 1103492970520854566) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007723) (lf 91265371340838) (lf 1007723) (lf 1007723))) (node (node (lf 112711552868493) (lf 1032232) (lf 112711552868493) (lf 112711552868493)) (node (lf 136901614297241) (lf 9150566955237920948296) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245001371) (lf 5682227753418909384712) (lf 122610245001371) (lf 122610245001371)) (lf 3326231)) (node (node (lf 10256632912558071889926) (lf 9150611975841031946284) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1153027620231119024) (lf 1103463281693196296) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 13134604257418382180388) (lf 666609712141336588) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3375445)) (node (node (lf 1351843) (lf 14630600794) (lf 1351843) (lf 1351843)) (node (lf 48933166964745) (lf 134700107235348) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503584176538181550126) (lf 792714904183635988) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3359103))) (node (node (node (lf 1089541) (lf 105563317338136) (lf 1089541) (lf 1089541)) (node (lf 16040468655) (lf 8412670162993851039802) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 134701986283568) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 108863999901766) (lf 2007277) (lf 2007277))) (node (node (lf 1187975) (lf 1026943867054456872) (lf 1187975) (lf 1187975)) (node (lf 103916399648923) (lf 954875278302806092) (lf 103916399648923) (lf 103916399648923)) (node (lf 761941) (lf 792708304429301768) (lf 761941) (lf 761941)) (lf 3309863)) (node (node (lf 10268868744) (lf 105565599039546) (lf 10268868744) (lf 10268868744)) (node (lf 1613893) (lf 1130511267736879112) (lf 1613893) (lf 1613893)) (node (lf 15504007335) (lf 891789696731103244) (lf 15504007335) (lf 15504007335)) (lf 3244383)) (node (node (lf 1026915284114751620) (lf 1032298) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291179273090748661770) (lf 16442392598) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1007715) (lf 12348751894) (lf 1007715) (lf 1007715)) (lf 327691))) (node (node (node (lf 11074183301) (lf 7822320290746845429784) (lf 11074183301) (lf 11074183301)) (node (lf 12953460911) (lf 8043735284817523802176) (lf 12953460911) (lf 12953460911)) (node (lf 14967005383) (lf 1130514569895690302) (lf 14967005383) (lf 14967005383)) (node (lf 2105537) (lf 999906875724660804) (lf 2105537) (lf 2105537))) (node (node (lf 139273) (lf 11543756844) (lf 139273) (lf 139273)) (node (lf 69823216705591) (lf 112158642618444) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025195679) (lf 7305658325498614562824) (lf 123710025195679) (lf 123710025195679)) (lf 3391803)) (node (node (lf 119859250946194) (lf 125357211287616) (lf 119859250946194) (lf 119859250946194)) (node (lf 112713432342661) (lf 1103472078054785036) (lf 112713432342661) (lf 112713432342661)) (node (lf 16711999689) (lf 7305703363693911605260) (lf 16711999689) (lf 16711999689)) (lf 3457383)) (node (node (lf 819750800901554310) (lf 8412616117599299239990) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344827939109294114947140) (lf 137999044706330) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1859795) (lf 7305793443383040573466) (lf 1859795) (lf 1859795)) (lf 14630469643))) (node (node (node (lf 79791760533807327459983364) (lf 11543085096) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 34638307680295) (lf 1116998268758081600) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769369) (lf 1130525565549002822) (lf 66526963769369) (lf 66526963769369)) (lf 3293449)) (node (node (lf 14161191059) (lf 7822338316140471222316) (lf 14161191059) (lf 14161191059)) (node (lf 864796144030826654) (lf 8486529217773582450784) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 17181712606) (lf 7305793433487435923464) (lf 17181712606) (lf 17181712606)) (lf 3227975)) (node (node (lf 4228112407) (lf 123158993305676) (lf 4228112407) (lf 4228112407)) (node (lf 98531217785703672605851654) (lf 1103503963892465676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693645) (lf 7010456383720266088468) (lf 7315693645) (lf 7315693645)) (lf 3375481)) (node (node (lf 102266259734690) (lf 8486457137089800208438) (lf 102266259734690) (lf 102266259734690)) (node (lf 6376005711) (lf 1130514568150859812) (lf 6376005711) (lf 6376005711)) (node (lf 8523800631) (lf 90165859713060) (lf 8523800631) (lf 8523800631)) (lf 981886979388424203)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119855828156506) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 7822320309438543102010) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396644407632502292496) (lf 134701315194918) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056379) (lf 7453376415266868084784) (lf 2056379) (lf 2056379))) (node (node (lf 918828891648401540) (lf 981886979388424232) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 136351858475160) (lf 9150593976835685220424) (lf 136351858475160) (lf 136351858475160)) (node (lf 9224371956933029609626) (lf 630578719991365640) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3375389)) (node (node (lf 1677910037) (lf 94566456573996) (lf 1677910037) (lf 1677910037)) (node (lf 5033730115) (lf 1130488177992351752) (lf 5033730115) (lf 5033730115)) (node (lf 15906676933) (lf 6493920523659648335884) (lf 15906676933) (lf 15906676933)) (lf 3490133)) (node (node (lf 12013854883) (lf 126458870415456) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852041) (lf 134701180551190) (lf 48933703852041) (lf 48933703852041)) (node (lf 1958125) (lf 891794095985967124) (lf 1958125) (lf 1958125)) (lf 3473791))) (node (node (node (lf 4630585349) (lf 119856968712216) (lf 4630585349) (lf 4630585349)) (node (lf 12819226791) (lf 1008908579568877626) (lf 12819226791) (lf 12819226791)) (node (lf 51133264076821) (lf 134702926594110) (lf 51133264076821) (lf 51133264076821)) (node (lf 1941693) (lf 882809985938522174) (lf 1941693) (lf 1941693))) (node (node (lf 1302663) (lf 100067101294636) (lf 1302663) (lf 1302663)) (node (lf 12819325083) (lf 9150566957436944203852) (lf 12819325083) (lf 12819325083)) (node (lf 14832853197) (lf 74772696449032) (lf 14832853197) (lf 14832853197)) (lf 3522857)) (node (node (lf 101165338624136) (lf 119859250413626) (lf 101165338624136) (lf 101165338624136)) (node (lf 55531042054213) (lf 134699301863432) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577781959) (lf 6125012663782550487052) (lf 16577781959) (lf 16577781959)) (lf 3440993)) (node (node (lf 1368103) (lf 8486340043499488362550) (lf 1368103) (lf 1368103)) (node (lf 981897982156300482) (lf 1103472078994309146) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 111830139851395718072385586) (lf 107758045659158) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 126450682626059))) (node (node (node (lf 73735) (lf 900803496814116888) (lf 73735) (lf 73735)) (node (lf 12953460881) (lf 954868681233039424) (lf 12953460881) (lf 12953460881)) (node (lf 16510599378) (lf 1130525565012131902) (lf 16510599378) (lf 16510599378)) (node (lf 3195139) (lf 1071965570347958342) (lf 3195139) (lf 3195139))) (node (node (lf 663569) (lf 819749697295401004) (lf 663569) (lf 663569)) (node (lf 96114251527134608856825886) (lf 1008922873220038740) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 14967070879) (lf 828759097586614280) (lf 14967070879) (lf 14967070879)) (lf 3244351)) (node (node (lf 1812111373) (lf 12885934144) (lf 1812111373) (lf 1812111373)) (node (lf 117111747289221) (lf 1130494775330652172) (lf 117111747289221) (lf 117111747289221)) (node (lf 2040009) (lf 101164465651724) (lf 2040009) (lf 2040009)) (lf 3457387)) (node (node (lf 8486322024707295297670) (lf 900819989488533558) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793849485) (lf 1130534358689366042) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007157) (lf 891797394520850458) (lf 2007157) (lf 2007157)) (lf 15301927012))) (node (node (node (lf 684626317392527492) (lf 12214255656) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11437512784544503480342) (lf 8043699260418551283784) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 51133398212635) (lf 134703731114058) (lf 51133398212635) (lf 51133398212635)) (lf 3244301)) (node (node (lf 1220629) (lf 9150503889449974857772) (lf 1220629) (lf 1220629)) (node (lf 175926223028272) (lf 1035951068054077536) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181475939) (lf 891787498379329544) (lf 7181475939) (lf 7181475939)) (lf 3162443)) (node (node (lf 14966579355) (lf 136353133035596) (lf 14966579355) (lf 14966579355)) (node (lf 13893181639) (lf 134700106694676) (lf 13893181639) (lf 13893181639)) (node (lf 1941709) (lf 693635712381304852) (lf 1941709) (lf 1941709)) (lf 3473785)) (node (node (lf 12483674274) (lf 981884781439172662) (lf 12483674274) (lf 12483674274)) (node (lf 7449731147) (lf 1130525563267301412) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 855785095410728998) (lf 16712130743) (lf 16712130743)) (lf 981890277923356683)))) (node (node (node (node (lf 1597573) (lf 1117015861950873696) (lf 1597573) (lf 1597573)) (node (lf 4228259887) (lf 8486403096093294919738) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 1130534359494672422) (lf 6107603027) (lf 6107603027)) (node (lf 2105595) (lf 882809992917844030) (lf 2105595) (lf 2105595))) (node (node (lf 647185) (lf 1008916274136809512) (lf 647185) (lf 647185)) (node (lf 34638576115739) (lf 1035937873914544200) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510321755) (lf 6124985639985762959368) (lf 6510321755) (lf 6510321755)) (lf 3178785)) (node (node (lf 5972893719) (lf 116560447045686) (lf 5972893719) (lf 5972893719)) (node (lf 14161584323) (lf 1130494775062216712) (lf 14161584323) (lf 14161584323)) (node (lf 61029808365607) (lf 7305577262904345001996) (lf 61029808365607) (lf 61029808365607)) (lf 3277145)) (node (node (lf 1351717) (lf 126459138850916) (lf 1351717) (lf 1351717)) (node (lf 13490495625) (lf 138001460477974) (lf 13490495625) (lf 13490495625)) (node (lf 2105521) (lf 891797393312530454) (lf 2105521) (lf 2105521)) (lf 9060024331))) (node (node (node (lf 4630814725) (lf 10201415704) (lf 4630814725) (lf 4630814725)) (node (lf 35737416622121) (lf 7822320312737077985344) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974726246480931749908) (lf 134703731900490) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 14093884496544902529118) (lf 891817185730150462) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1695903) (lf 112161729380396) (lf 1695903) (lf 1695903)) (node (lf 12685107373) (lf 1008918473831350348) (lf 12685107373) (lf 12685107373)) (node (lf 1008927827197329612) (lf 8191047997842755108872) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3178801)) (node (node (lf 6107389979) (lf 12483117114) (lf 6107389979) (lf 6107389979)) (node (lf 97926681079912863791333380) (lf 1130525561388253192) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 7305604284502109274124) (lf 131407143297191) (lf 131407143297191)) (lf 3391845)) (node (node (lf 56628003282983) (lf 8043645207327418089526) (lf 56628003282983) (lf 56628003282983)) (node (lf 119860593516738) (lf 138001058578458) (lf 119860593516738) (lf 119860593516738)) (node (lf 2007219) (lf 111056043720726) (lf 2007219) (lf 2007219)) (lf 12214255627))) (node (node (node (lf 1122439) (lf 9150539907251877609496) (lf 1122439) (lf 1122439)) (node (lf 3691405331) (lf 9150566950839874437184) (lf 3691405331) (lf 3691405331)) (node (lf 53332287332425) (lf 134703328395332) (lf 53332287332425) (lf 53332287332425)) (lf 3350935)) (node (node (lf 11879456905) (lf 7527136367765052981292) (lf 11879456905) (lf 11879456905)) (node (lf 106115691372719) (lf 1117009263874359380) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510338137) (lf 882806691161735176) (lf 6510338137) (lf 6510338137)) (lf 3440961)) (node (node (lf 1302559) (lf 123158724870216) (lf 1302559) (lf 1302559)) (node (lf 7822338331541218279556) (lf 138001058463756) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13355992209000642732130) (lf 76971720179724) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3285391)) (node (node (lf 26940786647049) (lf 8412634131997808754742) (lf 26940786647049) (lf 26940786647049)) (node (lf 990904631520952460) (lf 1130500274499485732) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2040053) (lf 828759099465662500) (lf 2040053) (lf 2040053)) (lf 15435874315))) (node (node (node (lf 900803498022609030) (lf 13690830888) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 855785096552530086) (lf 918844283602698312) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 104576584825608357357961242) (lf 138003608223824) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3244303)) (node (node (lf 83572884127876) (lf 9150539918246993887276) (lf 83572884127876) (lf 83572884127876)) (node (lf 141300197744825) (lf 1035953267077333092) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369789603) (lf 909801897425715208) (lf 15369789603) (lf 15369789603)) (lf 3457357)) (node (node (lf 794649) (lf 125358553464916) (lf 794649) (lf 794649)) (node (lf 15503843527) (lf 1103473178103300116) (lf 15503843527) (lf 15503843527)) (node (lf 15906480301) (lf 738671708118220820) (lf 15906480301) (lf 15906480301)) (lf 3219847)) (node (node (lf 1351139264859242508) (lf 1026920777712959542) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 13893198023) (lf 1130500274633703462) (lf 13893198023) (lf 13893198023)) (node (lf 2039929) (lf 101166210482214) (lf 2039929) (lf 2039929)) (lf 1026930675263766600))))) (node (node (node (node (node (lf 548869) (lf 1008922873824018516) (lf 548869) (lf 548869)) (node (lf 12684992677) (lf 1116992771602710582) (lf 12684992677) (lf 12684992677)) (node (lf 16040845519) (lf 1103489671985922086) (lf 16040845519) (lf 16040845519)) (node (lf 1153058410315284664) (lf 882796792335859750) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5167751181) (lf 15435874344) (lf 5167751181) (lf 5167751181)) (node (lf 1107989974220161190) (lf 9150539933640156676168) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 121510733439179) (lf 134706147213400) (lf 121510733439179) (lf 121510733439179)) (lf 3227927)) (node (node (lf 116558434312324) (lf 9150593961442522431532) (lf 116558434312324) (lf 116558434312324)) (node (lf 9445602264933595545776) (lf 138003608412254) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13134604257418382426180) (lf 999873890375893000) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3260753)) (node (node (lf 1335331) (lf 123159932829786) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 1103489670777962516) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438291535) (lf 7305658332095684329492) (lf 69826438291535) (lf 69826438291535)) (lf 3473789))) (node (node (node (lf 1597587) (lf 94568200896536) (lf 1597587) (lf 1597587)) (node (lf 1450159) (lf 918836585679126586) (lf 1450159) (lf 1450159)) (node (lf 1794259) (lf 1130514568956166192) (lf 1794259) (lf 1794259)) (node (lf 2105581) (lf 909834889216999492) (lf 2105581) (lf 2105581))) (node (node (lf 647199) (lf 1117004865827602472) (lf 647199) (lf 647199)) (node (lf 12819341499) (lf 8265096220299510841420) (lf 12819341499) (lf 12819341499)) (node (lf 6510321741) (lf 666607517547266056) (lf 6510321741) (lf 6510321741)) (lf 3211559)) (node (node (lf 5972893705) (lf 12214681654) (lf 5972893705) (lf 5972893705)) (node (lf 14161633475) (lf 1103486371437723656) (lf 14161633475) (lf 14161633475)) (node (lf 13208400238163494748198) (lf 8781316788803793485836) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3490139)) (node (node (lf 125905692565637) (lf 136354877866086) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 138002265882646) (lf 58829979623499) (lf 58829979623499)) (node (lf 974947) (lf 891809487940616214) (lf 974947) (lf 974947)) (lf 954846692946640920))) (node (node (node (lf 10000375941) (lf 864774698452910104) (lf 10000375941) (lf 10000375941)) (node (lf 11215908654132681310224) (lf 8265060184905422045248) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1098995421161226388) (lf 1130511271360757822) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249018081) (lf 8191246189211708604484) (lf 17249018081) (lf 17249018081))) (node (node (lf 139277) (lf 126455380754476) (lf 139277) (lf 139277)) (node (lf 69823350956091) (lf 1026932873683042380) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913288357932668928030) (lf 738665111585325064) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3424567)) (node (node (lf 102265185853586) (lf 116561118134336) (lf 102265185853586) (lf 102265185853586)) (node (lf 125908377182403) (lf 134699569823756) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504023753) (lf 828753600296828940) (lf 15504023753) (lf 15504023753)) (lf 3359079)) (node (node (lf 88859811120682653817520134) (lf 7822320307239519846454) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928551710733) (lf 1130512368456482842) (lf 59928551710733) (lf 59928551710733)) (node (lf 2056419) (lf 7305703371390492999706) (lf 2056419) (lf 2056419)) (lf 13691314252))) (node (node (node (lf 40134926016521) (lf 1008889887871205400) (lf 40134926016521) (lf 40134926016521)) (node (lf 12550824083) (lf 1008911878103760960) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865689) (lf 134703462613062) (lf 66526426865689) (lf 66526426865689)) (lf 3211529)) (node (node (lf 5570224147) (lf 900814490588217388) (lf 5570224147) (lf 5570224147)) (node (lf 864796144299327662) (lf 9150612001129799385178) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101313244) (lf 855758701360300040) (lf 15101313244) (lf 15101313244)) (lf 3227973)) (node (node (lf 2080595991) (lf 13422805064) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 134699570298892) (lf 1630279) (lf 1630279)) (node (lf 7315742821) (lf 6051225691885624573972) (lf 7315742821) (lf 7315742821)) (lf 3391859)) (node (node (lf 11745468579) (lf 8043735279319965663286) (lf 11745468579) (lf 11745468579)) (node (lf 1695823) (lf 1103489671851704356) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 882795692287361060) (lf 8121147495) (lf 8121147495)) (lf 16643981323)))) (node (node (node (node (lf 286739) (lf 116556688949259) (lf 286739) (lf 286739)) (node (lf 97318390243469) (lf 864793390150582330) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750363153) (lf 1130514568285077542) (lf 53331750363153) (lf 53331750363153)) (node (lf 1007707) (lf 1071947978161979430) (lf 1007707) (lf 1007707))) (node (node (lf 112711552835717) (lf 981884780365135912) (lf 112711552835717) (lf 112711552835717)) (node (lf 136902151184537) (lf 981894678385999944) (lf 136902151184537) (lf 136902151184537)) (node (lf 120410684874907) (lf 7231754255613330292744) (lf 120410684874907) (lf 120410684874907)) (lf 3195163)) (node (node (lf 10256632915856673923078) (lf 1026915281496997932) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1153027620096901296) (lf 134699301388296) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15369789637) (lf 5682263784414951669772) (lf 15369789637) (lf 15369789637)) (lf 3391829)) (node (node (lf 12013838499) (lf 136354072559706) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852101) (lf 1103503964429336596) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911055) (lf 101165002588180) (lf 16040911055) (lf 16040911055)) (lf 3383707))) (node (node (node (lf 872488965) (lf 109961363914776) (lf 872488965) (lf 872488965)) (node (lf 1433767) (lf 8265123232001670463546) (lf 1433767) (lf 1433767)) (node (lf 14698569875) (lf 138000521166896) (lf 14698569875) (lf 14698569875)) (node (lf 2007261) (lf 111063023091786) (lf 2007261) (lf 2007261))) (node (node (lf 1302673) (lf 1117015860944044072) (lf 1302673) (lf 1302673)) (node (lf 12685107355) (lf 9150539935839179931724) (lf 12685107355) (lf 12685107355)) (node (lf 761933) (lf 101164196741128) (lf 761933) (lf 761933)) (lf 3326247)) (node (node (lf 12349284500) (lf 109963645616186) (lf 12349284500) (lf 12349284500)) (node (lf 46734143692867) (lf 1103490769484300296) (lf 46734143692867) (lf 46734143692867)) (node (lf 16577847527) (lf 909804095509020684) (lf 16577847527) (lf 16577847527)) (lf 3277151)) (node (node (lf 125355399856260) (lf 16644030584) (lf 125355399856260) (lf 125355399856260)) (node (lf 113813212455107) (lf 138003608223766) (lf 113813212455107) (lf 113813212455107)) (node (lf 811091) (lf 891820483057057814) (lf 811091) (lf 811091)) (lf 100064618266664))) (node (node (node (lf 13221666949) (lf 8265042148516679974936) (lf 13221666949) (lf 13221666949)) (node (lf 106114751766673) (lf 8265096213702441074752) (lf 106114751766673) (lf 106114751766673)) (node (lf 16577716423) (lf 138001460625470) (lf 16577716423) (lf 16577716423)) (node (lf 17248821441) (lf 8781560015069509140550) (lf 17248821441) (lf 17248821441))) (node (node (lf 3288473609) (lf 7527091331768779194412) (lf 3288473609) (lf 3288473609)) (node (lf 69823216672815) (lf 1117004866230616140) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101321423) (lf 747672310303211528) (lf 15101321423) (lf 15101321423)) (lf 3440955)) (node (node (lf 981886983952621714) (lf 126456722931776) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 125908377215173) (lf 1130493675819008012) (lf 125908377215173) (lf 125908377215173)) (node (lf 2040037) (lf 855785093665898508) (lf 2040037) (lf 2040037)) (lf 3359083)) (node (node (lf 1035923583015338118) (lf 8486403093894271664182) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939107644646129676) (lf 134700509888538) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859763) (lf 882790194729222170) (lf 1859763) (lf 1859763)) (lf 15033171975))) (node (node (node (lf 79791760605864921497911300) (lf 918828887084204072) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 34638307581975) (lf 105561572851776) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426767385) (lf 1130534361642156102) (lf 66526426767385) (lf 66526426767385)) (lf 3326217)) (node (node (lf 12013756563) (lf 8265060173910305767468) (lf 12013756563) (lf 12013756563)) (node (lf 860289795624386718) (lf 9150612004428334268512) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 17181712604) (lf 7453367386077380771848) (lf 17181712604) (lf 17181712604)) (lf 3260743)) (node (node (lf 6375596055) (lf 125358016593996) (lf 6375596055) (lf 6375596055)) (node (lf 12027736546106405347334) (lf 1130525561656688652) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7315693613) (lf 7231817312605183361044) (lf 7315693613) (lf 7315693613)) (lf 3408249)) (node (node (lf 11678351522) (lf 9150539923744552026166) (lf 11678351522) (lf 11678351522)) (node (lf 7449747535) (lf 134701180911652) (lf 7449747535) (lf 7449747535)) (node (lf 7986798647) (lf 828759099599880230) (lf 7986798647) (lf 7986798647)) (lf 1026922976333217803)))) (node (node (node (node (lf 1106053) (lf 119855223881739) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488437388) (lf 8043681238323460374586) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396644407632502259728) (lf 137999850078246) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1007725) (lf 891809488611885104) (lf 1007725) (lf 1007725))) (node (node (lf 112161729937549) (lf 102263037575208) (lf 112161729937549) (lf 112161729937549)) (node (lf 1116998273120780440) (lf 1008916276150272072) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 9224362949183415074970) (lf 666607513118081032) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3391773)) (node (node (lf 13745439023113) (lf 105565330604086) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033746499) (lf 1103472077786349576) (lf 5033746499) (lf 5033746499)) (node (lf 15369543845) (lf 828743704692031500) (lf 15369543845) (lf 15369543845)) (lf 3539285)) (node (node (lf 15235080355) (lf 15033253984) (lf 15235080355) (lf 15235080355)) (node (lf 13490512069) (lf 137999715434518) (lf 13490512069) (lf 13490512069)) (node (lf 2105583) (lf 909808493958610964) (lf 2105583) (lf 2105583)) (lf 3506559))) (node (node (node (lf 2483134469) (lf 123155503644696) (lf 2483134469) (lf 2483134469)) (node (lf 16040452263) (lf 1035930177333149754) (lf 16040452263) (lf 16040452263)) (node (lf 48933972254741) (lf 134703329247300) (lf 48933972254741) (lf 48933972254741)) (node (lf 1810621) (lf 882809986475393086) (lf 1810621) (lf 1810621))) (node (node (lf 1433735) (lf 102266124582956) (lf 1433735) (lf 1433735)) (node (lf 12550824091) (lf 981896877409255500) (lf 12550824091) (lf 12550824091)) (node (lf 15101305045) (lf 999873890375352328) (lf 15101305045) (lf 15101305045)) (lf 3391789)) (node (node (lf 1269787) (lf 123157785346106) (lf 1269787) (lf 1269787)) (node (lf 46734143692805) (lf 137997836746760) (lf 46734143692805) (lf 46734143692805)) (node (lf 16577781927) (lf 828747003226963980) (lf 16577781927) (lf 16577781927)) (lf 3490145)) (node (node (lf 30239321546787) (lf 837769593363054646) (lf 30239321546787) (lf 30239321546787)) (node (lf 113263389532354) (lf 1130493676758532122) (lf 113263389532354) (lf 113263389532354)) (node (lf 2023669) (lf 909835981346619414) (lf 2023669) (lf 2023669)) (lf 11543085067))) (node (node (node (lf 188423) (lf 8043735262827291246616) (lf 188423) (lf 188423)) (node (lf 864788446912544912) (lf 9150539929242110165056) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16510501062) (lf 1130534361105285182) (lf 16510501062) (lf 16510501062)) (node (lf 3227907) (lf 999907975236354118) (lf 3227907) (lf 3227907))) (node (node (lf 5436219409) (lf 8043618180232095678508) (lf 5436219409) (lf 5436219409)) (node (lf 106115691405495) (lf 9150611997831264501844) (lf 106115691405495) (lf 106115691405495)) (node (lf 1008928926708908190) (lf 7305703361494888349704) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3277119)) (node (node (lf 172045) (lf 112163608428616) (lf 172045) (lf 172045)) (node (lf 125907840311429) (lf 792710508083281932) (lf 125907840311429) (lf 125907840311429)) (node (lf 136354878750920) (lf 882782498147827724) (lf 136354878750920) (lf 136354878750920)) (lf 3506539)) (node (node (lf 26940786663461) (lf 7822338321638029361206) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793800333) (lf 1103473179177041956) (lf 121509793800333) (lf 121509793800333)) (node (lf 991349) (lf 828753601907441700) (lf 991349) (lf 991349)) (lf 15301640203))) (node (node (node (lf 7379382255801213173892) (lf 12482723880) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101717107957927) (lf 8265060189303468556360) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909840411) (lf 1130525565817438282) (lf 52232909840411) (lf 52232909840411)) (lf 3326221)) (node (node (lf 5704458261) (lf 918828890439909420) (lf 5704458261) (lf 5704458261)) (node (lf 106115691421881) (lf 1117015860944126048) (lf 106115691421881) (lf 106115691421881)) (node (lf 7181492323) (lf 891787498916200456) (lf 7181492323) (lf 7181492323)) (lf 3195211)) (node (node (lf 14966841503) (lf 13691240524) (lf 14966841503) (lf 14966841503)) (node (lf 15503794375) (lf 137998641578004) (lf 15503794375) (lf 15503794375)) (node (lf 1941677) (lf 6125057704176870785044) (lf 1941677) (lf 1941677)) (lf 3506553)) (node (node (lf 1417261) (lf 981884782781349942) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1103512761596231716) (lf 6375989319) (lf 6375989319)) (node (lf 2023655) (lf 882806693175001126) (lf 2023655) (lf 2023655)) (lf 105560230330379)))) (node (node (node (node (lf 1204359) (lf 123153758814219) (lf 1204359) (lf 1204359)) (node (lf 7449485359) (lf 900822187169611834) (lf 7449485359) (lf 7449485359)) (node (lf 1745107) (lf 1130507971886301232) (lf 1745107) (lf 1745107)) (node (lf 2056429) (lf 909831590682116158) (lf 2056429) (lf 2056429))) (node (node (lf 253963) (lf 109958276907048) (lf 253963) (lf 253963)) (node (lf 1414197357364863026) (lf 1117002666804592712) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 6241869909) (lf 6493920521460625080328) (lf 6241869909) (lf 6241869909)) (lf 3244321)) (node (node (lf 48929945346057) (lf 119858981978166) (lf 48929945346057) (lf 48929945346057)) (node (lf 15235326147) (lf 1103478674856214536) (lf 15235326147) (lf 15235326147)) (node (lf 65428391780391) (lf 7453151215494289850380) (lf 65428391780391) (lf 65428391780391)) (lf 3359067)) (node (node (lf 55528357437477) (lf 15301689444) (lf 55528357437477) (lf 55528357437477)) (node (lf 110514207752328) (lf 134703328296982) (lf 110514207752328) (lf 110514207752328)) (node (lf 140753462198448) (lf 101166210138134) (lf 140753462198448) (lf 140753462198448)) (lf 100064618266635))) (node (node (node (lf 9463472261) (lf 136349643374616) (lf 9463472261) (lf 9463472261)) (node (lf 35737416605737) (lf 8265042170506912530496) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400518164) (lf 16443179088) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 14093884496544902529086) (lf 104459510874174) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1695919) (lf 116559775957036) (lf 1695919) (lf 1695919)) (node (lf 12953559213) (lf 9150593979034708475980) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 828752500516749320) (lf 1826911) (lf 1826911)) (lf 3244337)) (node (node (lf 85232590957989897410068490) (lf 136351925076026) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 112713432342723) (lf 1103512759717183496) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805189808295) (lf 7453178237092054122508) (lf 135805189808295) (lf 135805189808295)) (lf 3424613)) (node (node (lf 56628540153895) (lf 8486367065097252634678) (lf 56628540153895) (lf 56628540153895)) (node (lf 1679437) (lf 1130507970409906202) (lf 1679437) (lf 1679437)) (node (lf 2056439) (lf 5906235414) (lf 2056439) (lf 2056439)) (lf 12482723851))) (node (node (node (lf 1368199) (lf 954846692342661144) (lf 1368199) (lf 1368199)) (node (lf 12550856883) (lf 981890280339488832) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769429) (lf 134703328460868) (lf 66526963769429) (lf 66526963769429)) (lf 3449251)) (node (node (lf 96766755176584) (lf 864785693569187884) (lf 96766755176584) (lf 96766755176584)) (node (lf 106115691372703) (lf 116556689129556) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510338129) (lf 891813890416492552) (lf 6510338129) (lf 6510338129)) (lf 3522881)) (node (node (lf 253979) (lf 125357748158536) (lf 253979) (lf 253979)) (node (lf 8412634141899923931268) (lf 1130507969470382092) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13355992209000642732106) (lf 738671705165316116) (lf 13355992209000642732106) (lf 13355992209000642732106)) (lf 3309935)) (node (node (lf 1333091880732508196) (lf 8486421108292781178934) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1062962225558880396) (lf 134702523777060) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007269) (lf 7305703376888051138596) (lf 2007269) (lf 2007269)) (lf 868359))) (node (node (node (lf 106507) (lf 14227767336) (lf 106507) (lf 106507)) (node (lf 9076653869361651925158) (lf 8043735289215570313288) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357895706) (lf 134706147213392) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3260687)) (node (node (lf 954846693886673028) (lf 8265123224305089069100) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 141300197744817) (lf 1117018059967381604) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007363) (lf 8191264170624869285896) (lf 15504007363) (lf 15504007363)) (lf 3490125)) (node (node (lf 794641) (lf 126458065109076) (lf 794641) (lf 794641)) (node (lf 8486430125394151096454) (lf 1130494775867523092) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 738671708655091732) (lf 1957999) (lf 1957999)) (lf 3375485)) (node (node (lf 11068532859376786243596) (lf 1026920779055136822) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14966972619) (lf 134702523793446) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988264583256) (lf 101166210547750) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 109960223342664))))))
set_option maxRecDepth 524288 in
private def p31420 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb344d64f878c2a24f27bfc6151efe24f27c2c61505f60b9a7bfcf7f124d3e0e2f286009f0313bc26b47218f061c827bfc9ad0c123df47628f7f0f213df62df85c91ef93dfe3c186cd1eb13df625f84548ee31dcc3b84e7d8d0202aa387c7830e1d2706178861513823df473e4a0f8c2a27045074a6f97722efc2e585bf0c2a2e4c143826f138226da502c2fb177927064e082c5059a29ba4e0ca05058e27027bec2cb136d3dee62683f518ad3b4e30a8ed29ef305cc1774ed383e607c401280bb1da53dde309861501d205327acc25b059a0a823c6c78f0f1a1b7276ec0af1db901ee020807a87ef0fdc1f98f589e5f03647974f75815e3bba7b9cf73168a05445a54f7382ae054c5bc4f718c2a3dc203dc05d00ea01ec059854b0b253dc6177828905d53dbe2c98f6d8a62116a7b5c61f0b3d3da60b0815f17253d9e08480e501c62de22c3c0590cfe1aac055858703953ca6118861503e207d40fb81871e513d963b586a89ec7075c0ed8b189ec31a7c7afc76b0cd13bd602c81db1de93d7602b810a9eb7184c1fa83f91eb3303c7518c0a9e73015c79c46cb8f1e1b2a7abc0bd05dd3d563098ea318d13bd6018806a9cdf303c2908c648ce71df433947659dea090a331c5b50c3639bc3b246418cc619027a9c6790ef619c2329c02f0cb601bc0e286650026194c374836c9e6b0fd41fc8c648cbb1bcc055865d0d05196e35286ad0ca6196c33286f11e693d4633e80aa8cb302ac33c867d0ca6196433286ed1e6b3cd40374f4f8ed61bb27a6c05900b6302a7a5c18703e93d2618b83709e8f00940fa4f459d4631b27a1c06b000604227a0c61f0c3a167a79ecf3d01553cee79d80aa9e7f1dac3434f3d8d0e1dac33e4f3b8cfe3a4c0844f39815619f432c868702213cde0558681048a1b0632d86c09e6b001c1b64f338b02231a798c77b0d093cbe01f80909e27015c7894f2d80ae00cc066811b1e4f01ac779c0ab1de6199277cc23500be09e40e64c458c2a3112127c615049e08d4622c19303e9093e7938bf9188a093c2e485bf183a3be40ec8b4100ba00fc03c8f0f8736115a77ccef91e1d3cae74e82409e1f311477e8f0f040a30ca787cf2717f230740c48efd03ee185411881f5004a3c3c5ea80811e56034c7944f2b8c2a08c40fa8021049e0f9c77680c102ee3222794c21b00b218540558ef70cfa0bc432c82e70d5209ac0e14f27988a082477e4f059e0a1a92792c16702113c8e329868502153c861208e9d03853c7e3bd86a49e3b017403a4c4596e631140b98f1c988b3bf4772822b0c2a3114175468f8efa1a3a78ec15317a93b96311861f0c2a085c1188ef0849f3bf4311861f0c2a02bc05882eb049e3b9478dc2171de306340fa4ee59dfa185405780b105d6093c61982f11dca02cc0fb86230c3a184c04680d9077232041878b4118f23be413c80550106307410d81db1de13c663bd86e89dbb188c30e86151db93c5e779869c9e2b02bc12b4f1381ca3c46055867d0cb21a1c0854f0f82e63b4a786c04901213c2e344875d0d553c26084806b1e0f1a14782c77b0cc9311617d8c449e07196c3564f018f221d463c187509dff1ab4055865b0d013bf630a81b3846207c20d5c1ab003606ca77dc6150c26052a77cc16117653bde1208ef581561af4779c77b0cf13bc630980d704821af4329867901560fa41f58eea9ddf011c0484eed8c260fdc1f98eeb98de3a8c63c4ee985de05dc773c5c90b7e1152772c6151dc702bc770c0b105dd3b7e02e807a9dbb02c406e830f05d53b6e2f28ecb0c7d3b6600e802903513b5e2f58ed58c7e198e3c686630eff1dfc30d4ed38c2a184c0a74e618bca3982174c5c90b7e0dfc201845485cf0ba405d82e69da317ec144826105011b262f083490976110a330c6610d913b3e2f086069d9b06540cb85d29d971e34331876d0bfd3b262f385fe8dbb1794761465f8ee2197c36e82f4851717d42ee86490516181a763c18f00553b162f686408d871e3c3614ec38c161902760c5d70bd218023b4c7690b691c463b987109d7f01340d64ebd8e1a1c7e3c7871e9d771c7c3c7876c9d733ad42e94eb784aa09340604eb5804a009c2814eb3833608cc0f74eb1846207b2757c22f03dd1cd627187710ee61cd2756c5ed059609ca755c019004e0d72754c2b9031a3a9e11881ee840f063410381ec9d4b017406e80749ce70c847394ea387fa0c841de4ea181fa00940d74e9f84863a76352877b0d793a6e05780b309ad3a6615f86389d2f01842fb837e9d2b1bbc749c75d0d113a461bf85358a5614d42e94e8f817200aa746c5d90a1a064630d873f0ee61e120c7c18f0322174a229c5f708a601841fe837e9d172cf4744c3ff07793a1e20380c09d0b12e41f04e838b82173422a4e8187d21052395c77b0e5539fe25c83e49cfb185451c4e7b80ba037403c4e7980ba0e7403c4e778dd239d63bd87009ce70ff41da445988b2170c22946db8c360bd43c087830db539c6250860f074e15a423d861b0e3e39be3c7877e9cdb08cc0f84e6b8bae18042848e698ede1cf63c1873c8d73186c35c87630f0d399e25c86389ccb183c25083a70901398e24e847c9cc3180431f876d1cbf1e3c3c64e5d81e20522301c5d70bd2180a212c423084a00aa72dc61104b60b1414f41d5832608bc0ea41df837e077a2ffc5d70bfd) (ReplayFast.packedGroup 6 0x2ec30986151f6e1ab43988681015607d401483bd174e0fa45d543f787ee0722342c22300aa033c7d945b5843602f405d85930a3607141fbce9d048d08f63c187670b69071e309861513660b141658a328377184c30a89bd14be0b3450541b7847a0fdc0db81bb038e09ac7c28c00838f08f41fb81b702ee30646228bb9023603340ae80551eee1a143bd869d030a137c60941bb87ee05dc05e80bb1e82164c2df85c91ed906de0bb811b019a31140ae80bd00aa184c0e38a3516b21a7c350876b0eba195c33486870cfe2dfc03581db037606dc5dd8c3101020394055801507e60c447d54b7f8236057402a800302152d6651a8177023603340ae818516b21a143bd86bd17a62dfc10d824697a705dc0ed8b7f9862137c6154b5982ba033408d818502ee311402a8b5917a613745e84b5982ba03940854a35838e09ac08d80cd188a057402a8f85177a039451a8be116b22d7251acc451f322ef20e3cc4502ba3d2c51a8bbb177a0bec0e34a3582ba3d2c08d80cd00aa3ddc34281530ef6071c3328b5d17ba0bec51a4b5d80aa0764019806a946b2d744358be087ef02ec30a81f1146a0fdc311861d038e09441854a35988a08f408d80cd017628d21fbcc45047a046c06680bb07ee28d65dc8c05146a2d540a88b7f1eea07dc02a8fa504122ff45ec821d03ba00cc120806b1e473d7c35f4a35988a054c5dc43f7988a09bc5df8081019a05740578055146a313c791802d005e00cc01a8b5f17ca311c048809310d607dc1e98faf189a076c10d83e91ded08f608d80cd188a057405780550c2a0bc411e826b05ce0fdc1378bbf010228d46278f23005a00bc019803516be2f94623809310d60f4c7d78c4d03b6086c1f48ef300e13c8e6228bbf01ca046c066815d00aa01b45accf230cc928d66278689872a314a1fbc2f10c2a08f413582e7180a0b1416586210c3a18540c084ef146908f6178811b019a31140ae8055038e2ee40408f770d0a1a243bd875d0cca19fc1fb80ab047a2f64019806b03ba2ff47d38f90847b03340578055047a01ac016802f16aa161e1048090847b31145dc823d17fa21ac7c843f787ee30640bb8c0505e63e8c5fe41c7988a05747a585871776071c7ca8bb6838f046c0668c4502ba02f405d805503b206247848f4304461cc45ea86ad038d161e0ae8f4b1f26046c06680551eee1a143bd86650b0e2d645ee802f03b201aa7a5c11b019a076c10d8f088b0f015408d815d1eee1a243ae86ab0d0a1dec33280cd017a02ec2c38f0900d6088c002803317f2071e0e38ae98a36164a2c3c0cd00aa076451c8587044616645fc4a39817618547a545878cfe02040ae80ab0d5602f405d86130c2a072c28d859317f2160c2c38ae9027a28e25fccf9517f13e4e08d815d017601547c98f770d0a1dec3328fc103b607647d28bdd81762f727e0c11b019a057405d80551e1201ac10d80331f4a2f727c9c11b019a31140ae80bb1f263c2410d8fa517753e4e62280bb03b607647c98bba988b02ec309861518893efe29e859287ef184c1fb4fbd89be105a7ddc0bd01763ee629985929f6f02ec30a8fb69e1301547a187310d5a070c00780051e113ede7a581c29e870154336868b1e853bb61fd8eec9367184c30a89f7058e26ca7dac0550236043a36bc75d0dad3c5e0558f1703093ece05586790ef61af41234c45988a07d27d8c3f301553ebe60f826f17353eb630a822b1ef12f7630a8ef117b93e560c68f949f570ef461346e78ed61b9a7d4c6d90de53e9e10c8fa58c2a08140f84fa39eb6166460e4fa19ea602aa7cfc67b015539d60558e7508213e7605584171ceb39d433c4f9b81b6095a7ccc15310d62d727cac615040207ca77cc18b1df13e460a98b549f07054c5a44f7d9ebe19d27bbc0e502113d9e30a817304560baa622c02502992f0e2eb8f82908701ec03188431eee04b25bcc2c705e92dde11381f494df18547c74a058f221b363c186cc908701ec41e812102363ddc5bb407b9efe2224311861d140a2eec537807b162a076c5de8bb904f22efc1858b930236210a03dca6f140a31145bc861d0c3e01740208075016201ec2cf4a6f91123dfc6228b79140a044c5dd826b17263da402b810f0d0a1dec3328a6f162a07740ed8bb7177201340c58bd1035e3d9c28b8035178529be0948bbc940b31145bc8f7f0c42184c2e585bf0c3a1724502805d0082037403c807502520a047c882df1efa2f4c22b83751f01281658a8a6f140a29bc7bf85cb0b7e2e4c1408289023620f2786c6d90ced210e30a884294df2f447c88f0d14dd3e462df86150b9208ac175817708a929be5e88a6f00aa08a47ca8f911f3201b408f8b929f3319a43b587050b322f345ea83ef1f2f138420b4f95805e00cc5a58f93976e036c10782569f2303445e64f67819e01b4786c395179931167868bbb1ece3e441148c449f233dfc7c88bbd051229ba7b3cf0d177603d45de8f7f1f220a247b980db0456081412b4f0d81a603d47bf8f91177a0a24089826b1ee62544179818102f22efc13c8bb9172604b402c8f6700ba00fc06c868500f2024c3bd8381077e2f34380841890d7036c1078f0c908721ac42182c7108d3e4641e8b9302322f427c7c193045e07d27c6c6011f17186c3b787830f011ace3b186b29f1316fc7c3c5c908a13dfe4938f871efe)) (q (ReplayFast.packedGroup 6 0x26de11b8fbe874b3d840c241fb82d202040fd426d82d204e4040826d07420e9477f8a3317ba2d621d2c61307fe0ef418d831100523a8c16180550c2a29bc77f81f50d4a089c05586790cfa1dec3b586650dda30cc1d28b4f18150e9602a836b06e20e1c2908c0884db26dc13683ef07ea31ca136ca6f136e08940b4813b04da04e40b4822501020154055867d0ed61a1c1d2810b80aa2e64072810b023e305a1d2c22500aa02ac33e876b0d0e19e43bd86bd058618541d280b7169e2e6c0ed8b970d3a07ca5cbc67d0ed61aa433c877b0cca01540148187031a07140e1851b04de0ba45cb83811e692e6e02a8faf185e2e6c08f810e969f19f43b586a90cf21dec35e822500aa185461181db169e07dc0f98187038609bc5d14b4f844a090a1d2c1b70c42184c30e861503e207dc5a786790ef61af41128c2303b6090a136c225010205a402a80ab0cfa1dac35486ed06ce09b46078e6f184e076c0e2801306e109b60408055015619f43b586ed062e09b41b5838d182d09b618b8055015619f43b586ed04d904ee0408055015604e40db8615044e3e5423c81f103ea07dc0c3813b183a0e946324c1d8c42184c30e8b4f88063e021d2c67b0efa195433c877b0ce2020402a8be916c600cc1d2413b81020154055867b0efa19545a78033183a303c18b813a983b015429081d90b052d3e33d877d0caa020402a8bed169e0c5c017813a936f04e428f82c30b9616fc30a8c7914de307464483a9050e2ecc137813d136d32265378c1d05861a940b4808103f62eca63bc67d0ed61aa45378c1d05861a9402a8bf903b206240e1826f1765147e203851f18c308dc7dc451f880e1664583851f16df1a045b74bfd84de3c225b7cb6f18ca0fa46344b6f87e20fac6394b07843a08845fe451f8b32101c0b4808100aa02ac33e876b0dda1aa428f8b070a3a198a583c4070d0308cc29885928cc7015430a8c0b184608cc0fa81db030e071228fc40700aa3b9c18b83710a3b146c23ac2330b2507ee072826f1e7104e609c8c611912184c0fd8ea318da0fe40408a6f1832088c290851d08ea31540b4851e8a3b318428e451f94de306428f86131d4631b4331865903b630c228fc6131d46147c63646638c263a8c63682271d3a147e1c58c7c83f731840fd851d81a231f223cc2271f4907ee09c8c61191231dc1fa81fb18aa11d604081b700aa18545378231183207d41778223030e06341358bf503b2070c35687310d02057c05541fb94de318460c813919120fd4040816900aa0894055847508f22dbc61881db03f509b6290837083f70894055867d0ed61aa458386090c2a1d940fb81f3030e06342c181c317ea147c28e826d03f6198a5b7c67b0efa195433c877b0ce2318404080550c2a089c7d281f103ea2dbc0fb8187005e0e9677683a502753cd6019806e98c73cd41de4c57849e315a630c5bf0c2631847518f869867015460e8c6f1866318c0ed8035070e01ba776c02f01113bae398875f0b19318609c8c610c3a187c73bc2270b3d318623b8c7301a204e423b8c791dda05ac04081b700aa185453781f5181e061c0c6822317da02ac0ec867d0ed61aa40e1826b05de2f641378c4c8273184c77581391d4610041dc83bd18da0efc188831b18c200d41c38c7d0102015406883eb0ca208641168237047230c460c8c5503b605a45f0465187d603442c9851b082639dc7aa413984663bac63b8c7d07d2194409c4f4587d2015418b8f449eab01547a2c38b06d904e67758c7d01a202040db80550c2a29bc0f881f5183207dc010818d01822fd412981d91862086c09c87648ca33bac63b8c7d080a31b418b838b0c2a31f4068808100aa29bc0fa8c19030e06345fa81d9006601bc332877b0ca204ee09d80149d3b015430a8a6f03ea30640c682211d3a2fd25f0cbe101553d0e3bd870108253bae1198eeb08ee05ac0408eff036e18546268c7305d603441f68a6f03e2303c1288c2703b63ca2775c47702d6020477f861518e60fb453781f51dce061c0c68eea9e6b008c0604eff8c2a08cc0fa80290c2610041de4eeb80aa31946398c0f17da101406883ed044207642c9851b0b053b9e02a861518e60334537823303ea0e2c607818d04422fb474ec0ab03b200cc5f0c67d1ebe01ba5eec3ef1ea91a0e34180aa97b32ebc23b8ba697a72ecc1fa8ba696ff1dac32b4b598c263baa264c63b0991297e02a811b021528d62a181ae836f29bc0db4a3387f20fac6404a0f89be3e72505cf5f0e09196602a8658938319741b749bd9e6a31bc1f88c78936719e405548978a62308a3b3c59917751a963528223044a3012352cc1d0442315a34fcf4518ed1a760fb82428d0b054c5af41b7836e3b9a2c1ceff038906de0db8b990b06076c0ec8b9b1f2a2e5a2c1c1b7173205dc5ce85cb0b7e0a1c2c182f31382071c5cd8767147231145c98081044203340ae80550d0a1ab4398868101560ea41f783f91eaa2e9a342c2210c2a070c16282cb112d160e0db8b99147205dc5ce82210b9616fc14380550d3a07142c1869f1735160e51c8c45172602040668b9d02ba0154311861d04760c2c50785b51766160c342469d80aa06dc0bb8b9d188a2e4c5cc80cd0d3a0884352877b0d7a26cc1238fae936706dc34f47678b322eca34fcc45172602ec7d28f828d3b0204110815d017a) (ReplayFast.packedGroup 6 0x1ab40e2426d815209b405f81b70c26185428f8bcc84db29bc329858504da166435286788b0b02fc0db8c1d0b0919e605f81b70c26185428f80d107ce02fc05480550c2618545e38ea317963e5423c81f101062edc5a581f7015600cc1e18f530111194e05f8599036e184c30a851f14de02a45ea8225071603441f38bb90a4202a402a8f9508f22edc5a581d90ca5198e4db8efb178d197678c86648c1302a40db86130c2a147c5df4585815206dc3098615178e147e7a3814e84db05b40b88bae838f02ac7a1867883770154041865d1e8902a606680a88277071c0dd40a9815209b209cc2f3037502a6054810b87ce3bfc5b740a982163d0409c8239027602a40db861505de09ac17582f100aa29bc77e81f5182607dc0c381db04363c8209cca6f027209b60858f40827304ec05486151826313c110823303ea07c40b4818703ee04e209dc0a9021630aa054c10b0c2604ec1f380a907d60fbc1f4869f16b22d3c13685851d46147c626458587de0fac1f48b591dfe319209dc10b0c3a187c09d859e8273020402a80ab0cfa1dac354813903b63bdc0e1826b038d04ee09d81b70c2a182411c82ef0b0a318413c886a8b0b042c2c2866304da086c3408c0a8cc702042038405181631b40ed816b1e51182653786f70276182437686630d023122331c10b0102015409d8609043a02ac33e876b0d521bb411986810b26146c33146ed8102015430a80bf080e10143768c0b189208840ed876503ee07c2304c10b0b0b308c20286808277042c30e861f0b3e20541c581390c2618242bf813b058608e42c9854b0a8615245478a8b151a1764730413b902a31840db86130b0a05a437684d709b204ea2c2c10b112e1614583821b1809161640a808100aa02ac77f823315d2161244bc10b183e3bfc44b48158216187430f88150b3d225e1c5810b010201545838b9b0155042e537810a8cf702ac338867a90d7101461d48158b9216fc1b3840708b51bde0b4816717391bb60b4816b18a91a1e20284071f11161633e876b0dda3d147aa88971899042e0db85cb0b7e185408584c984560bac17783f785f60a0a085c3f7189e0fdc09c86130b9616fc0858599099231a4751828717a632047ad826f13ee16144fa44c987f23202085c169010201542cc86a5015619f43b5868702160fdc2cc86a503f62eaa204c25103e10fde2648409010201542cc86a507ed1a2637586718efa1bda204c40909930fac1f783e90b322d62204c409036e1884309861d09923e0232cc227018113260b4840901020154201840707fe1a94055867d0ed61bb42648c0b144e303a264c08102d20154055867b0efa1bdc33c877b0ce20ffc20180bf02721854264838b17d23192264c08102d20154055867b0efa1bdc33c877b0cca101c20183ff027213246328bdd13820eaa264c08102d20154055867d0ed61bb463b85211f2a19647a281d917d9102609c808100aa184c204869f099231546028c4902d63a8c62685990d4a02ac33c867b0ef61df433286f718121a24435469f8c260fb41f4869e899313242048139036e166440a8061036e305a40ac61318da31bc31d8815182f089c30a81f116bf094c06044c9881204e404080550c2602fc1f384c918aa31240b58ea3080a313435280ab0cf219ec3bd877d0ce21bdc60480070c2a11e40f88b5f03ee0f0c0444c0987560f0c379486b8c263a8c62680550c42187c1888007062a01bc62381d917ca0e5c28b805110d60f841af44c98812015409c8c0907ce02040b486a5015631dc33f875d0e5e305c1ca816907ce13246424c178cfe1d743978c7702d20f9c05f81390102132474e4c0982d20f9c05f80810c2a10042028c651816088405586790cf61dec3be86710dee2fa65ee83ab000e11e40f88b6303ee02225eec3c308f22d8a4e0c055000e01bc0ec8f9517d11026040805507d60e2c20485990d4a2f7462a816b13812f7620485990d4a0e2c1f5808100aa05a44e0c0ab0cfa1dac37689c096ab11e45aa49c186ce0dac1b78311062e28a47378c7888130e2c1f5808100aa102462a8c0502d6166462b86a50a422702379c47916bd10261f58367010201540b486f30d4a1024055867d0ed61bb433c877b0e0219941c583eb00aa184c1b58311000e0eec03683bf02fa1042379c40102d202fc1c583eb0102015430a8b9b01560884773831708f207c41b58b5503ee1bcc1e18f0d1dd92e6e02a867d0ed61bb41b5889782d2020418b8ee68273033409c46e98c262e6a1fbcb9d18a603940b3811f1e2109b60db80550c2a08e417582ef0b260bc4135851b0a62225c60581db07ed04ee1c583eb00aa1ba411c826d06d60c4418b8a29189904e63098139036e04ec5cdc4d71733188430e84ee8dd30fac2c9851b0dd128a630983bc8dd30dbc136c6e90ef61c0420b413b8272101c30e861f0b3e06dc05f861504da04ec62782eb05f63102513c38b00aa0c5c1b5413b8272101c30e861f0b3e29bc1368139080e315c1ff8403017e06dc2e385bf0a8204f45138a2508f2057c09d4a258c42187c04283c307c22892513c615189a07c412882ea944b18545138a290b02289209dc26d0272101c62b83ff07ce2d54111813a84db09b45b4c0cf018a03445b48c2a972f017c11480c096d311e45b44b7388f22dca5a7c3ef18c22d62519c3910821))) (q (q (ReplayFast.packedGroup 6 0x1d3237ec7630df91d063b187408e9f1e3c3a747478f1e1d1a36cc6d90ec11cce36c87328e171b6438547318e621d7a397c75d0e5d1c763ae871c8d431d7435046e58efa1b92351c77d0d45186e3c5861a8f0f1e2430d47818f02186a3c2c7870c35195e3c2861a802b195c00a484381ca015c792481581b200fc78e47b58be63b3a0e6c05f0399074602f81d0839f017c0e741d380be074a15cc615057111162f084448927184c24944958c26125224bc613092d1246309849086ff01841bf407780ba01da03ec05d00f914662ef85188897178422544478bc2111a221c5e1088511262f0844880f3017403c46078bba181a24cc613093101d61d080748ecf010c73d41d580be075237cc0a916811bde0548b3c8de702a459d46ed81522cda374c0a916651b560548b308d5b02a459646a981522c82352c0a916391a7e0548b188d0f02a4588468581522c2a340c0a9162919fe0548b288cfb15e431c46698cd21dac35f82468cf3033c77a451f8c9613921fbcf3f0da90c3626b8427092d0c16186862b060901d608585cb0b7e0fdc085822b0c2a3ba42e585bf00ea0a0a23cc6d90df101d6085822b0c2a0bec17580b5015e11e42da801b0a3e19e403a451f8152147c58a467982523dca204c5bf0b921022085c10b188a3bec085466381c604540844609804e0d8a2dac61516ed13260548b2488133bec0ba8454821729bc085424f831608dc0b4c05f0a66073a0afc37708ad02ae055867f0eba1cbc2624139880a26da085c10b179610245df8b071776188c30e830b1e822efc5dc807b0b9616fc0af83a9050e04e20afc08301a6058c02c82f30c2a3cdc0fb8e6c8217042c2048c4d1e8230140b4815e836f0174021807882d3101c0548b2900ba1ba405d80af0b2619e4342415f82be020460f80d300b2086c62a83f3015619fc3ae872f08ee06dc627413b8c46187c30a8f1b03e1042e30e84091ed6185411981f5031a07c40fb8409160e05a4040813b181e309c5f6805903ae0bcc069810b1ded04ee20482330c2a07d40c681870042006c09d80af017a164c127866301522c740698f6300b20bcc2da424f8042006c0548663164104ee30f8623046618540f881f5031a085c0c3802103ee2c1c0b480810152042c09d8407018203643438b2082771874311830b160e05a404086210c261a0434380d9018210142758f4d0276304c2648c18827702040b48b070c1219f43b586a90c3a188c18585cb0b7e0a1c09d8477049e2fd40eb81c28d0f02a458e80d31ec601641798ef68d031884309861d0c2a30c423b84eb1856137c52d8a2f058e2b9233cc03f0cc7152c03c46558cfe02aa304c609185631f40698fb08c130fa406a80aa89930bcc23b84df14b5102630a84c9017605742048bbf17962ee40418059044218245ea8f9508f207c41fa8bb7169607dc01b8655018e09b232ac3c31799182611d87668813102426480bb0c2a11e40fa86630152147e0a98b0a881302042648f4d0b3226f42048c4d180a315c6248a39062e14845ce80e50de63e545f280370c1110262df84c90b32171c2a080bb0b96185428f8c0f18f239bc1438ba704de26d450182c7081226fa28fc5990b7e172c143851e8b0b035479c44c98152185411381f509922c5433184c90b322f545dc8bcb177e11e431085cb0b8e16fc30f8541178e14841438b9304de0f842c244c98c2a089c0fa80a909922ca433184c90de63e545f28037180a01642cc8f7b18ae31340408615044e07d40c38c49062e14845ce80e50c13005432a877d0dd63d22264c0810b32185411381f103ee11e47ca81690c121322331c0dd0ca7008400d8651873601e2264c0a909922cca304c615044e07d4010860900360374060837500f113260548b4107ea2c7402c84c88c13166435284790b9616fc4de82870a3e303c5d38c7316ca032c0fd451f8c3e188423c83e1044e18540f881f703ea16fc2e385411e9a061c28f86090ca2054c5aa46518c3e18841f0826f17562d245d183c3144a14841668ac88c1311e42c2865116aa182460945858c2616144f946518a4231a45b18609878627842c089e48b0b28041d389de8a3f02045d98c8116e62fe463780e5062e00dc1e180cb011200545bf8674899302a458e8b3716322c2c11080370786032c136cfa10111093e23b8bd904de30620dbc4df098902a605485851ed102a60db8efb036e09b45b486090b0a147c26486131d4609b405485c70b7e2ee45e38bbb03b63bfc127854107f214843da8f288a3f06dc77d826d0a3e06dc304c615046a0bbc13c80a91779147e5b4851e87ef3d9c1fb8fac8a3f161426480a917762f2c5dc851f07d22f3228fc1db01522f2c0418f2904d9132613681b70b9616fc30a84c884db02a41368585177d09b6309826d1d461822136c26d1e8202a40db86870a3e198c13681b71df62c1c0548bbb1772033c0ed8b9317a205b4137811f1e11147e0db8efb0a3d18262df85c908ad147e34380a91796318413680a9177602a45dc81db04660c5c05488430c26164c2a58bcd071619441d3889a84db09b4113860884db29bc28f826d036e3bec05481b7178e018460b451f84da184c30a851f077a00a45bb451f836e16643528efb0a3d16160db8efa8a3f0d9c4de80a900aa2f545dc8bcb0a420c5c7ca8371176e1bc40c481d90e62) (ReplayFast.packedGroup 6 0x1bfc3a14f958ae2021c1e8c7850dfa0f4223dc49d098211ea304c0190c113e4e2b7819f047e07fa7c8c04b01313e262eb846909522efa6d9c19f0a1934c62ed8ed69a5736cc69883c11a5536ce1e183c51b653e1e38a84389f0b1ce47c1c76f0c0935ae6b581531a2d3e062f48f7b8bae3e320afc5f702bd3de625b8c1c9eef054c6884f758476167a7b9c5d7059a1e3a7b6c3a70ab53dae20e843a9ed30e9c2b04f67805e01aa7b0c4bf08f914a629485d29eb719147a34f598eaa1b427aac7850e82141a7a9c4f90ba52f665ec855c9e6b184439c4d399e6a34e2362c6cd0d89198633087789e9b130423e4f4b884e125a7a4c02f00da3df43bd4f478be6181a6a0c15702a235027a1c2bf04a20c3a7a0cc4708713cf62eb85ff0ede1cf439c85ad0a1135b62f986490c0d34e66b681571a713cd60a881531a313cb62b68f8c9e5308bc792c193039d3c861148ef69e37107c221845508ae100c5994ed78c1615ac2c08ed69e23189430e8f0d83323bee0cd85d29def062c0e74b3386322cca77ac3f5062e14841b84eed8a420dba774c08307e61bd20d0c1d903120682773c11f021d3b6e26d84c69d9f05cc15a81469d8b17ac31f478d8f1a1db2754ce690c013a861e183c11a352dde5bb836a9d3b348c08f8d0c9d230a44303427580c21162138c2710b5609d2745c47707553a1e1ca83911b6939e602681029cdf08c40604e6d85660b9a731c0e301ca343a730c0571e2139760288c898a2e06ba642c0510055320627f85f90ba531f605f80b3039e006c03c4c4f87fa313a63cc1611e7a043a172c173056a08c41724c77856a3ac204ac0db012931ce11582ee98df1c3472f863c98db12dc2774c6989e614223cbc7370f2d319625b863898c312dc221410781d2051a080c1070032040262ac23105d9314e1478606989f0c841bf4c4d8e7e1d4a1b2c5730c710d6e1ad801d06c931263228638988f1c543c34c45896610842224bd18ace2f42620c70f0e7a141c2d78438987712ac19c83ce986710842244c31858e0a8a617c3530891157e3bf874f0abd30ae2fd845a984f107c2234c238c9613ba60fc7850eaa158260ec41f088930661a98518982f17ec1404c13897e124a607c2c30571302e2fd84549813130423f4c058bca17fa5fcc23105d52fd63b785fe97db193431c4be989fa13ec0154be5884e124a5afc24b16bd2f7615e86389767127c5d94bd98eaa1e125e9c18d03dd2f460418bb6979b1dc43a94bbf9f1617fa5dec72317771dc42ff4bb789ea15825d9c41d09012ebe11882b51ef12eae00c81a8974f18d431b83da974712d424b4b9d8096024a5cdc3b9077a0c6c73f4b93809a06ba32ec36d0cba01ba169c21d05e60b4a5bfc035070e0db45bbc65d00d92dce01f809296df007c0a44b6989a613b6213849087c715f41f1448b89163972273c4ed0c52139a5b2c0dd16c7011473c4b5982da09bc0844b55884e12c42658490969f032c01c83c901112d2e28185d29693084431c4b41864a0c8c2e94b3d89720f6a59dc41f08852cde0c48b5d1e0a070a599c39706fd2cc61f686f4965b036c7774b29860218e2592c39500da2c86337870b082d2c762ce8638944f03740208a269633127432b4b15845a095a588c3ef038d2c2e25d8638959305dc5644b07883e1b22574c4e108212b96189836a959308e47434a5f8976111252dc029035d28e60c781ae842b0854109863885fb0bf431c41b1836228ce014835e945f1bd434186651f5201bc003836a944f04a478e4a25804206a2500c18f036127de7af806e93eb0c641bf49f382ce03947ae49e586320e5c1b049e18e021042285c1910a15277e28b836093830bc414949bd86320d8218ec31f063a174a4dbcf0710851aae3558e93022126d608d8842850b17ec143427d84fa1714142426d80fe09b22c1c0590b05190630586409367018474841bb87e206ea32dc05b0cb5226e0b08f2c88a7114c22a489781a228ca435c3ed1f7907ee11081fa85d30184174478f8c1639823c5c04d1d411e2630a8ea88cc70584331465180c219423c1c16114bd1e060b08f4a8efb0fac7aa477b80fe3bb23b9c6111eb11dae02681a88ed3182c76d47638c163b123b0c6131d1501be02a806e80d70154035406d80aa01b2038c05500e1158e30685628abf18342af45618c1a15822aec60d0ab9156e306855a88ff183c23f447b8c1e11ea285c5d90a15070e02c81c2811301fc044413f810204fa1b6c05b06d90eb604183ac86d7016c1b5437180b60dc21b7c05b06dd072e02c81ca838b01640e241c980b20722088c0570221043602b810c821f015c087410980ae04221d5c083075510fe2ed843e887b176c21e443b8bb610ea300c5d70c0118f6305863c853f184414f44818c1e120223ec60f08f91d7e3078e62854b184415242a38c220a8a150c611054118162eb86048873176c21c463f8c1618fa321c60b0c8514362ec850c8a0f176428345098bb214223aec7730ed11d2e3b9874a8d8f1dcc363473f8ee61cfa39cc7830f011bee3c186fa8d6f1e0c35b46978f061a5a00ac76b00291c6e3b5871a8deb1dec4d946e18ef61bd236fc6e10dbd1b4e37086d28d771b8435d46b58dc21ad234dc6e10d351cde39c87368e4f1ce439347158e721c5237fc7390dfd1a6639c86988eab1d8c3aa474d8ec6)) (q (ReplayFast.packedGroup 6 0x1b5405b80ad06061ecc12b81d9041a3512789c80d1946048407a806100ba38ac09580e50f5137c60ab8ca29bbf02d4056801f002e3ff404847eb816e02b43f54cb9a02201846f88cb183b2377a512c017144920364068ca281cb137c0724587815a005c2c3480d80c2017467b880d08ba01740308cb1023203d405a801f025a05443d48cb91e261162406c05d00c203d405a801f101a05440a48cb8901b0184622845909963fcc403c80708d22032154c0b5003e0aa40a34ce38046005c25b8ce2842b005c01082150351404e2e68448a01f12ec225500784de1e025a4c5f708b502260fc8088965302dc056830304ae16745a4430386062ca220ac6830e161052800c1890385328e65184bf04e938c605b80b50c9e0bb2716c0cf03b6086c67ec6f51cc21994001806a99bf018466f8cfd071a0e2c7184cfd9c5a0e547154c5998ce0e4462c4ca38702328c67e900f200e0e2c1c3838d202640047255013984633f2803cca319fa403c325838100c2404c1c98395200e390a809c061070239441c890071c892cde0ec8b369e3717ec78d50118476076c6f8500f99fa328c1c0806100ba404467b8cf5071e403c676501180ba0e048088d010706403c679501180ba0e041c4838519e2403e3259006a01b1e345e1500789de400601180170882338e25c835c99bf018402e8cdf19c60e246704ffd857a051a7f6cf6503893f6e0eb8fda9ed7107c6304f138996052277ac023002e17842ef836080eb01d43744cfb99f60f1464a4e0b893e3daa6f2c1d91bc936ee6dd8dec9b2712ec59d4cfd99fa1f42652c06100be382c8008e0899473294030805d1946364c1ca8d949ae335c40a98d1c9bab076c3d94dbb83b21eca652cca5071a35961c58d98994b0174652805d194d32961c48ca499ff1bbc7a78e931ea200247ae4cfd89b23fcc67f8cfd00ba03946804d3d89ea159c2844d078b9a170422b4bed857e2fb267ec0e519fa0e3465e8d069a1737b40ec8e0c9a0f3fcc3f24cfd9fe633f467fc4690fc933f607280611ca133ae3268fac99a712ec60e4cbd8c0a3fb43bb4cbb870e38a24efc023002e277a28ac15702a234f2072c515072a401c07243658bbe0d9264cc11b1ac930be1eb8b48881f107c25d8c2e829f179431e40e58a2a0e441ca814f081e0e047f980e48fd7084412b41a384de088463c40e580c2008c00b8e4501ca0d843f5835e81cb01846dd816100be382c01085050a2e37ac0ec803316ba062433286671e621a8c3c1810f0346039413781f71baa31dc71e47eb9fee0d4c344c5f70aad1456270814f00ba018467b414f881e10342058389071614543268597029e3264344805f00ba3342344c42708e601743f5848d1a121a2467e47eb816e02d4030805d1a16116c29085fb0bee0bb467587ea8d130c5c77a8689075532de16386dc9933103c205838907161454314864d0b2e053c5f280b5016e017c02e8cb519a23fc465d85fb03f60bb4674414f817202d402f805d00a6008c26b8cd3196e342c111814f197a02040b386831f520ef477a8cfe829f02e405a84d700ba017c6698d0b0a4201840a78ceb1932116c2fd85f70fd53266030805f0b8617342e88541050e1faa0a7c01f016a0ad40a7451587060e2c1c4805d0a2a33ca5b7c31707551ebe0b38f128f3f02d45b745158046005c1c0879f06c2145c2a185df06ba14541c58389193202e405a805f00ba341c65a8cd119c6331c7f884d70bf612d431c900d19d209bc3f587af1ffa075c2cc8cd8a01b02dc05a900c8f3f0e0428a838b0712102c207805d1a0e338c02f805d19a232d42f08c99017202dc05a801f002e3fc426b85fb188a12cc31c80fd02261e7c674900d85ee0bb23cfc05304de08843cf8c78993302e405a805d0c26135c37b4c8d991a322c0a98c98991b055c0a88c8c8a2b008c00b85750a2a0d7a32ece2519bd004e00980050cb936ce2b78db2a01712743204e2587160e4471250098cca3c641b54e578af618e2683c06100ba341c1c58e56a00f01841c5811b1b7540162a7836096ff0c4c5bf50038aaa1f126f8c06100be01746668dd99bb207746f8500180c2017c02e8389072a33327ffc1d703b233627fec06100ba34242908cf684873c8c1214ff1817202d40308ff109ad3fee0ed81251af132b66568119193d3fe62f98ff780c23fd620f84569fe709d405c80b500c2135c2f98ff1884e115a657cce3023a32ba7f7c115195d358e08d81211ac51aae35581ca99d7017465b826f19d53fb639b84a909c53fae16587631fd30bd436f87989fcf038c7304fe58402095a7f1c2bb06153f860ed81d91bb93f7e33586ef07160dac003806c85a7058c1694fdd8bf62d027edc21b0b05196e32d81c49fb30af415c4fd786260e141b54fd58312088c0e24fd3882227de4fb87049fa300fc06c80769f9f00740118029084a111a7e6c40506fd3f2e29c8ef69f930c6c1da4fc788ee04fa73ec05702de39f27e2c01b01f93f0e2468e729f8305b40884fbf896a0ec45b44fbd81b201e27dcc6d90b153ede2e9840106520eda7d9c7850eaa156a392c7550e493ec641c80f712f93ebe3b7873d0a0d3eb630a82bb0c713eae20f8fa78bf6174a7ccc56d1f313a663278e989f4b010476f4fa3866a3e8627a85069f3b109c2488c4f08b53e661998506879b13cc2b68507079a) (ReplayFast.packedGroup 6 0x320c63d4bcd840a123c09b861307423abc012801f028a03a40a080ef1cde07d4119822f179a167a77ac5e50bd224aa5e6ceed0bb619343228eff1dea2f343bf86cb0e9e3e547d1c5610b6213d415289389deb3d0c7cb85e50bd2178c143892a9d5f08140828eaf0b3e38e431285db026e0e8432686451dea00ac78681eb0bc63bfc7cb8bcd0efe1ce4365874f0ede3e542ff856109ea26827cbcf131e8617fc3b786cd1f2a159c49c8c3113453e5649e8c3113593d0e4d0856713553c4e4a88f0b8ace253277fce331c8e04b41cd84589deb06043e04eed8c22183449e4edb980a180c4954c8389be320a757c20b1d5d3b2e32683069d5f08cc2cb8eae8abf18342af4eaf8c7216dc7b74e4f8526310a723c45d08be259271cc60b0c1a26b25e6c64d12a625444a68955180a13d45e685609c67117c230883e9c6303447e94e17895e3e526a1c5731a8532960688ca49c2b03447ef4e13884e302a1e6c333079938461f68eda837703440dd4d4d8b9e3532044c037011138260b58fc69be3159c7d14dc78bc23eaa0d0c033034135161fc8eec98131274604486b81aa21aa3c7c5d70f1d06560ca8d44978b01445e243ab87d20eaa5eac17507b11e9e06d87a6979719347a14bc785961d8a331c0570cc5194606e86508ef703143bd476181521d825dcc0810c26020c5e58ea3178e29bc5dc8eff17aa171c2df8dc68b7314b42dc42078462081a01fc03f1f79377e1478d6c891705d42454dd9803600746eac1ef017e0eda6e9c4f70ac1004e29080129ba316bc2404dcd8c66189c2724dcb880e08cc0604dc78a4215043ee48178c16183c40b4dc58ee218026ddc18b039909fe12f827e9b73132c2724db7884231826d7c19f0ade31a26d0c22903a536760cf856f03c231a4358c73d0d61356e0128019035d353615c82bd1d6535261b08cd306bd351613b81d09a8718cc2ba8c1d06b534b60c581d099c700341b54cdf979a17fa32dcf0700d9004e009865a99b3101c65ec17709ad32e6026810490af128c42b478984021e22658c5fb050532961ca8f9699473c2c0874c59831208840e14b7381b22dca5e2c2011743145c0c681ac96531084249426d82ea041a065c0cb07de09b258ec5d3063a277e280802a8cbf179432f481d8c9a167a1d5c31507820eaa406c5311f99201e0c98eae8fd73c340fa47b39bb2076c65847ab803a03f22dcc5c10b72171c2e68ecd0f5308a40e747a7840a1e8602580908dd70e3c1e4803901960fac1898fd70dd63d3c372870506761184208479f86260fac5a786751e9e0daa3cdc56d0a0d08f62f384f31f5e1802056c4f30c021dbc39e823d0c2e141a029c0ad00a61e6c1c6838b1b7d1e6e02e8cb5071232ca33cc4bb089119b624f841d0871197e765863c8b3706247ed45878cbe18121ecc48d029109062dd85b708b5081e1538206842b058410a420d8352146202fc26b05c9014e1c0805f015a014c1c5838d070e392c6718c2281cb055c0a88d4280bf017c0298ca3022e03d402e8ff3025a1eaa02fcca300a602b41c58387071a03d41c080611c96116425f80e5197a017a072c06108b202e405a824080bf017c70689df1b75014e0568ca301ea01740298389070a33c41068381017202d40308023002e1164072835d0483311426b420d815a014c1c2838900ba33c465180f5070208343f28023002e3de4802420d80a60174651811901ea118c7bc812d0f4d03966698ff3100e1174231881c80a702b402e805307d63402029c20d00ba328c07a812d00be3344029826b04de33a402e8ca301ea04b405683811a020e0c0728cf30f52338c71884ee842b034c73040538f36058402e80e300a6085479d80d51a01085602f805d19a2086c1118cd90b323422106c115194505e60718f5c81cb136407240ad901a328c09080cd015a018400b815702a205e46dc8d591ba605840488205003e01846dc805f1c12385c2c381db17fa3b3c71d41799946055c106880d02420334030805d0daa02b402f8053002e0e4410a83d9174236846968daf012602441eb83d303ee166c6db8da70b0e020c1f4867903b6199433686f50d8205e412043d9994a328c4068391042a0e540ab806107b2356a2cdc59b16391e0625a83e087b302d400f8149041a203465180ad002e024c048857d07b2337c25a806100ba1b541c087811dea2ca23c0c06100ba1b5462c8b2887b31e7c2c380ad002e024c048857d016a007c0a484b502c20e4409080cd00c2017436a83d3091a31647098e470c72076c3c084df07da2ff413583d91c6638c43d0479f8b0e02b400b8093012215f405a801f029212d40b0814702420334030805d0daa0e041ed8ef50c721e7c1ec83ef07d2165c727479f8106385415a81db17fa38e22c3c061003e086c1108ecf1c210f660b08121019a00c402986f50cca01ac2c38cb8842b054409080cd00c2017436a80ad00be014c00b8bc50a2a37146e58d9d1b9a024c0b083d707a60f646e88b2901060fa46e3867904363bca106cca300c202b400b862b0c6e083427582150a2a082c048421589961e7a106cf13041a328c0308515041a18dc318862b0c6a2034030805d0daa328c10a8d4501ca1ecc65c83030fd5351603081511ba50836406806100be377c6f88d591a9203941068dd51a99083602f80611a9218dc318863500ba)))) (q (q (q (ReplayFast.packedGroup 6 0x3012834c96f12e2337e2c08fb28bab179c30042418482082c2a785d51302150c2a783a1179a25a4243897e8bab090466f85df20c6265c834818112a2094483285d4a0d3177c8319067932e193482650638c9612c45ee4cdf8482177c10583a120c62f742588cdea0cb10042cf50638742192c66fccdf177715a42ed84870a86269c4ca845f1775337e1d0897712ea25b422f8cdf20c3150c4b8442f885e05142494f2d8c16179479643cd881a0f3282fc339206315b411e4c4792de267c4ce84878ad240c221fcc47087d0906105905d057a18541208c49090e40d2120c20b20ba417c32584b104822f7282fc3a10416416480285db20c2265c4cf89ad12e6117c82f50618bb63eac82d845f132540f681e89aca0bf15b4757505ba0b63eac75789a28abf416c2af505d86420ff41db4c1f983e416e2b48ffd12dd41664d08ffd1355415e2008592a0ab183427a856720a7064428450518ace3aba827c9551e263abc4a9504d830225427d9c60d09ea159c7d9504989f2405e2fb85d297bb18545ee4861830205ec4304021804240ba5ddc5d70c1a307c32b85a717753f6e25d90489dff07ac01080231f46109477f4fa389760d5404783e49f2f02f41764eff89761b242218bed8636114a3fec7fd08852e3e18d84428ffb0c6c01580e90889080e3a9873f1f4105062eb85d91341008621084bb09261ff41d88fd30042080c012814101d207d432c844904660d4c1e9859f0c562e3a101c4bb0c2617845f6842109261ff47ed81370766405c364819b031a3c3460c82030c9619141d08efe8407108425d84930ffa3f6c36483b30762178430990171e1a06340cd8c1917da04dc1d0863909d6080c8268eff8bc63bb477f90291ffa26844af85d708d23e5c7d1504d8be211d42cf47fd87620ecc1d087fd1f29412e2348eae8ffb10843648ff909761ff4824c35308851ff682487ff1f56014c3fe47ff80a61ffa824c5d70fc93e560a281eb09763e54015808d06aa0f926e8cec91351008e0118dd0a08f10a40154bb78ace2eda822c29917bd40de2f682cb0c7d374605c83bc8e4b2d7c2cf45a3880208cc81b45a19ba216842d185610e4a12026e8c77f183e1c7c6e850438bf20a1a820c2271f7940de0fa8029077940468088792a02b17ac2c08563206e1d541619014a06f107430684f70bd6158c3a987570eba1c9c12c9037176540fe3b88c04a07b0b2c493503b88be2efa81cc60b1f9937162f28dc50ea540de09b8fd8a06b17cc22850339e3a0e7a818c4f7183d082e105902e88f7107423d501b883a11ec2f2901aa05f3a8c22c502d8056099c815c42b0ba540a64a890278302265a812c42b01e5408e02881ae838f035c0e35021898240325dec5e517793aee75d8ec898931774624501d803a06ba80dcebb0c010b6e2db8638816f0af40f4864d04a202dc1de8023003a406c16d901d042d407e2978474a03b193412881eb0baa06ba16dc251016e185404683d501822fb416d85bd1fb1406e15a830a816f100440e4021804202dc0fa420b896a082c5f2478d8f1a17fa2b1c4f70b02158a80cc18d0a31405e0fa80b7005540563ca863e88b7069c28c420b88b6082a808c7711785116e325845a979b175c2ed8982891f094440e445b896a13aa105c1370416123c22d8bcd07423bfc326894b132e24dc322899b13320b1c2f282a30da61e6431f8ff38b023f7e2a18994979b07ac0a2862b096a0ec41d987d117993f3639c8c798ede2f0a22dc48f096a0ec4309845b1f9a0e8477f47fb80ae31e2247c20b0ff6123a60fc60d183d337e2f2858109ee337c2b14fa38c361e1436987551f453ebe22e845f15313b3e2f28e6a8ff71fec25a83e51d9e18ac2ce8517042d21160be88449d9f3f6c315859d1d9d2e3e6ad82168ff712d41f283b1076605140f58b8f1f5e1fec7f94b8f83d6051425a83e507662e3c1a5835700561f1602987c4971f12d41f2862b07620ecc5c785db03d6051425a83e507660e841a68fdf00551fee1ab802b00a61fea802c97d13023ff62ec8faa9f5f0d347d74ff38c562e3e1b0801700a22e3c7ca4fdf8faa3eac3f0448f88b6123c7edc01b003207d405d81469fa702c405781f5004a051a247c4b50762184c2478fcd8bbe18e410185d49f8f03a408245d58b3e08cc2a18592891f0ec410584b507ca116c24783b30c260d842ea82031edf167c7acc54b08e93b3e10b8b6d831a06ba2eac6390baa089c7b745d583ea00940828b6d02ae175222dc20b091e12d41d883b30c260af40a281eb0c72116c5e6cf9500560f940288b8f84a6085a5b6cb8f09be2e2a2eacb6709be2db222dc5b708b5082e2478137096a0ec41d98613074208241e9820b011e02347678bcd0baa18943e88f951dfe146427885cf0b8213e43f5822f050e24dc4cb8995133624842c087731eb2158a77fc9931dda3f1c4cb45d58c260e8431c85d50bbe1f447ca8efe9f7b08cc2cf4eff93263bb477f89969f2b07a40a180c0979b08245e68fbd1f2a3f32502c2cd0ee6281431f4fcd87423f327b7c5b70b3e08cc7b74ecf84623b3c0b9801f01813f364be89811dda3f1e2ec8efe9f7b05140f58faf8f9200aa7d5c60d1dff159c77f4bcd84122f347cacf950a31366e6cc84df1b353e5627c85c10aa23e7277fc4f5183d3abe30585e5177d116e030845a9907) (ReplayFast.packedGroup 6 0x1c7c3a7906b041a0ef482c85430c963a3c844898b08f62652747c20d077a416432585fd1d1d41ae4c489a308f6264c830c4b90a3d3b6e2b5855f117208341de90590c9642925ddc60d095a176c75183a107760c9c8028bbb041a41825ddc3a1077202f41dd8027200a052425683bb06360ca419383b90bfa18342ed8ea30742195c3bf87710e9e405483585430a3215445dd8edb08c6121c4b04bbb857a0e8412f878920ca192c5dd506b8c1a176c830c77f0e9e268c8448b49133940564bb896f21124182802c5db0ad241dc843897712d6150c80a8970848309042bb8575200a15cc2b283a11c7225a44c0898512fa12bc83389830ae625f42ec89810742426a833c4f50bb225a425785fd213e195c39f9096a00b09041d090050aea15cc2bb8c1f895a38e460f5005a102419c3068241074242ec83585750ae60e842569004a17715d42b9896f010e15d42b9896f095615941d090bd0dfa0f3c198854b12bd42068409067a0ce0902840c2410aea15cc1d090bb07420904840860d0aea15cc2b284f70ab61d4c3aa873f217a36bc835887ca17b176c4b784ab0f0942062ba85732102160485dc97120d62672840c977134641ae2559094a0cf15d42b985770742231445e88cd09ea0ce483383390a92152c46588bb08c641aa833c5770ae6231427a8575117a1594799855b21021d4a561c7470ed9157e2b3856b118909062af84b50a3e419c2a79067158609042a888bf1c7226044c2897b130625642b585e51f11419e2af84b50a3e419a85bc19f10fd419e56183a1130a419c4c0897d12f61764254909aa0cf0e841208ac3130a22fc4c0897d12f6260c5e6856f09523ecc2c0897f1d5e11a44ac842721653a3e4cd89af094a419a561c55f096a147c5614dd184be17e41414ac3848237445618e8f216e42aa7efd0891fbd42de85b90b98a9e26aa85bce39095a176c1d0856b0f0a1d5484490af8a9e150c4d350ab8a9e232a747c54f135d3746120855f096a2b0c2a884ad0bbe33ac2ed8e8f20ce42940c0899712ba15ac6e850679c72176c466899b135a15ac22f86570ee2419a747c4ad0bb6255445c8951129615ac74750a3884e30aa81dc5db2075419e764854313513d4e2fd8f529e83176c7a0503b894a40ea561c55f04822b0a7b7c10116f52b0e25685db096a0ec430a8e39158623244cf856f0cae1cfc7b789ab0bba31242aa8963066a109c2f98be5055a174c27885069edf26b425687e1096a428c4b190672156254467585bb0926050c75b8f6ea1570bc42729028a0cf192c83350a9a07a2542851c5db1ba12b0e71c90a321522b0c76bc4ad0bb60e847d54ac387422b0c25685db096a18544d188c5129a15ac15d8c4913421e143aa9089133a176c2a5895f1ba3118c7574ac39586159c25685db096a3ecc32b87711ba213ac857854b0a92176c25685670cae1cfc6f889649ba337442a590ab09ca257485b8920958712b42ed89a3118a248c165856b1dae195c4ce87710a96257c56190b788c6180a859c5f706ee1142857c1812159428e71c90a9214541ce8398954a14712d41d090a3215e159c25685db21633ecc32b873f216642c285ac18102f620da859c54b0bb641546f890b3033e21ea859c8cb0aaa22ea858cf33216216044d385551be22582858c9a91b5e2232799cf33119942be2b384ad0bb612d47d986570e7e37442fc90ab09ca37c44ae8377084e1142855c5db095a159c32b873f2156152c6f889669ba3159c6e884e5215b266c2c089949ba3176c25686570ee2117c6e890ab895a176c74750a3895a176c1d089a3118a15ac3c287552112267456185fd09ca428a854ce390c8a192c25685db07423eac85150a7865a3e82852c1811185428e25685db1346268446289930bca15ac81d50a18bde17647c64dd9895a376284fc60d210e25fc5e69090a13b15fc2cf509b9f6616042a4897ea13318347bd4fcd8bae3f3284bcf990a96256284ac5db1f55424e2a88962a1231e143aa9088a0b702cc82d48f18ace23c2847c953211b06044cc508b88c62582106c029003a083282cc0bf01664162844c4f70b02156a843c56b0ad222f2834c4f520ee18342ed86570e7e41a4842c3390f3541a64bb89750a9241a2802d0770c1a4012841c65721031cfc3cd50058bb625dc83486570e7e152c6f889569d1f117c7574dd58a3e264a2afc55f1baa376625789689bab12b42afc3a1048237546ec855f2009311e7d58c47158715244d0490b8576097c16b82b891e7242c2b7856d11e5242e4858571158523c62b5856911e1157e120855f1baa37641d08e8ea0b7191405f905984ae4192747c5db1c72416460f8fab0a92311a0fec6b903f9157e1208dd51bb20e8482e905b0bb6201c30a8e39183e3eac4c984b117ca0abc2af4c1f8bb63a3a2afcfab0abe307c4c98c470afe13c432582db0a81375601280271ba9416e71c85db20b63a3e464899f12e615c419c80870f0e1bfc1e74dd99bb23a3c014820d86520c6c1064e8f876e3a3c0cd818d20fd416e22f85db20b541fe28c855106b9090612084a920fe090424d851f12f541fe2568240954f12b425484af154d3dd62bf8f74a0fb01240494a45895e291283dc4af155941e62b38fcca0ef15a483ac56712dd41ce2c0894ea0e3160481b506f8aa22462836c5690ace2b12835c79b1cd2)) (q (ReplayFast.packedGroup 6 0x2c762bb8bdc8fff008405b84210966124c36487ff07620ecc8568997163a23244d6899f135605044b1856f0952412a58ec5751f290ab630a86fc8043008405b82ad1d4610bc1dd8327206910be2f08575097610bc1de8327171d0ab605b842100420ab42f8d05d206910be3228ceb17ba416a156c0b70042108425984930bc2191430a85750c720ab4364842f214e0d5421085e11ff242ec2f88b1ca1771084858cc4f206942be2fc85010ba52b8e25484a315c540be4b684a1130d3a9e75382b8804300848174f858bae3e12850c4a90946261a83cc5e10aea12ec6755063881a138a5dfc5d7177d3f7e2eb860d20f1373625b851e8dfb097c6e3420d8aea0d4c10683bd017e4062010c60d016e17841d084210966124c09b802119d615942bb85730aea1bf40a08975119612bc34c46fd8042373405b84210966124c2f08ceb0aea15cc2bb8565026e18341d086fd1fbe02dc2f084b319d615dc2b98575074218342108493026e15946e686fd0bca110c1968ea89fbf15dc46685d720aa067c44646fd8bae418c37e896e9cd339a42ff46fd8f0a186c37e869b2141373605b84b30bc233ac2ba8dcd213d2b0618d86ff809e0d7a010c0b70966008437f4abb89522992010c021016e3f7c85680b70966147c1d085431582186425784a91b8a2aea7efcfdf004202dc856c353214f108425984429fbf02dc259851f0bae00848538fdf0c1a0e843bf874f12aa4224855c543129d3f7e306877f0e9e0e840c08fdf1335429e2b48dd5928a1ff60c0896c804302dc01084b30dff147c8474021804202dc25986ff0c3212a46ea80b7084212cc22183550a3e10842598443065a13d4249842f0bc218541d087d10ffa09947d0873b0e9e156c85685f71639413e0cf88828dff147c84f46998f0e021c34c86ff21410086010855f016e108425984932156429c3648943209e147c4a5504f8bae11a482750a78bae12cc30686570e7e06046ea84b30842429c22150ab8abe175c09b860d0742147c3c386990dfe42bc0c08945215622e2857c8c312da42ae04390a1879e056c19680f50891418e4b7808711893e36254899880433e3405b84b30842124c01083b1076612a42bb85e120c61f447ca40219f1a15dc01080b6a0ef12bc2548abe957312a455c4a47895212bc5234ab9895e2ae2560c4a9095e2b027c6c577016e1784831908f016e17842bb906319be05042f285e10aee418c84f90771f19427e25484af12d9426e257896ea0cf12cc2108f0180a201342244cdf92aa06044cd4c0f89821c8c3c98c090db71b7409b8c0e82ab15cc10640b782aa02dc4c0424185961b6a05bc0b70a9e0902568c23f0db5090605b854902aa09044bc84a312fa25fc2ec83a119be2612554cad109422ac2105c5690ace2aa205bc15504820e841058f010bbe15cc675848f016e12e42a19066a03340640f7506792f2261445f897b12fe15ac84d448f8ae60ee41dd8401091e0832828c56b0e7102de2ba80b69e03419c105815504820e844bc8bcd130626144be85671dae25ec24e84c11e0225fc2a5895908d24142833c20b02aa09041d083b90802419a84dc4c11e01419e84a860d130626144be907720cd42562bb848e9b8b371484450158ad23c027d5c73518093e363068f8c9d53159c7548fa09db717dc82c420b8416192c0aa82411f5625f42b990151db53eae105864b212e05544c28241179a25e475183a1077625a419384a119be2d244bf420b848205544bc897b093a0e844c284c11f5615cc84d820b117e15ac84a509b874225a42b490958a863c044bf4fab82aa25ec1208979093a2f341d08fab12f93c068448f011d75422e2b78738a0d726344cf88c913562694493860f0ade42827c3c3351f421d0e7c387429db715cc76d506983223e820aac24102aa15dc2ba83b9077602fc01481ee879b15541e65059839a15021e6c99f132e25cc4d283cd12c5406627e9018a07f117419a8438a02b177c3258bdd09720ee41dd906506520c6c1008518956f127c2558ab6a00b01441b04ebb8b0217ac31e4c1f86723102243c19f1cd5055612083a1090e055460f820d0776150c2a790051dae15444d6898d1356265c4d28e471d7611ea802c20d077a401482c4c1f890e09040aa84ad0bb60e844c68e39135a267c4648c1f0ade1dfc38f847b20c2265a0aac487095a090410583b907761004194831b091e055428c820120ca4016325902882ab0e841208487095a082c4d6860b095a176c4c68973133e10742b683390cae1dfc3c287110e3e1bf421e8bb302aa0f3a76dc20d20b20ef276bc64d212d311e22f89f8977703dc4204487895a09045dd848704163b5c623860d0bb60e848584c4784822eec24384ad04163b5c30685db07421dfc38f874f20d6153c6234ed78ad642ac2af4c478a8626bc84489a6890f12b42ed83a1200a121c2829068890f18341d0877f090e1d3c80a44878742311c24390ae977712b41d0909504822eec76b84ad04163b6c30685db0742195c3bf87710e3e1d3c83585430aa240fc6029089211540fe4d4896708c63b2276dc3a10ad6157c46685df19d612e476d88c30e46117c81f4ed787720eec05f84010052123c0f74bbb9dae2eea84bc4b909c942060c089869db7230423d88c29d1f152c4b34bbb8c1a12b42ed824107422eec1058edb0efe) (ReplayFast.packedGroup 6 0x7c00b9143820a04b28a0c5cf0b820a0a89fc25b058a09ca70ac3eb1c29156e2b3855a8abb159c2ae4fa18ace3e8260cc5791831022606480889fdf12c47f746078bea191c30340ad8bb202b20d1c05903453cee02b8f3a9ff7193c6364cff80ae33fa1efc1d91ff50f761ef863307b944f61c8803500d92dde08d8e1507163a4c3c1801100062dda89dc0810f5d422e2ec908a8f2f138c3cb8ec2887f176c21f51398942195a124c217049207d289bc0451dbd44d622b9133a1ee1152815c907205540be2e185c501e53936726902e93df0c64483485d90ba27ba2c8c59103e9281e5038a70a26337d40ec8cdaa25f0ee4085507f89fa41fa82dc5fb20b544b666a859ea257085c12581f49fdf132c5f24d6390f611a44414ca19ac63fbc650512986a60f92893c611128144962d58ec2a0ff15cc83f512382ee0ae288dc6132235448616382a0a23f06cc085511d82520a6288dc9071f4d446611381f09f4f109c7d3511782aa0eda889c0bf2225445611f81e49e2b02ec78a4b1599aa2c52889c0b304ad2eae0128baaa2230c6c01550b1a16228642318a2aa163117c858510f897e4032886c3bb09f60c6c28c5107a1f208e47ab507f803600a483f4c99a20e3264653510b9eba002437a510984a2085a883c115024232d2882ccd51039440e32682510616440611881f4945328a408550ff864e0ed242ec85d08d243ca87eccb1182e43ee11a81cea1f308e42c950f788060dfa503ca3b058a281a87ac3b307b543ce4e389cb08be274a878c8a1115211744574fe18bf63152508c5f9120e174a4dcc9b9142132fe16389b095ab2b5465f8fe11bad42c62348a14a0e705dc22c502b8bf640aa471c8e508be238a483c26120e523f6474890708ba23f266ac0b10166164a56acad519a941ce131802a909f08dc0e7484d909e21342368a80909f119c22f884e9c5b01647164f9585321322508ca11059a270a429cf9510a642c45694eff947e04d2570d07312a12b560ee81d719912a8e2fd842b04c6174a52bcaa321e22b5251fc12d053127be77f89ee93d327a45208a5708ba29924f4c9e908c6117c51f4aa395462b8422e8afaa1e3118c22f8a96a1df0b1c14f4cd59bde3f8466a49b985960b1c4dc50ed81d603b42e950eb88520caa874c25b173706fc7564af3915e06fc5794ab78c022f0c7234aa9a022053a42dcab715510ebe7428b9b075e3a22428c85b08c6119c428485b950a11bc42d50e7866a41a281ac41d093e40d2872c97709422642871c0b1015e0bb22adc4f50ab5438611582eca1bf182c3068adea1bb0b2c17a50d98672436285bd0b7117d40d681a877ea18343040ff4c538c8e314a86dcdaf21823e4a86cc33514f5435e1998db2a1ab193418549df8bee174c27fc4ff13bd06c602881b0a1a716cc23e46db8ede1db43908e5f0db611f2243c4f50ace121a3c6c5e50f1943460288a00a19f15d41f250cd8ade159c489420384061572865c751176f0e845db50c984ce3a9a863c1171b5543167cf86710755430e2ba8c488abb13d42ae4efb8c2a3bec7534607851a181a834c60d20d1430635d8744a17f067c4124723866a1c8a7c3c1bf0a491c8e391875e91e711747c348f191e223ca85ec2911e8d41562ec9054a177115422b840309ad2e3e30a8b8ea16311ac54350ad88ca2572843c5d71d5d41ae1ff83b8a0b710a42e9504b87420cb41ed50358e3e11f2391c7230e2219b262acc55057140a611f8fea9ff31ce43c8863c960b182c3068b049fd30ffc1db4f538c1a1ce2556c18d1a0523ee1448c168e6b1cd42ff48ed91da15c42b488fa91db2ab42b588ec9ca7421c72988c88ebf10743af45f1900e0b5c2f8435d803600a41ae4f418b523d027a6c5df1ea52af620e8f4c91df2af42b4856b11dd2af655e857112093e567ca88529f47117c2318467109d27b62f485e713d93e56230846515292b5656a846915113bfe4fd845d13a527a64f48a4e9c8f179c4d44a3d947a25944cc845d130528f651e8e4708d2256251ec95d08c625ea4f4c469147921764f484631395214e432885308ba217276dc5e50bd2179c5014eb38c1e18344c64e538ae225ca726c4a7093a25aa6e6c2b904cb0994133802a9a07089c0f74b8f9d66174a566cacd0ad215ac47b4acd922a15c456647ff89ee1bf62c0855c8be317ec13f43cd9fd218fa194c5790a31083618d83ba804702dc6e685f100420e84011898d132e127410683cd0042008c4b9820d133e15b42f883b908021ffc84a8997131a0eec19480b7135a175c4a885e50982127430a86410dfa40f2106c7ff0aee00840118973132e17c44c683bb06360ca41dc80b31d46154428c8963036e08344d647ff8042265c2f8898d093a008c1dd83a102aa1ffc1e6c9ab0a920f323ffc0210be2008c1dd815500520ee405f89970652100475180b70bfa263424e82ad1db641aa34cc60b0bca10be2b68f7a841b10342608e4d1ca60e1c68140238be2008405b8575085e008c4c689ab132e267c0a0849d041a3bfc464420d893a15bc583896308d23abc4d640238aea17c405b84bb06a608347d18443004607ac21245f1816e12cc28f80b70d3210842f88699016e1084364854921611a6605b84b30842124c09b80210bc20e843ff8b8f19d615942bb857312e6427c46481411c721a625c7c0212051))) (q (q (ReplayFast.packedGroup 6 0x26dc5f54bc1841e2fbc04d85e10e1621ac5f983ff17820ee4047810517aa2ed65bd815117692f062468bc1176918262ee8608978317840a88b7b1763011c082436386c608045a649b78782455a1b1c09b04a207dc1b18391108708045f74363806a17741b18bef169e19d47af806d0c13044c8224363806a17841b1806d0cce055c3398cb9169e2e2a1b1c5e10226048473c91b88137177c2ee82511ab60d8c04d80e923760a64149811304d618245f88b95176a210c3468e930e1619ac5f780cd0bbe17841ca84e12366463c20c460986c603342f085df1762182400c802706c2177412891bb05320e041df829304d6044c1b180e1136e36b4332866f1e621c2c0868ba909c210625d8c36304a217748dd829304d6026c14c811301d203344db8bb117822e7c4218e930cd6466c6d64bb184a217748dd829304d60a64089836301c226dc1c98dad0cca19bc798870b021a16645d48bb107de32924dbc2510bba46ec149826b0532044c04d80e906c62f3c8e08bad136e36b28ddc09b06c6018c2f081330201026e12885dd01360a648dd8c428137044c8dd836300c6177c6ad80e104a22fc40198e4f04d604c45d6809b02123a4c33591c100da034463d51c186c6009c00c85df0bc20e041b08c5f237f0e4463d409b84d6029404d816d166e314413c8c149c9f177472751bb86c6018c12880ad025a46e62ee829917052c960688b2486c700641b1865108652df60568b7c86c70d8c59a4b13967202b4586436384a2094c00c91b9237a2c3c13585df1ab62c5c08980e1004e17742f0836307020d842ab859902c20424595851b167e1a2c1c18f03165e14e458d82230312072a1b1c251237a09ac12980192372044c07091bb01d22c3c589816702121a343858362a37b17741498b2286c70d8c06a841909c22ce21b1c0270032177c2f083bf06c62cac1e48093161146ee5868157040a2c228dccf1d236946de14c8c16a36b177414c8b22937b012c4de51b381a236b489e8be6a363398467f801106d546be0ba848502951e5e1668796a35b03bc0a34cbf859632fa8d5c0dd2353011403c501781ba01f26bac41f202d03960728d74a34f0d3c59d4fb38bb23eca7bbc2c71da9359e7bb8d669ae33d3c3e445158a2a35c28aec427093109a6014802704d131262bb8c48a02712ec1a9901318312e8e3068569095e1ce2515c4a9095a28aa216c027085a2e8c8ae8490a34b12a45274dcd805605146e6445b8af60d6422d51a381b6024a8d0c4a90e71467e19c8fa09efb3df43bd4f8786ea115a36dc0d1019e30a2056c0ad01ea1b6c0964e339342222c0cf88ca9523220c4c9819f1185296e0288a5b06c11b6e2db85bb1e1e18bc31284ef152110d62ef804316d910ce2db85bb08ad0a76317862509dd02b63178625015a0a74233846d09de17844bd429d81ee3e1a056c0ad0bba20fa056c5df0b7a18c42ee85e1106638cc41c8837086e10cc21a8463105e21048ce85e5097e132c41a854b10762f0c80680ad0ede1b6c390882b053a11f28cec62f0c4a13928cdc393072a31720e2c21b038946660468216a32f24bc09e895a8dc73c64371519587a60d8a8c9c4f31ea94646068913ca31f0efc3045069804612427d7c56720d12a462ee85e114792a0e5488faf150526f62ef85e113793e1e2ee85e113051e8e01d87a28bdf17bc7c34b8f856e122c5c7518d864e12241de502b97463106136849097eb31045fa4de9998a0e346f44a33803628ca04cc04701313a7e74f8c1c8cc340ac01540b5859a17a405a86611785448e0ba9122a1ff109c87f40b5837e02d28c5c41f231317ec22b51878bc2184c2598638a30b13040a75183896205228c0ca290636042a8bfc41f181539a66f884631cd145f67bc84b71d3f013c2214d37859a096c14f40c983f2032474f4d3581d203b42494a6b82ae34da506c15702a234d20e4c221039126fe5358a0d059a26fa009c3f9002545ee0b180d50d0545e611981f4a27f17bc0df913ea2ef176c25687389a7705440ab8d3a9ad335a46894d759a46054c6ba4d6f82a635ba6b4c1531ad134de0a88d36a2eb248c0cf88b49b5b00cc0364caf995e049c08d8dac84f7074c0e7827b1d9945ce01280fc9727063c5c95171809e03f28b7cf0d03d945b61ff848d1f9145ae0c98168a2d31314070916788e605228b2c21d1e2d1a062048680a2c700bc0365161874212428adc01922b5457e12d82a0a2bb05d40a3515b804e0d7a8acc1151a2d299e0c9822f0399219e20f84549097219c533817d1095219e0c0817b10cd2ba61c48ae8846f08dc0e94243819e090c037515787d2104a79ec5d91e7a169c2d290528c7b179c2c0863c876b0ffc1da515585be0c123cac74d0f29454e2bf9094a2a310ac22b514f89461ce28a6c5d7095e40e28a5c7550ab9435615f825121a945260289110a28f15dc675506da0da2bfc2b68aca97c301545f051459d9a0742818c539166505e60b7817896530fac7eb47c987e20c5c1b547c782de04423d1c313070a198e21b833a8cb712cc594443b819e01ba13ac0cd0cc600c432d40e78cd601b2071c293026502e607380e3087502d612d8272802f17cc3f280170bee02e405a87db04ea135c853832d0f8a2c1c1a787c720621f5200bc5f30fa2017400f80170fca1f2422f91450f46040c64c514580ba) (ReplayFast.packedGroup 6 0x26d4686436d87da3482033c36d1cba019a1b6cd0d07f20db21b7cb611a310db6533826b1f76349c68680af0176194c68e836d0a36073c014836e8ca702ec32986ef8a72073a033cd0d00ce057405d8c8b1d3a03346918ee71d2619ac038806b071a00cc68e8fcb1a210dc67318f5c80cf3434533837119163a74033437186e2146c29985391a4e34741b683f9823a348a1b6c0af16c6346c1358d2107f20c4c06a83830ff60db468c86ef02e605dc7498e630f8e34921b8c0af0176073c0e9801b005209ac78e811306df2d8c63e8d231a3634746908b5d1d2a2ca2033c0bb00ce074c6868d1704f22dfa033cd0d0a66349c29c8d1d07f2322c03380bb039a062c6888d1706de1524149436f9916345c0ee8d1505f62dfa033cd1d1a4e146c0ae826b021e1a347d4836f06e2019c00680111e7608945b38d18a08b03546904b7f96fe39761358a6696ff322c0668d1916fe34440ee8d150b32349c3fd8d1d0a723ca23fdc15d044a0fe467f87fb16fb00345be837096ff322c06680bb03163f2c77b8d1d0a3614cc69383f916fe397468d49b5936a343a7ebc6a30e161a327e9c3e9062a0eb27d1c3eb0e0a3d3c7eb4f4987d63482782cd2707de035c28d82191a1a3ac41178d129d6305b402b826f0d563d4479c8f65001e072a355c00900161aaa73ac23515bb166c6894a9f953e2bdc22e8adc9c973c1c7da4a0f87da283a6cbc061080605dc73782b51fa535ae0218d1103ae345406e8059008a346c00e880d1a4e088c6908d0d02c201f40898d2301aa35ac1c784e107de347c1fe8c4f0bee44ec6878d7108220efc7e190ff08a935c638287011e7e442a6b5c3e9010603541cd8b6300f2346c750801d101a349c63e8d1300b2088c6918d0d09c20e3c0b08e7498fb0e6c29c8c7d06fd321602e80dd018131fe0b1821d0de931de18e8c8497072e0c06a8d7118e31c143518d22987b16646934bfd8432086c10f8d1322d6349a5f9cb830f923d3c7a88bcf82de34325c8c2fb1a2d2e2e1f78d268ca7194c059839b005214e41bf4b8981a201ba5c3c0d7082d2e0e1c48d228eb714bc689875b1e9e26fc5bec51b1e5126fe1c5832787f20dba175c2270ba22df47c78d130b9a170c19380bd08020ff41ff8d271a3a1504692852105d6346431d8287137d0c9e193842707792df60118b7187fe46325b3ca6716c309e468b4b5b84d61d961728d0e8b373484297c52107f2035c69186a3071214bc382458381ae088c0ed80138716004a103c1611a19061e10d80590b06166c3b281871a2207dc1038c771d620ac47534a6b81be058c5648d1894a3343474e8bfc946f05b468649f785e63462297cf4f06dd14a6297852890b30e5c4064387870e33cc1c58e4a870f0e0c1c38d0090a718344fb484d90a621347d1846f08d2216247bc56f0ada23da516ca6b1ad5281e82788ac940729441638a2c937f26fc51b82c5140526e64dc8a06969b2fbc5f383c916992d4e2138454968f0fb45924b0f920e305a584c82701ee22fa4fbc60f0c2228c24edc9db1b2e0f1469049db87920f0468f436381a227dc4db40b7880a164a04dc0b701361784128836304d646f435389da944f135473949db84a217741b1826b05262e0c0568e4e8d4f0104082436386c616dc2dd8f290a72115a1b1c0b706c62c6c60a8bff144e2df21b1c36308651a8e1f584e10712105a1b1c205016e177412886a70532044c3518b0f161201fc0638b350b322cfc11183628d4708143538a270d451dee00e837e8d471dec35189db015a2dd24edc05903ee05840568b430b322d943288b91170e00b411183c901951dee5b5815717191a9e05b862f0b6e16f412982510aee0a0c8de8b5b02ae2e0c02080791886308c1cc8c3f07ca30dc27083c913b50d8e1f787fa83430fbc59240b7840a0d8c019825103421a9c068877b00da199479880b716b61774149826b16ba2d1a05bc6a701a206841b180330ef601b43338673013607dc7a48b4f077e0f0c5a982510ef606840fb86a701a20d8c019806d0cce19cc5a786651e62026c2ee85e1052609ac0ab80b7020a013c5cf8b5d82c2043a05bc77b034207dc35380d11e920f0c1df8363006601b43338673169e026c31785e10b762e1c05b8b8896a718bc2f085bb186e30f405bc31b016d1dee12885dd02260a642f0810118e11a9e2ee82510d4e044c14c8c3e8d4f068404d85e103ee1a8c082801d009e2d9c0628f49077e2f3a351cb8b02ae2d9a0d0c3630bbe17740fb83810b32155c28d877b18fe0684608853918ce0e3463d41a183b23f5435386a303411dee2ee85df0702155c2cc836304a203441ca838b16a61dec5ae81130532310a5aec5dd0bbe155c5ae8c150a7231aa3bdc39507220e042ef85e103ee199c339877b077e0d6c62f4b538a362fcc5b88b61022614e45a981d916ba3c147ea4c71a37204946214bf38bba0a645ad4bcf979e31c41e28c5c979f18bc2f085bb016f0edc7f483bb017a02dc0a38492908717748224363819a0d8c100860997de0e545f8436390860d8c04d8609040217845f38b4d02ae2dec5e0c04f020918261b185df0bc2083c5f3804b0c120c6c8ca460986c6083c5f3804b04a2182404d85e117d62f040368031020a2dea5e0c3e90cde1c2c6528bf086c7094401a8363041e2fbc1c8860900da3d7c33787051782)) (q (ReplayFast.packedGroup 6 0x7c56e4077803e344c0028d1d1a1a028482282331a4e14847588d19045639d468a401f845e01dc68780f1004e006400f8025168a2d0c0e681cf0a5a2842086c0051a3a038468681110f8e1a347d4810d1a2605bc050904516fa3ce2088c10d1a2609ac00284bf00ee343c078802516920742086cd0d022209bc0868d188223001468e81111a4e1484686816f0142038482286ab1e7104360868d15044e019c13589b51a2d04460868d15045a0444073c0771a1e009c012808301ce347a088c10d1a2a4114686816f014203847308f3922b209ac1378a271a3104360888d27004a04348bc4111800a166c68e410d80ee343c68680e105360ad468c826f0f8e0fdc16940e7880207d40a283bc80ef04dc8179151000b34340b08d0d000a04446898d1704de34641358067046201dc4da8d1480ef0284069810d01ce146c03b8c8b03b63434002826f1a3209ac0c381a101020bc43b241a181a6061c123800b1fda1afa088c53901cd01de073837700ee009c00c81c900f202cc74b842b08a9043607385311b2e349a073cd21004e04341bf83811a1a03540888d250342322c74e80e7014e059c68783971a3644f4337870b08260efc7e189da81cf009c0d08c8b1d3a035468680e11eba039c74983ef0cd6349c89e88591a350686013810d06dd044606a8027021a0dfc1c08d0d00ae02840b783ed07f235c443540e7804e04341bf83811a1a02840708e9d1eba3984749800101cd043668680a101c20f9c20183fd1a4a347c690816f0106035404ece6100ef0fe468640059a1a0284070800507ce100c1fe8d251a3e34840b780830b090016690802700ee0dfc28d8d0d014203540888d251a460a9c64581a1021a3a741ca8d150d163a4c04e8f030cd6344c036800503950a9e08e81c88343348c050810d0d163a4c74e8f03072a19ac153853f1a25044606a802700ee0dfc28d842b1a1a02840708b45168605bc1f68f3901021aac6878d1301de05a203bc1111d2619ac0d08c8b00ee344c04e8d151a423a74153c0d3227a40c468d409d804a0a9c114853c80ef068464581111d2619ac3458f030702028429f80771a2a027415341a182221a3438583810732348468d8d2309c22d8c0d08d15054e2d745c54077872e3a7403b8d208a7f076c21d80050385044668681610221043668680e11d3a0432088cd0d01c20442153c2271a1a02840708027003e019c5a28b43018232140618c8b023605840848f3b1d260204000866b1a1e01b407780f1054d14f66cb8d270a7a073a23cc40307fa349423b8d1e86df0e6c1bf42a7870226ca0b4c53b0a7e174a050c0a1043200940e680a102d2349c112836e82d3028410c802502d1028e7ec88068143086400f802500ce344c10d8d1501422d7c0f740a19a26086401281f50446349c2008d1f080a347418b84071a4a007c690821b1a2a088468c80a30142038401380190536099415a82a71a1e11dc70486910d2611e41d58d1b0f1234440c4801500662d946454b4789b62d1a72ec05509b60fb406a86f50e02225c5b183bf1ce611cc0554e4b82ca283a6cbc3ef1a4133fe0b6811b19fe392c06a815d82ba01b267fc16d00ae03540008007000600cc0848d110d1a3cfc7908fa90a361df468e853d1a4e0fbc1128f508877076c21d4ca39a3a0e046918fa310d52ca603383ff073e017406e865883431ccc7d48d1b03422ca468e41a18702138406a81a11a4a0fb40b28a6b88220efc4fbcae51ce5068668d84e1073627dc6458d27006a049c0d049f789c20354202806104760e6c2988b331916037c68d8127227a19ac3508a6b159227dc0c24b6381aa347c4ed83e908212d76202806716b308b464247af823a0164041816507da138406a806704361a0c3d78e610e6645a46874ae588e61312513c23900ce26d617d82ec8ff30334093806c8ca333fc1b541c983920dc600e86511a2a2ff406983211a3e020c18c8d1b1a420f744ed83e91a4613841c784110ff21c0410386f4839343dc0e485391a250ace0338219043e26d20e4c4031a1a113487b851b00ba019c5a28b431a420dc406a852b0a6226cc693822322763ac40e48d0f1a3235ac159807914223b824dacc851a29072687b851b1a1a05840e48d1901aa44ec6cb8d0e86e334841f78370839309bc65181c886e32034693406786e2322c03383811a4202bc69191a9071e346a1b8c0671a4205761ca8d2280ef44f468d40679a46019c6898d2100ee0fb469281771a3234340ba8e6306e234741f48d1f01aa138408e8b590d1a1c2c20c83bf144d01de690815d00ee34640b981771a1a398c69283f91eba1a34329c70b10d501de69080d500ee34340338d131a420c8e06a82211d61070661e8d1480ef146c1b88d1d0382322c1cd83711a3a34840338d13017a02bc1bf8c4f003a0c641918d1f07ba01dc0418ea1022634340d18d1902e605dc68784991a4a11dc53a41c1936a019c6898221038206f468c8e9d16c6194a4dac51b06e2347405e89b51666346a4dace9d1a42019c689805902ba00d489e89b50cca06fc79886f50012042468647fb87062b921b8cd0d1a46348406a8fd7023a019c6898b5d06e21fea62cc26f18b12dfe089807c96c73c1c03849b59d3a019c689805902ba3c9c0408d0f02e6294468c47fb84de34621b8c15d02e60dc4686465382e6) (q (ReplayFast.packedGroup 6 0x30c0068c8b00aa343468c816d00163d447b28f3f013a344c1378109001e3f0204ec005001a322c04e80331a22062c00380b1039902766868d1902da00346458055000e030c0058e9d1e4d002e0028d191a1a001c058800100160274688818d01e202843328f1f021236ec689410984de070a078c0070162003464581db039a344a050c007018600346458e9d00d502760028d0d1a32003464581dd00ce344c13787b080cf299c002c0051a263484006800701be00340788c8a805b002437a8f511e7619947b28003001e44f403681cb1a360e2c28d8b331a3900260038d211a1a030c0068c8b001204245e28e931a3619ac89e4005800e34340da8d190186001403385fb03f60a1c687825f028d004e26f84c6800f00b468e80070026100c5e78d24802700b468e806100ce004c7378d18802728dc003cd21013a00b468e80610026001c689821b001a322c0ed80d300ce028468d8035072204445f086650106002c78f8d1f03860ff473781c88143348404e802d1a3a018400980071a26086c0068c8b01a60154033831901423d440418d1f07fa39bc0608d1904663c140168d1d0106347c1fe8b32814334840168d1d00c2004c03380a1027e0dfc73780c11a3208cc782413f9eca003464580550026034c04e80071a26086c0168d1d07fa347c0418f9f0d1e076c2018d251dd21af412382f1017e019c0b78d1905da2fe4135829b056a070c687800f08f204fa0b7c013000e344c10d80d3001a322c02a809d005a34741fe8d1f01061a0c39984031a4a34842028d270c76384469140a1801a322c00980071a260e040504111806a0e445c4409d9a420db46928013000e344c10d80d3001a322c0ed809d1a3200b468e806107de2b24693402d9a420d9c00980071a26086c0068c8b03b6034c0338583030e0e2c1f58d270466030468681110f3a00b2088c16d1a3208e40028067168a2d0c0b3816f1a1e349406085970b2a0aa431c810d890a0522016c055145d001e1178d21002600346458067168a2d0c0888d1d07d63c9428d85330a6e14b4693821f021a001c0ee8d111a2e1d6c77c8dbb0b1a346413b8d0d0c76174c0b68d250376347c1ff848918c5001e069800d191606840168007006a00cc3be8d1b1a221bc428b818b0d821a740d6410d801a322c3328f19137d004e0068c8b1a2a004c0b88d130a7204320e4cd1904de34320b8c00d191605c468b81d91a22348406a8d150026018402a80670cb207245e2840307fa101417d8d1b1a4a347c6938d190722020c1118163141d05c669080d51a2a004c030817100ce196411383e708060ff42028d111a4a347c69380831faa088c7818e7d1a19089e6908d15002601840068c8b00ce19645e283fd1a36347c00fc03507220d8a009c01f00ce2e5c6898d211a3a003464585991a4e088c00981d91a22089c1288a251d6d089e0068c8b0b32349c69082230026076468881c9844e3f9200fcd1d02e22d145a181c904f216646938d21054e344c2dc8f2914ce14dc1598d1f05d6007c2e942b3801a322c06a8f451e9e31c2153c00d1916088c00981d904023442009c00d19160354009427984a207260b885991a4e00346458d212226072468980e79a2e039c53341c9801a322c1c583e70446345c17d8d1902c606ec68f83ff1a4a21ac31d8eeb0e1106861c58b8882e334840b885991a4e068468985211a3a146c0e48c4f1a3e0fd4030800d1916019c06a82270cb2095c20182011a4a34440ec80331a4608b61ca84db16422e220e4c1a11a26166469382231a42072403380610cb105c60d08d130a36019c2cc824d04a2349c69082230a42347403081710cb2072620183fd1a4a347c041822c82e303540338d9705e2003464580550392313c2018d1f1a4a020c5c88d190c7605c432a86d705aa0a6c88c422d872e346c6918381001a322c5e78e5c8393018406041a18a3600340868c8a832b3b340e7400d832a349c0068d1d07360dc4406400d839234545fe8d2101aa343469183eb02c204741c481a1001a46c20cac1c91a2a2ff469080d51a1a058402b83ef032a3474691811d1ae21a8a0d0c11d071206820cacd2107de072468a8bfd01aa34340b0839b1a2e0654689822d0106020468f8d0f189e146c3558eb11a3209ac5d7422d873634341168d25054e348a116cd2101aa0fbc6868057039234545fe81610d061ccc68b81951a26137c20a83bf045a27dc68f422d839234546908d0d0f5e348a0cacb45168614e463e819503260c9482d81d0839308b40e48d26845b34840338b5d045a34745c18d1e83932d9468d80dd1a420b4c03c8b7f003a348c270838f056634740e48c7d09ce09e2159cd211a460e3c1f780d51a1a05841b38b8306261944159845885a72d9468d8d21073634746518b831a4a2ca468f42b39a3e0ffc1594279913a35ac689422d88022d620d0c1610ca1061e68e8d130436016c06a83e70a5e349c20084071a3e34940418bf28223064c377410d9b423484078cd1701cf09ac13c8d0d19fe3462050c1db01a63d7c74e8070813b34340b68a5080ef0c6442c401f84ee345a002c0051a3a3d2403b801f1a4e039c8228d0d014203840b0809c803f04346928077208a001468e8d0d0142038400c8067003e3454690816116ee322c64280dd07fe3c7468f81130106398200fc0051a3a) (ReplayFast.packedGroup 6 0x25cc15f86910982263421384b50c7216dc22a465f82b2265c0be8bcb051220f232cc65f0cb11a46345868f85864352345c78d1359149e2bb8b6d22110c1e0ac899708d211ac32c89aa81e312fc4d685e501e10bb607d8351088d03c60ac8997135a0c1c4d280f1135619142aa854f133e22241768527107a1a2c145818312a11a2e4b180690586249c81e81bf12a2367486a88c88a4f377c1f390a885db26b418389a501e226ac2a7899f09e622242aa89630be6191476187910f261cf4363874b1b5e3e64464897305da197c41e8ddf07ce254449381bf173643a42938259127a0d9c7ec848b8916115a32fc15902fa265a176c159132e0bb40be883c85db05dc32285dd1bbe0f9c17382ed163a02fc25a84d681e303c44b18551133e19e444485d7134a05644cb89ad0cbe117c4c08b0712e6427c796465f8cbe3b242bf876f0e7a36bc84a88c88cf326b44a8900d058640f4163893d0873097c794828481e326940ac8997135a11a4764865f0f1a1ddc2bf82c30e6e0dc44b98679130212947d5904d0aea26940ac8997135a11a476487750d661dbc38783810bfa207411d88890aae177c0be883d01e2249c05a81bf127a078c6758391096a10e2078ced1051203c413e467982b2265c23489a51d921ddc39b837112e60e042fe809f0aad19a60ac84a9132d0c1e0ac89970fbe1f8c28d854b0a92258c4d584a908d21e3432f82251f560c1c7dc917a8cb3377c41e43ad865e0eb232ac4ab183d19461bb863b8bee107c22845b98bae40e2272c4b709c916b62be8bdc8b1b13cc2f7451f8bbe395a0acce3902b225cc2c68963095e147c4d5854f0a92267c4d2853f8bb213cc2b681911f3105660ac90608a3f14fc0ac851e8b2b417422c453f8b1a258c25b84b9096226044b9898d08c60cc433687150eee14fa2c6c64b02b2139425b8981212e25cc2aa89ab0a9615444d2905f133d160e2b2857512e612bc32b41c38bc2070a21cc66d131901ee30a8613081201ec49e813d13190bd62a8899e84f7258c19889ab0bae38e470b4159887226ac2eb85830c961f842ca859f02b2258c2a8899f0b1a260426584cf09a226344d68b5f093e23242b7903882b3056421c89ab08c616344c04159899e134444484391356192c2c185950a7e1de436f876f0d6e1cf42cf823b0fc23adc5af895111920bd41618e39135a40f45bc893d04f6150c4cf908b02b23e4a13dc25f0c2a22244d28daf133e177c1428c17014608a4245827a8b37197c4d645958afe10e44d584bf155226b22c6c64b18d916167298bbe8873133c2f985490872260425b841f16762ccc22b44398a9e267c2a489a5111215544b189ad099626342f984d1099e160c25f864b0fc2107424f83350b0a15fc2ca883d08ca10e438987411b6616322cac4bf0be626b42aa8963111215244d2854f133e132c4c6841d093e16142bf84d1099e160c32587e10c0e314c49389512052163639288c88b0b0cd427985eb18de10e4232883d0c0e314c49389510bde1e545e345838c66308a29fcc05135902860508e508a7b419c50040e7857e1934073452f86b60d840258e848193075c06445258bee115a290c5670ade237a284c4f70b021492263c16502c61e320ffc087095e1ae40ff44c38ae24682244c4bb0885121621084cb17da2d5223ccbab197109a61348b40838f0fbc0e3428185020a0c11a81948237367c08d8cc8882713cc84243f9883e3074221804f06be0c6422b43f785ae097c60b43f58e9617ba1f3c28d1e8d0dc6253906286df0fac5bb436d827e140c75a8fc486c7159c873430788d2102c2618faa85d71b743c886cd0e42434c150416d87fe05b216accf1078633ba169cd2b1b610ace4bf80f710750aa616282cd14850a9e1f98e8a84f3195c2d6850681db03b482342778c8a1ed2137c2bf0aee461a117cc411e95089e0238092840f117c5df41fd80863b7a0fdd0c10a1107363088bbe839712ec86141c98aea192c73341c38c9631920e0cf29050d06ee1aa8678835b16b473541878c520f920b8c42906f6115a0b7c5e5132105b618d83bc82bb201c821413f804e1eaa084c637061103c612681ce81cf094418340a1870e0e4467b409f883e3f6a04ec571010e12bc0fe40678af6146202fcc130f1900b625684a915a5003e314862707b5003630785db2069002e1e9820c801303a40a4400781aa2cc2002c005000e344c10d82230381001e002800d19162d9c68c821d1a2a039c6904005801a001406f8006800b00146cb8c3c800b00140048d1316c2343400380c30162003464581d30a7234845bb8d1c801300346458e9d0012001c061800b1a2a003c17886690012001c061800d191601ac10380010059003e00480051a1a003c0b0802d80163454686800d1c5a322a007cd0d000e030c0068c8b0102027c687805f1e11002e00480051a1a001c061800d191605847848d1704d60bec00580810ec9002e686800702c2030c0068c8b00aa33f2004c0051a1a001c061800d191601540ed81d91a2a344468b82fb1a42046c0b080090dea199400580031cc100266868161001a322c08d808116b60022005c007018600340ae8c8a800b343400380c30166003464580551a3205b40028d151a42046c0338d1304de2cdc0168d10800b00140068c8b001607740ed80f11a22062c689400b800e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c3784859908e0afc4a548478c6e109c0168493097e0afc15e81810ecb40443b2483d9d9a0a12016c2bd002e2d4c136802d0ff616e425484ad188a25ea3fdc2bf19bd00b61fe89af057a2d4c13684bf026e0ff415f801700591f7e36585ab224100b6622860b179a00b439c877f0f221b2c49f8953058e4494890479f858a457a378c4a9210d0ff61fe854d8be6104e21384cb08a90ff631b82bd0de20ff400b82bf082628ac4988941126624dc305843f0aaa24ba209c62b0c6e0ff484f8611082615342ed86110efe1b2c0bd8181106e0f9c72d89208a9b06044bd4413928a252c4a385db0f0a1d0421f89430aa615344a68413129d10fe2ed8331081a117421f815707a10ff62f98427167630743cf87b1045e0fe41fe837716651bc615e86f08503173c14046f18a921bc2229c42708a51bc631b85551f7e10b42f9842706fe115a33cc4ad2349005e3ef85550fbe152c3ef87fb0de2135426984cb097e005c2fd82bf107a159c33c483d8aa212fc3158635107a15fc2cf8ff116bd20f655489a28ff71f7c2a88f428fbf1bc426582bd002e17ec21386370c5618d438984570ff63d2c62785310fbe167a3fdc4d509a617ec21386310c4646b45a089b28fc7159c54947e18ace2a123d7ca530b0229523cec993030225323ccca0315b11bc67098017857a0afc00b892d0c6e18ac6dc805f830224da00bc7af0de20af415f863705ce005c315805f12aa0b346dc854f0aa21e62229c45309211e6614989e91c45017e3d782c50de21d6c0c0805f12da132c3ce405f8eb618dc3f086f10a9e1ebc00b84270c5636e42a88799133228f402f47e193361eac4bb47af857e1ebc3e3c181122d1ebe31b862b1b722482378c6f10fd6248a3d5c4cb20c11bc63d787ab0de201ec2b387c7099606044c947c78c6e0af45f2879912711ebe15f8f128f3317b415e81370c6e10b4213862b0c6a0b343b986d30f321d8c31f84bf0afe124422984590b3e0e5c10883e48f5701ec2b389a28de31d6c3f5896e802f109c31b82bd0f8e2c1c00b8c1d0f6208bc2a48c4e802f1f1c66987ab0fc218ac31186310c6e0af43e38b07085a1bc400b85fb084e1ebc17f80eb02d20a0a3d7c7af0de11eae3e38b070f56155a3f0c62b0c4618c431b82bd0f8e2c1c21686f1002e0afc14c4017884e307400b918b045e0e1c62746f1857e0a4c3e38637057e0af43d587e105ce10b45838427183a110c22983d304da1f8c37887eb8ace01ea3f1cd4f02a637223f0c4272056334a3efc4d309aa2d7a3e3c62b0c6e0afc3ad8db91ba91ec62f984568f5f109c8c447ab884e18dc15e91a7214e0d1c1a98c1d0f5608ba00bcc1d1b721bbc00b8ff6840f081c531817b10c51eae7f48453884e114a3cfd1a7084e17cc59d8c1d068e08bc2a2845321ee115a3cec4270c6e124422c845506420ff42a88e968f130b1c3c64765926e252c65b899a8eb715a403d47338bee17cc2ab4713802e3fc2384c5c50b7a172c2e887ea8de3248c49c82c512991bbe07c80fb005519562b686548a1317ac28446d782c23ed2351c0d50d451296252903e8d8f17846ba442d876610b2360c3f116dd1af61e08fd284df193413746b987d61fea35bcee51df91aae2ba8b3c8d3b03148b14179823205e2349c28922a9138e2bb84e28d23107c8be45a18c1e1682345c3830f3d092615f82488cd315dc895465f8c8a3a4232ec4a511e5196630a911e8b3712d487a45838c263e9a271c2bf2211130e25c84ee8407159c10143ad893e2af21c3c261215d0c1e0268ec685ff03f4080804f214d04360ba80e902190be617c82ff0c710bd62468e8884f708cc5e940a181420e1c1c68389070a33c2050c0a104f60e4c1c78cf484f7390c1ca8cec8143028472242738cba38aa11ac23503a5081e0be8181108d05fe253833908be2fd20acc4a51e82081a03dc07b12a2056481340f18d8e09ca03dc07b133e42e403d899f0aa203c4464868f02b2265c4b1846902fe15fc3b489ac81e3258c1d6898d01e217f417a896302b2265c25a84b312e62604206827a85eb26b417a89270bda05fc2bf807b133e15cc2ef864d1f5a2f9449e813714090bd60ac899700f6267c2a789ab01e20c1c4b982f512c6103432f88c904f645fc4c042f580f60bd2183c07b133e153c4d58307131a424c1d6c159132e26b426083ac860f01ec4cf854f135603c425a8551060d0eb6234817f0afe166a183c5fb0a863e720bfc07b133e15cc326859f135a01ec4cf817f0a8626942f5854f135605644cb855112c611a42ff876f0e1e19a42eb8eaf0bbe1f841288e53060e0cb4287835706a60d144c0866d22362632183c07b133e09441268573203105fe03d899f0a8601ec4cf89a52172222449389ad0bda19a42eb80b50c0240e449e876f0eda1ddc72f873700f6267c4938159132e05fc234909282ff01ec4cf85df0ae633ac0ac8997135a05fc260898d096a4254729417f8e1e01ec4cf85df0ae633ac2eb89ad02b2265c71c86690fbe1f8c345869109c6053c16882cf1192394c0bf83ef0aa23e7c26184b520f2258c338898d1302406c1d6866c80f701ec18389630aaa26ac0ac899708be260458389730ada17643348e390e721dbc5e189ac80f705644cb86591356176403d864d0cd238e44d680f10bca17fc3b78771177e422c2c1856d1192) (ReplayFast.packedGroup 6 0x70612f81c0966f17647aa4b3184aa167a594c4a91ef52a2e09e8a8a8abb1cec3a7855c9643107c4ef4b0f894612bc53a4b0b8952257250bc4a3142d2b7656e8b0b07860f046a84b0b9c4e0f246a9405d80ba33ec1e083c919252b766aa8e2f078a38a2569c18f20452b2606d809683bf067c6d7823f0e8a1ad40ef4abd896a109c834405380a6372a330c0530cc123d602988f48797014c1e5430780a60c1a377c0530ddd1c36029870c81db014c07644ff80a613fa4efc05313bd2a660298c769527014c8a44a8780a62c3a508c05314212a160298dcc94c7014c5f44a5580a640b2529c05322212946029911a920f014c483426580a6099251dc0531cdd28de0298b5e946b014c5644a2f80a63ada060c053018100ae029802a884b014c212479b81ee20ba24fc49f095629d23a1c19d20a905fe255833902fe169c2d487430f3519562338654944f42c45104a258ade159c473415988be0562507c33909563eba32ac6551f05281654390d91531280e2ba8e7e85ab0ad40a5405d85aa323a029c05d00a6400a189c313067528062ba87b093df15a47b649db83ae2c6a3f2cd81193e07646bc47db896630ca3ead0c71b191f1665581d7195110ee78f8665087501861f5836a80bb1f9403085e700b901864ed87da80bb1f14030805d073e0cb44f787d513ef3aa403d49ef8aa21f124edc54b0f8926fe3079138936b15f410b417f8ada05fa4d6c56d09e6420a4d5c64b0b3d26962518f34933f077466849978ba60adc8b7498d84621c222c8c5910aad23ce4798d669303054c0a8800491e7055c0a88d328087010c479807901623bdc0c58a3492e701fc0418d3e8bb717642ed8ad68cc3416c33048f58dde111a479c043031615440d742d39a560b4c69783c91b79218e1f7841690b3010c0d7469b8a921a6a41eccb9178214623e8c3d717391f0630586111475100620083b68f631784585475f90c63a0a391c46308be239238fc88d0e2f067c46647158c1614fa386c2e704ca3152362ce9513e51a9e1f087a107b51a5634a8ac50ae2243234ac56f0ada23d2269d0cd121a15ac57f446189e63e6222ecfdb0b9a306202fc05f08c242b44bd405f905e20dc22e8832802f18dc34a805f0d360af400b84d321421a9c4998555125e176c2a7893906c601ea353c2bf057a005c35386c509a604f4840469b8aaa153c34d46c5929204f449646a780be1a542698017057a0afc31586a70d8a1c3447989488e1b18ac0c086c488c311ac23089588d4f017c34a84d3002e0af415f86370c561a9c362c94b126e26540bd883707ce2484441879f0d8a44fa353c5550a9e1a6c3ce81811292250c4a3845d0e451a6e2f9841f16761ec41fc834322651a5e2ec8fae80bf134c02f82bf211d1a5602f8549057e254c269908c88fb107c221918b07c645fa1fec12f0d4e009421580eb02be43f21f1c31921ed0f2e20f8c1d23161bbc18c8442878f32fc511405f89a60af415f805f126e056e0c0892c80bf134c00b90a100be175c31b86350c221d7c4c3813d07fa25ec20e869b078e1a54386877f02b610f404283cb07ca25b21e3c6350c6e005c269805f0ebe0ff434d898712f6107409e90a10bae1c7c5d9847d074212fc38a876f0d2e3cd40ad8085078e0f8c4b647158e2e1c5422c47178bfa28f4602899a8e2b0ddc4b9469b930e25ec20e813d0c2242842eb832d087a1c3438b87150e3e1a6c3c38bb302b60e841e3808507c225b21fec4d3002e1d7c4c3813d057e252c3e883fd214218dc3188623083e307407c844301f61f0441e876f13022164760892093031f4427f89738baa265241ec6cd0e42457c15089210b663d8460547c18fa20b0c162883d12411d7e00b82bf12e60afc02f813d030226043e0894708be382c75e875e8f830afc1fe898103021f0431b86310c46107c60e8443131a0b0c41e8917059a255241ec0fb083e17ec8c588590632173c41e86ee931b0afc175895493030604479c4c112a90ff626982bf11e60ff441b4963883e057a479c4d3057e05f40bd894a8f13117c70543fd830220b202fc96309a6005c15f805f0f120ff44c3845f12f10ff61fe845f128e261416388f305d50ff64a5899b027a0ff45e14789857e134c02f80170f12252c4c3813d133630141fec3fd0edd1e2600b82bf0f1225ce0c089488f130afc00b805f12c61e240c08955027a2ef41d6478992f2251c3c4898492c703d431b8c1c92a3175c7d7478989821e2202fc2bd057e24b4269805e927b13dc2f7493189820baa493c293025d23ce4bd84c112f1237e08e8c96919304f44c7489d97762612444cfdf00f51a9e09786a70265218e87b8d0690b3462c4f78dc68927133c24948479ed6107c2f987b1072e0c6422a854921ed0bae09e84a305d51fee31b84ee8497092c2cf472580a2145c4f247139d562f02378c0c51ecd134e31b862b09dd124e2958b3287fb0b1c36682a2805b20fc07b8982802f18ac31b8db9057e0ff400b908f0ff600b425485b8805b1fec15f82bd07fa00b42fd908f0bee265449b8921016a220a016c2bf19be00b415f83fd211d00b631b8427005a124c25f80170bae0afc30588470de219e439c8791029e15fc26a84d30c5618d438987248de321644238637084e00b47a582bf0de211a4221831b084e124c2698f4b12862c1c1db46f190b2)) (q (ReplayFast.packedGroup 6 0x3dac5dd8b91841a2e422cac4b10996165246acbbf11aa18342f48b9b1ef52f3e0578092978b41745a44bbf8ffa3dac5bb857b069e0d1c24283bb17212ef62578944972312dc2f080170386291e55282e702151ff6306909f1f0215a44b6860d0ffa427c7c0856908d2291c2a88956948f18342f486010ede427c7c085670bae2c823feca4717221ff25ddc5e90bae429c1968ea916412e5e3068b96948f291c30685e9177e2e6e2b48944972f15a42558f80972317a4300876f0bae2e8a5c5c4b90bbe2a9444689410a8644fc4d44b839ca63e025bfc03f16ca085a5bec1eb0ddd2dde2f486010ede18342eb894d0ace3aa439c832d0946429c4a448618c1a21825b7c32d0d2d2d9e75485e512552d8e2f4909896c3154441c4b5f9066117c41b4b5d85d63aa22cdc579068a166a5adc12103c92d4e2b389228d8f13e43634b438ede1cf41758fa0967b3a2401142379b4208dc2cf424383b6090a384c0b10e112cc62548f8493e321e40cf88b8892f3dac1968fa1092e27c4583848491bb15ac2b488dc943328644cd4b21974625ba467c56b0ad2233a530cc610c562e9c5b884e490c315ac8d0484590c2211453044cd896213324e5c4f913952c062ba8b3085c70b8c59e41cd8bfa07320bfc45f02fd218e06b8862835b16940d6401387da004a47ec0d511f90dbe066836e85ab05cc16a4af989a2139a216c4b5085925ce04089728bb7175c2ed498d856226322dac6230c3e16d410b40c98436032257ac60d17b109e62ec827895d301547934a558c2a29521fcc5f307f107ee2b781fa95b7015c6b8422d81a208b20e3c21f038d185e15f9102835b185c0d64ab381a631fa003c165000d004e0b2801291fb0fac57447238e4623f232ec5670cb92a963258b1c91c7128c4b5472391c61c8c23488f8937715dc0e14107845e0edc05e81071375217e231846f10bd28963098a2495373bb47c249e7895a128c4f349f1894627c2468c4a911a12a5e8bb89ea951f05441d6420f82ee31ca04ac20f0129289e2578a269517220c22f887e9507128c55249dd895a41ea24bc4af13b9090e10d8242892b117c4be41438286125c24a85d12245125e0a18496941b28346b44a818c1a437c22f8af8948b2b6c22f8af493fb05148644595884e165424848d5895a2912469c9fd11a6159c46a49fd8ad615bc4fe4a7f809a00aa53cc56b1601275e25684af13ad29de26584e491cf08bc62248e194ee23842b488e694ef15ac2b88a7894eb15f43d84a738bc22c82521c6ef1839276625784a313b1289e2518ab2944b109c4ef4a238c9a0c2250fc0db044d286e25684a912f51f862158a1489d72d5482e87e085fb422425f916085ef0bdc17e44cd899a13aa051c0e90145286649b82c71295285e144827d85be09f2477c8ef08be23b250ac5fb2269284e7f480229413241c6e349cd8bf6107c4a149cb89f61d7a4e4c5cf21f9271e2b483a72121271625886389377196c1ff822f884212cc1174527857e149a0aec25f05ae05724a1c5e10ba6188422246b78bc2184c21085d2889701d435b42e185c20b8c06044238976108c222844306861bba211c4bb084610943778355089524c68d4812c925f026c78a455f8abe01ea478c8f10e711cd62338463105d127e231849e893b179424e84c10e692396348835f1ed514f6210853c8fc70b0c51447e18996428a0ffc57103fd14f62f086130a791e363058ed48d9f182c3068b008d330b7c060460386ee462a274d0371eea437207fc0e901fd0f1e25684af14e50aa64b281cd8bae38e40e6891912ce0aa41e3892f12be13a41378763144a2c2c3bf44e992b60b3432685d71c7204f44988a7f0ada159c2b78a771efe239415f8a00878f073448c896705520f1c32682cd221e13921e3c4b70c9a286c1e38db9142d0f1e2eb8c791c721ce42b38a1e85d70cb47b542a992ce0bac1e384e915060aa42eb860308be2572274c3c712be13a416284af095a1eac539460398f21f8479a44e98bae31e43f58f34878f286c50a8a27095a1e7c34c8a1285d7259c48c8c050ede1b3469b892e855312b42548a80839b07344b382a9128606044ae42a9855212dc325910f09d107360e682eb0c060f1c85889e91506060454084ad0fc6175c79a8b5a878f1e341e3879f0d9e29cc2b6914c8d9f1e7c25685b90ada26ec3b986cf0ee23b024ddc137027a3fbc53a43c793760f1c3b949bb826e3fbc545479f8c96130a3c6c64b1436285425685b90ada130c509460385d607345118a4314ae180c3cf83c78d9e1dc41e34603826e04f47f78a8e85d7073415489d5139a26c44e390f3095a2d0c4e482eb097e418434c89c4839b26ec2f481cd0bfe1dbc36686031a6e28240c08a188c07290c0c08a96839b26ec15481cd180a1e343b784bf0c0638e450d8a1522ee15b45a941cd8c9617a45118a9b151212b40e6856d098629f24ddc2a913aa27344d889bb138e17943c684ad097e07340c0856d139641844e24b5b8ede0f1a301c6030ede1b3469b4b53a0c2284a3b1c2cd1cbe1b2c3b184bf16a6457a5acc4c120152d4e09b865a94ff04f42518a7e968b193c1874b4390ba12c42658b5508a60c8422c4a7f8efe1b2c3b943c78c022f0c2f489d4858b12b42518a7e85530b144dd82c505522822162c3c7058a32fc4ea4b3d84be05d4051c0a3050d) (ReplayFast.packedGroup 6 0x26a404381bf1a952b0e03d854308c6154443d8961037e259c5e18ac30a1112762a8849c92b7037410b449d893a00845fa8bdd12b6248448c846917f1256e5ee802117ea17a4300876f0ea22ff45df854304de2ef44ad807b0ad20e9c6e94bfd893a00845fa8bf989c6094401f8a67133d12765ee8bf50042358c441887b10fa10341378881093a22325facbdd17d22f7484f8bf39ca62fb671c8f8497d3394c2a18bbd0bce427c5f04be59ea601ea5f0ce391ef52f767fd802097b315ec10b47358e6a25fa5e2cef51ef52efe4b6846912ad2ef64b084691329256e4c3846912b51bc67be86f08197088c0654bbb8c6e085a336c66d110129de258864b1b7122ae3258a76912b089c05881f4911f223c4558d3711292b3632589c494cb2d9489691a8812f025c66a8a6491db2b347c2485f90be2a242338854914b238423188ec90df15b42b7886e90e321c42b888a4920b44c46f14903920a159c481452b8a56341a5cdc7b3199a075c66b455d8aba34f252eca4b14da0e9c52e4b4b831e2d2a04ac0490129092e2bb824a956b12bc2518ab4935b0ce44d64aef95de06045344a659592167a0fdc4f303f528165328a048a17176428549139a7635bc002490d92261a5c48640ed81da11525cbc9dd095a1f1c3b741a1806606825c8ce0f1a12370470d90071c812b1e04880db16ed23de47b8ac69717169c5904b838ada186a5bbccd513552bde536818115ed2b1e5638571121d2bae305860f15d52d9e2ec91928b8702fc7cb432b8b86170419546799f0219e2078c5ed0c7e03c43c94b6396c60e241ca8cf896c734141c68e5495af182c7fc4aaf859627a2532ca65155e2b5a229c4cb08a52abe1988335158929961998335155d21960be817b14c9212643281811091271630989c496a738fc674838b1c792c862ec90529503182c5404aad885a00aa555c5730a3129660208e7a93b32d0422b43b98c42184c30f810b23020ee2123c9d9048d1a1e0b08686858b118c1628a58952f13442678a2e91e723cc6464a8386323a5a530cc9b03ae327252cc5b910bd293e0138360949b110c31985189457272c0334a11825e3f42506cdbf1d0e32d2504cf630d4927fe2b984fd0a3123ce47981d9141927ae257908a93cf37fc08f8d9e93b3276466783931c0927661ca838f1995093612681ee933f267c7ff8cc703b637824cfcdf3133e376a496ccc71bda0e2c6f548f1809e0d823eac8f103b61f52478cd8b022e368a035c21b00d5091e6688e0707223832067c0c71e2d01ae06781db048e3c8c03543b987ca0ee2100c2011559061606681848d5b1bb435683830da909ce13988f1197633823d8c5790f6123c6712838319b9238e05f8f5686c717641b14857a1f60a0a209c5fb0825127e275849e858b215c23782c4919f298c50447c797462a0a3d7c4af11c51eae25684a312f1156e39e87511f42412c2ad45658692298227fc25f085a241a274cc8109fe284224bc5e70bca2912010c02100f512162658b55084e2f12010c7c7090a008424b89e713ad125e3e38021092e1e7c46784e8845b0fb41164497892e15cc3e385df0bfa005c14985650f56072483084c9075e154401f456580421ebc27444858042125c3e384b7013e3dac8d3848513b213a42b28b91119d125e47886190f8e1834010892d13fe2f0c3b7873d092e2a5a496c0210f8e23c449689eb13cf1eac4f349eb80421f1c47889d7125b3dac1968b6691e300845a984e891bb404c60c80f901f6298a3e3c021124200843e347fd865a364a3d7c569123519e662389ea89d316e44954021804201ea13cc6010ede1dc439e8278892312fc273420b807e085a010c5e9004218043b786cd0416124404f867909d21e7c3d781811cb623623d7c5e90c021dbc366860d0ad6396c5158f8089d3082c01085e90c021dbc24886790aea1de436f876d0d86397c36681810f5e192c2748b8a8f5f396c49b46798922082c01087af0f3e19e42b590a48f5f082c24886150bbe17a401086010eda397c00b81c90f5e266c7f990368f5f0604010479d807e332233cc09f0cf11246105879f041612442b3879c8923124433cca1b16c512462f48d93065a3aa43ce447b960e053e2428f6a8043082c01087fd013e15443cf85fd13d219e430688b90ad63e12010c20b0aea17f400b87fd0bbe00843d5906103920ebc2a88293007e1322010c7fd0416027c30685e90cf200844aa86011ef61dbc3b687211cbe124423d8543029d11ee2ac894b08f62522248ca4d149e12448c2414f8eea1d344a7893d10f100863fe820b0bd218043b7876d0d9a397c4aa80211a6e24b2010c4b5084e1ebc010814e8f5f1604855449194b2150c3d74021897e008424847fd84161e7c5bb86790c1a17a47858f7a8417082c3fe860d0bd2175c325859511ba18043b7876d1cbe23c45908b83095a150c5554b838c1a2e0a590c5e90c021db472f84e5097e2f1c72990e51f0123c62f486010ede18342eb88f11642376246ec20b11ba18345de8f8095572e8c55890711555235627b85810bdd082e105857b0bd2235430087790dbe1db472f87fd0c9616545c88b9b172e13a44bb4b9b8bd218043b785d7174625a25c8cb911ed52c8639e8f6b065a3e84590420b8c1a2e6c6ec820b172e41d47c0420b8c1a082c7c04b9b8aee17a4300876f0ffa))) (q (q (ReplayFast.packedGroup 6 0x16e42f287af00f63aa419690a68b530bac4bb8dd9111116960438f9285d712bc175856d0b72175c13c832d0666259c2d28f7b0b52179c4d490a70ca2264425f8e7100f5169630790a713210bae2b68dd90b720bac13cc5d704f2169c2d28f548e27097c35b46c7a10e1c7c79e43018eb625ba0d9c1b30602308c31b8b448d272dcc5ce839e8c9f009c3f044cd8c9e133233cc64d160119563098ea30216100c5cc8cbc8c2f18344e3443f895610fa2f8ced3132d161606a8e4a8147099c05143fd8cf23e121fbcb39185a07745f842eb867226120c8c3fd00ce268c4bb819105d6266c1fb884108da18143ba849f893e01ea1fbc17f130a12bc2b68585128238e41fb856d095e2f122c2c5d70c223cd45988f7b0ede11a477a8ab70c06259a175c3fd12ee12bc03389a3032201ec2c288410caa261417586968b9b3bd45ae458580ce268c03d8977057e094427190d512d208c42c2861705de006c5e745858aee0afc30a81c3130a425419c857f04050ff60c8858507f9161e84e91848b0b01ec5e18775093f15dc24bc64d04a242748a5448f8afe3dca1fec06712de1d6c8a643a7835a2e2c7bd419180ce0ff41d3888d0e2e06b44bb88cd11ee175c257819118d2435c74789a8874f0ff424783a717861dbc39e860b092e21f46d9908b065a429c3d7449797861dbc30589ea874f22f42b683a6891f123c1fec0671346019c46285e50c160ff484d8f7a89230ce41998a88891f0c246ec85b887fb15c44b743a78b7212bc45e43098ade15b445e42f980e6037a140c86f10e109fe2dc89a280cf150c1d380670aa20c22103c55105f104c620f88f480cf019c1fe82070bfa0a042e64067a0fe0ff47948207074e17ec09885fd093e0a64033827f0586154442f849120190a0600b857b0aa2123a103c131093e0a0483f83fd1e5217f414c8101074e17ec033827f0586212c6c787690566160410342818bbe0ff400b857b159a41fc24f8f290bfa04c414c83a7092e161403385510b0d019e00b85df0cd22dcc264828100ce17c434942818bf60a022c3c5df002e15ec32583a70bf6097c55282870586161c11d821716ee167c5b987d105c215fc2028ad504e61e3c45146938bbe019c02586608be31c245ce45858eb6251224fc55107fa005c2bd848f9396019c5bf848e87fb127c1fe85fd0b0a17362a8884c893f15cc2ef81310be20ff41d385510b9a2294428860d093e179c39a45cd9ca6175c3028b970b9917c656684cb16aa008c16045cd9d663e121fec55107f9125e759849709d7179472344978bae18045cb8f7a87fb0ff45538585092e23bc2754585954e2fca24fc5d70c023dec3b789dd093e1f1a1fec64b0ae6272c1fe851889d72a047bd448f8e2604b21fec71314ca04b2187c7b31736330a140c5cd0b8e0a02098c551026106ce14483fc826304c412881b285f3107c1a38a1483670be40d98be8820f239c62290a70636041a184c41f22fe462c87b89cb068e2932162c2df144506ce0d983a70a86307a0d9c2f9074e17f445281b3058a21320d9c3a7061204c61d381310a8627b2098c131074e0c3c0d9848f0bf6107c2a1864d17f22f74473863706160b7c85d448f8bf6185412f86c713ad06ce18783a70262123c0d98be0891f193c60b430f874e04c43498ffb061e462c60c905d11cd0c3e1448ac282630c3c17c83a70bfa04c44268bbd0c9e0afc60941318af60afc10b8b7312d204c4515430f8bfa0be451e83a705f2229418782c589d6217c2dc82c5078d0c3e32787fb12d10c26144830085f3150c17c4301825e296409942f9861e09444e4830f04aa01f42b98bfd074e177c18085f1091e126c26482f90611123e7298a9a8613272418783a717fa19341808c4106110c0632685730bbe0bec1809187091e3acc0858639093616142f288ec87ef0a241fb49c9874e0c3c5fe82890ae6314c28c89ff1391314e1448255235211f4220813497fb0c3c1288bfc988f15cc61ec9cb0a312ff61878d0306bb0d744ff430f8a860c3a0d9c1b3100e07cc0cc9042861f0e9c18789ed93da15ec15f82170c2e006c882809293db15ec15f821713ae1704033910517390c3e1d389ed17fa193461e830f188318dc5ee4c3d874e1a4c4f68c1f186711f42598c18983f12dc23e4c19883e17ec85d4bfd97fa0e9c60c8eed1ca6427c7c24bdd883e2f7460e4c198c9a305e15d8c1385ae0c2a5fec3a705122f844f64bf98ae6419488b4beda21a042a5f0cf79083e2f7609f8a14977f0b5c8804ac385760b5c76549ed874e27b45618bbda0fe185a561c3a713da41fc0f949ed8bf6275e16b81c092d30a245a24131909a1c4c1448130893b097c2c1445384b60a921d3c9d708a6150c24e85730042177c2fe897f12d227b415f8551147a2b344bc807b0ad20e9c6e2898493db127422989691bb2150c4f688bf0ae22f824ebc49d08a637644b4807b0ad22fb2229c45313ae118c83749d788a6246c03d8569093a275c5f6466d896213ba229c4530a86127483f81d10042394c03d8ac304a2138c2b48b73133e21f2229c49d08a619b46ec8bec8cdb17f42a88a3c88a717a42b980210bbe2b0c2ff876f0e1e15445de887d10f60cc4336861309622d5474c815508a52ef6010849d1bb241fc561854303a215cc3268bbd04a2138c5b9899e977b025c8438977119a) (ReplayFast.packedGroup 6 0x1c2c055841110c60c441df84011c05001e6fe83ed082a030c0038416815710546fe83ed06d5001e02d8dfd07da105438287011e9e02ac67180068157036c6f780d9199237f4059821f1c0602ac1db83110a3a1df2055c0db1bde087c70180d9199204446fe40a59bfa38041f680ab05aa37ec19080a51a8e036406d8cc91bde087c3768e030e0a10047af8111811a0f4c13d8df715aa0442052ce011bfa0fb405286770e161bb2052ce0101560b546fd8321014a332406e8def043e380c20083bf1d4602240ab84b51bae360c69a818d14fd029616a8dfb014a37f41f6841501861bdc332866f0e561c2c53546f7805e105423b42d59bfa0fb420a86f70e0a1c0c7af867105aa37bc06d80dd1a8e332401784778ff237fa16acdfd043a087c6fa8e030daa0eac239847705aa370a37bc4151bfa030c20883c31a8e036c5c38dee815737f470083ed0156351c06c86ed199237f420a80c313ce015438287011ebe001c000806c8ddb10546fe80c3082d1b5603b8df6882b37f46ff8395071e0e246648df71bf2037406c80771bde351c70184e1043e1054055ce0102ca02ac342c0571b3d10566fe8dff072a332406e8def071237e41c78df700ee380c10f83ef09c203646a3807f018602bc6cf805702c210540ab83c30cf7360c31ec3d91bf502ae6fe83ed00fe030c20a80ab077e0f0c2398e731bf5112e03b8df887b3054c6e180e907b10d160a98dc285fb055c6c142a78e023292102c613218505ae24d861905fa18f2065c79b12b101d608b86f0806f042c2258ef90991002e310857b0016145c10483e4801718547c784091772188c30985cb0b8e16fc2e483bf0af607dc487834b068a2dfc340869f0d4a016400582170d0a01d401b85a30ec21bb437c816b0195002e30a8f8f0d4a016430983bf00160234102810b0dd21bb435483e901ae086c84e86f9101a28d436a86f7062e0a9c0b5867a8cbb107432e491ba25e18e2120c60b0481243e2ef85190c3e174a33fc67f1235227e1c08519014213ec40648938bae15442a189c711c23e2a437ce0d1c32076c680471f80622c921dac48d07691ab600d91728cff0e541c68e3a87731c7c4d142cd8d9e40347c282a994f2243a0e6c01d005218541dc81cd0552440408542a98c26007401380291d46294c35641cd839a00741dc8615005221bc1548549059a27444ea89cf0b0245e437c42cd803a0ee401481d10d4a258430a8893037e227c4518581059a315c883867e912726c444981bf14390ee630a803f00f202cc77183b890df184c30a854f151a21bc50a41cd8c26185400e81cd232e28562e3861d0d02071403c89ed8a8633524f5c19d032126ce4d980e693c317644af492d925a37a41ca8389198527766b28d94938f18045e189c693af02844b249c9830225124e3c5e7153926ce86a82928c4f182c44e8b8480e3033403841c58aa215cc0e2851916ca167a0e2c7670b3d062610d81d72001061e31381868193062406481d7038926b64f8894c932f0e7489b498180a2012c89546e38c2a1b8a4adc44d1365185e25086168ee7192c25c85750ee6167a194c9cb0651225e1f483c1112d25066698b9c87bf00d4066806c824b04941ef88df823e3582091cc990246049c46f4933823a369c6d48d290dd6369248dcce50712339a47fc57711fd240600c8a4e91ff20544ad807c884b109422348f9991a23d41c5851491ef098c75c41ff91d208fc0ff48f5930235046b94385922603941c2851491df177c1a283570a1e241c015866108122362124c57b0036069c047824891db15ec27e81a50a31239e09f8fce91bb225478d48db84be198246cc2632049235e25b83ca91a716042b58ad691a3237403348a5912a11f2425c34506ae241a0c5c18b109506ce7fd81b2912b107c1c383ca911f42fc41348898bb212ac4d648718c162c82084c629021121be09e8a2090bf12ec1ed48538d2e01ea428c5d92326269a427c4ad10651b8e12f84e886271b8c189484b909e3c842cf40bd817602f42c947fba0aa01ea183c7e1060d0b6e2df82da88db2d7c233846d12f51f86014901c8f8f06ac0c843ad827a0eb23d9c4ad12650bae17580208b9b183c4c842eb8b9a01ec2b3860d05d6266c77a8b288b9b1ecc2e6807a8f670bac4c2807b1dea12b42b390988ee715fc2ad467990a61ce2175cbc300f619e417587638afa125c3ba46e18dc2278233cc2eb0cf21d8c3e385050ee61ecc3c485b90ace234c4818901059a40823b1c67905d61d8c3e3d0790f8e2f0c3b7860b0bb2286c39c476397861dbc3b6860b0bb21dcc3d987c722ee1ce44688763095223e23e3c5050abd1ece5e1876f0d9a182c2ec856f234234dc490477397861dbc30585d90ee6236c46c856723411dce5e1876f0c1617642b791a1126d19e6175857509721ecc2bf8679103a133435387e117861dbc36685d90a0a1f1c3fd89a5027a1dcc46947fb9a6e247a3f0c0231d1200a412647c797861dbc36685e50c161f1c251908b0b72159c46d47c791ae28c4243888e8f670bac25c857517861dbc2ad807a899b133425c85750cf2207435383b1145d1e2625184a911fd1da6547878885d70bac48d85e90b520674300875b8ede1cf439acd3d00f51c5e0df899c8b5316a4033909b060209fa328c895225510f619c843c8b530bac4bb85a90fd6)) (q (ReplayFast.packedGroup 6 0x466fe802f1bf237fc04483eb071201c43808d9f02c20042038c02f1bf21a8c6ff402f9bfe004c26c808901c200bc6648399178210c46cf8dfd09ce01c4238871915f2132c7988009014900be6fe80ab1a8e00bc0708dff002613640448147077e0f0c6fd8e73164a0fb42658e00828f02246ff83950d3a19bc38580c50026136420883ed07d238046fd8bd5068902ae6ff808900023bbc6fe8147199203441ca80ab02e5051e0278001073201e2070c089000203840748d9f1b86059c0a38d47072e3d74346870b02e646a466441739bfa00041138dff00261364068839501fd051e0748344821f0e546fe40ff877e0f4c0d0841081870efc1e28b731a8d004e6fe8dff09c2004a01cc3971bf1004e0098df71bfe37f40618381011200e41cc8df91b3e0fac0b080110e021a8a008cf191e620dac0088f5c807337f40098df7009e030c1c08cc901fe351c099803881ff035404480011dde089c1df83d31bf60fa420880ab8e0a3d7c6d682091bad00e601c80ff0689004e6ff8dfd01860e040558e011b3e059406a83ed09b602240c28013098a11cc0878dc313e61a343858146821f022407480cf029210440b9870515b637d479f82cf021d061606a872f0e0e051e06784108157367c6fe8dff09c203540618381019e051c6e180e902ea2f540558148828f37f406780c31bfe138406a8381023702244f9868d0e161062088c6c50d71033e00083bf0792089c6a340c380723d6c51e8dfe814f46a409940399bfa37fc01c807112ba37f42708dfe80e300041c783951bee332402780788073029c6fc8b07070237fc6fe8431011200041138d47007237dc1a0839d199238540388e930e3a37ec23884db1c020ed46e189f31b3d00e635c803907920c4a053cb07070237f4218808900020e6c1cb8cc91bee429c01a91911ce6089c3338dfb15ba1b9418a833a814b27cc6e14071871a0c5c1f890090d39001e07e8047019d00060528d4701b2046c0528d4701b2332406d80011c0237f420a800704122b5403886530cdd001e0528d4701b2332402a80db1bde000470081651bfa137c1f680070b9e17142e880c301622ffc0cc81ed0be20ac46e18df501020bcc8b240a582ae360c05280af02a60442052c0a51b86029c067c1531a8d029e0008007014a196c6e181511b0603ac5d840a5800e02bc07782b7028d00060038dfd000237dc04480a519924644332866f1e621c2c6ff8d9f13e6370c07784e1112e2f546fd40a5811200046fb84151bfa037406c8def1a8e01fc1e48dff1b3e138402b816102ae071c6c18e030082029433a8f3f0e3627cc2388dc308623f1a052c0070b8a37f45ff8b4f02a607dc6e18b8f04d902260678dfe800337f400083ef07d6112c70140019bfe00040528cc913ce0222052c0070b8a17440228457063209944838ee2811300046648d9f1bfa0224346870b194902260b08007082a37f406186d70f0627cc13580031b8639b41788088800337d40528cc901ba0c146ff80a5199203746f782f3043a058c0008d47082a37f427080a7019f04746cf40a780fe033c3f982f90f4902960b180011a8e01fc20a8dfd018601540178dff01121fe43328f310dea0b247738d9e800310546fe80c301b2036c6648def05e6058c6ff808900020612044c4e1024e0e943fc40079bfa001c0528d47014e37dc0448bff18020fbc1f583e91c0637e46fd844d089e0f4c7db40899bfe022466481271bfa13845928089199237f413d8e03054e37e41b78d9e854f029c36a427b800600046ff8089199202946a3812701b637bc10f82151b3d061602a8ab3054d029e6ff8089199202946a381271bfa138406d8def082a0f7c335866f0d421c2c37680a7030a0bc41798df51962438a0d0c3e91bf502960448cc9005e37fc00384151bfa13843fc866f0e16054c6e181a11bee09ec1df83c3014909ee20a8dfd018602bc0ab84111b060fa431e41a1811233246ff802f082a1fe4337870b1bfa138400380af112e055c33d40899bfe001c20a8dfd018602bc06c8d4709c202246fb83c902ae054c6c18dc307b20024055cdfb08e60fa437083aa811302246fc800701662ffc60083190732256a044c0d91a8e37fc0038dfd015637dc04483bf078637ec18d83b5068902266fe8dff000e23f4381867101b2351c0ab8d83015e02240a98473022300246e140ab81b2351c6fe83c91f4623f2052d16d1bf5022605781570d8219ea003cdfd1c02001c26d8dfe800f38040528df9000e351c03f805b1bfa10542c280ab1bfa0fb420a8111199203746f7821d1bea1bb438287031e9e19cc04487c91bf502266fe81a10112375c0c69179056a0d120d0c3bf0792100418d8df6822305946fe83ed082a030c05981110e0a1cb420883bf07860f246fd8df715ca3f22088c02f082a3d7c23b40ab9c06016c20a8dfd015621ac382870102221cac2c48012822310547a78326815701fc6fe84150b09001e0528df900b6380420a8dfd01b637bc0038dfb010602ac701821f0b0902ae6fd831701b637bc06c8cc91bfa380420a857f022202ac6fb411187da00d444b83c11c621c1438181dd0dce19c419e855d0d7902ae0258dfb01b603646fe80ab022208245d0411199922b540d08dd681570c5c6fe83ed082a4022003c0db1bde37f41f684150186001c332866f1e32) (ReplayFast.packedGroup 6 0x6ac1b281570a2e2e9a0abc4b50186010c2ba81ab0bbe33ac28885430a9e1274008c0211a5a046c14989a7028e06fc008414f8bbe4122088c5750a2e150c8678049158d030e25a85750186177c67581110a8600842a789a7052615d408d8147037e08dc0004147804224a208dc02111150446061811104be177c28785828223030c2cd8575096a184c1b28543174e146486783b100460bd42e082e301c20b840608d4d1ced043e8ba8874820b223c41c40ff952206044d640e98aea0f8435380e181b644b206fca6d14d22aec34b40c381be0aac31880c300462dc4021861301c22c1c0748d030e663c32074c61307622dc402b852908e90386061802309aa15d406f82bb055618c4061802316e2010c1d983b12082184c0f7801b004a066c786901f020a03042ba84b50b3e321406d90cf065a0d842a584ef0aaa286c2c1812d00420a4c091862710d2134c42840df8c26280425a85750186010c067863900460ec48618b7107423fbc2de8ea70036448c15c8a3b0aea0b6c25f80df0b3e036c86789e508ad037e2bf84750a96286c2de8ea70036009408282b90586037c3c78a57059a1b1c7d9856f1229037e7198bb4819f123401140c38aea12d430980c30c720abc7a540c38aea030c3c040cd815a2fc2061c043096a15d435383db016202cc06d808b0aea167c2f081ef00523d641b040ab934e02942c088b0814b29c40c08afa8147228480688a28087010c25a80a3057a050c04681e916d20302021c3b1157a010c26a8a368087010c1d984b50aea02940c6802b1526023c86740a5857a085c04781eb0055010e55e8b7107660ec42468613096a0af48618575004a00641338a85224628ec51b808d042e433c05286250c9a1c3452885fb11b2037c2898b4b223a010c6e840a5896a184c1b28d5a814715d43c0408981ee2472038c2890365018e30b807a80c321042b380610b0220ec2a4883f178617942dc876f1d5239a419688330952128c41b88350ee6280c622821116590186031807100c6018441486370ace176441b88410bda2b5c7d984bf09820e84276883480c30184031c4a900c620da030c061107e159c2dc884080c301843fd8017111d01c62b384f50c1a3ecc59b83a1065a1aaa030c5f50c62188c282884f094620d41458421188a0bfc420806111ed018e42785650946053c41a406180f612a441b882d00c6018416182cb058e20a441585f9109e311405182fe80c717942a6883e80c318dc31a863f0ab61e42029c07b00c2184c41c805b108216042ba80530ede2f0c41f90c3002e223c2ae4061907201ec27b88410b020e042f5857500c2014c3a4876f0a462f0c1b3883f0c8a167c80b8b631a120e2c72c40618702146c66a807d106a01ec41c805b09ee21042c085eb0aea014c3a4876f0a462f0c1b3883f0c8a177441c8061002e2c74861882b027a1a02030c1ab111e24b202dc4bb096a12e441988350cba20da02bc5750b3d014e39e855b1be212ec4194041837e000201dc54f107100e65a0845080630b1c3c7402f830222ba009c01717b1002620390f8800f0ad48804001800200bc6a380091bee001c1df8b9c800f00c46fe80d5002237ec00983f302ca020c0038d8301123f9c6cf4031805e351c0048df7006200e403b8e03043e1e9c6f740399bfa37e401c83891bfd00e60088dfb062e3d3c0308dfc8063004c6fe84df01aa00446fd87051d010026018802f1a8e004c6fe84df002237ec04480090f3900c60098dfd09be03540088dfb07e6001c6c18381006237dc01d83150782104438286e70cc637fa018c039070200bc6a380131bfa137c06a80111bf6000418b80411bee01847a78030808300446fd8317002637f426f80d507e60f0420887051e9e0182018c70500e1004e0088dfb00260fa46fe40138062380c70080071b0600040098052806301046ff8031021e033c6644031814a37d411281631bfe00446fd8083000e360c02b8cc900aa00c40668ef30ff1015e02b8df7014a37d41128dff000e018c6fc805b1bfa00446fd808300020354270917b0e1601c607f8b9c80c70e6450840578d0a00446fd80831bfe02946fa8163044a01c466480071b06018c02b8381007d018e6ff80a51bea018c0088dfb0106058c112807119920c540038d83086e00ec7a886e701860cea038c055072603347798070814b37fc0038d83011237f427080a50e3e3322052cdff1bfa38040088dfb000e360c0708df9015637dc1e080a501d102ae1ce80aa81d30f043d140ab805e02aa070c00102ee100c51d40cf800e0e0450840ab807e351a02bc1571a8d01060178d468023001c6c180110082015a052c6e70e0a23f2020c02f1a8e37f40208dff09b60fb40038d8316e60efc1e98df7071e018c20887051e7e05e46cf406381aa37f202bce01091a2f540138e88808337fc0038d83199200c40448b471bf900be00382fc802705d4008c1511b8500268c88a0b112d001e6cf8007002600446fe80d51bee033c00480e91b86136408d4009802237dc6ff838f1bf9001e00880130012370c0038cc900823dac082400780c604cc00340098012139c009400980ae00bc6fc80111bee0004201817517aa00240608dfb08e6086404181611bfa0fa406a90c480e300d43fc402f9b3e0d9c0088df70026022422c84cb09a200246e181111bf9)))) (q (q (q (ReplayFast.packedGroup 6 0x264a0a1c143133205140a3c549132905160a281430a9e26620a2c07b13261414548855d0b02266a0a1c99b0c16230c03d81430ad605147e64143918601ec4cd81430bca286c850814713263114300822f21961dba0a3c8c30286286c85084211fb6427a0a2d09f001e42820a1c07b0ad616e44cd4111932a266c55b876f0eda397c3f58751126e175c4d28f35130e286c210816b00f5037e4b6807b09ea15b44cc899b13d63b3a061d09f0e8616a2030cfd1226e0f9202fc04b0cd1016e14c885680a7003c59e403b80be014c41c803700b600ec029c147105e030c41f85050a92014c41d405f80c22104418805f0a9e050c088883a80bf01844208147105e017c03d406181be20c40a3806081bf05cc41f80c3107200dc02d4061877e018441b8037096e20e406183f9107d0186420882f077e037c41c80610a9e20fa030c5fd00f620fc4178157018620e401b88370bae30143b7877710c21cdc413806100b620c2030c18106e220b4260826f1069017e41f80c3107200dc41988370c16016c4188569087d016e41b807b00b620e4420805f107e17942ff87750eda1d3472f85e50a8620ec41284f70b02142475d81bf0a46461425f882906ce428c41a405b9082051c417805f0186018441f805b083e12240e591370de5016e061883f105e018441b88330cba016c102883480bf051c4178157107e153c41c816700be05140b9c4bb0d35059e0a3882f02ae20fc2a4883b0a9e014c0a3882f02ae20fc2a4883b0a9e20c40888161896e0fe20abc0c308d220e401b8836828f155441f80c316c1051641b80df9062129c282860b01be050e41c80c30a9220fa088c839018620fc2aa882f106612ac38a40c38bfa030a074c4b90b59037e29f883a8187210441f80c3107601ec2b3860d0bca27dc196854b105e0cd44198f6b165220da061c841107e17543b7875100f613d42b386fc8183080c03d4097960a26bc06789531eee24fa01bca77006d02562c088d50f2a40da01bc03709cd02462b585b88087097c14340378c96150c01b8a9709de15cc3258637061600242cf4037899e025432585430a9e010c58a8037012e31b42a880910a2e3b641bf89d68123024483f8d02812f154432589cb0389010e2b985430aa22ddc02181b7235230f2031c9b91a71010e3258c6d0a9e02442a1804300ce018a021c4cf012202542a1864b0ae6153c04b85511d6613440ce85171ed62eac76c8cb9008605241bf88f8812b133c2688573146e02542a18b76812b133c2688a370ae6192c7de80c0806f1544048906b00ce030c04a8767006d030e06184d1099e28da061c09100ce1d9c04a80df0a86145c76c90f70122019c2fe906b1ed6030c23c8a3e81bf150c04880671db243dc3b3906b0a2e037c24d84b708f202844708123025a16e442a40df8122019c28b85df0ae61d9c04a83030185033e03d8581135d024683084b90ae6177c32580cf0a860244566863905b617242e385cb0016243c0b680e8812341842a1864b0972005c074857301be03841ff8091003a19b41de40df8c9641842b9866d075d033e06785171405033e06784b904260442067c4b90ae6177c325863900160442061cadd04e6238458785b914f9010e2a88043078e224a031cbcd00c6269a055cacb159e292c2c085eb0799028e27d851880c725d44d78063131d010e4508e3914f623a45208087047e2d5c0ff4011833a16a2007c043018618ac00780110036097c75380cf011712d4051857507b5004602180a3096a15d4007808b0d4e030c32580a3001e007400d86450c9a008458280430c56037c5e68a1b004612fc17a8ea70b9e004426987390f22051c0528bc712a5022e04590ce802315d42a180110a31003e05180c30156003a06fc4b501461f6c06f8047219d037e05185750156217a051c0c301460d541a180430c560d4c1a480df04ca19143128a250aad046e2f588d281bf00944fe40ab8186193431586250086059a051c11b096a13b40b98043018615d432584b502361a9c059878100963cbc31581430b2e167406f836714360cb432686450c4a184c25f8161061a09945428427028a064c0c68f11144a17ec01089a7014605e41a58157133e02ac5c84179960a176c269877f23261d3c58187ff15fd055e42e8aaf14ad028e010832d02ae0d2c051872310ba295c4f4867f20522282051c99f16a6028a0b9c043018615d425a811b0d4e037c1b3864d02f1046e061859701be0d9c021864d0c8a18ac31283b30236059a0abca1b0bb6055a08dc01b06ae0d342ab802305ea3a9c2e285cf100e150206fc0c30c96286c19680430c9a19143158575096a16740b9801b003a0d5c028804b07c2008c17a8ea704be008408d82931c66243406f823f1bb905ce0b98023096a13b40b9c17301861674021864b0c9a19142ba818502c3030c32584b50c56010c312864d02c2050c30985750d4e02cc1868145084e02c42cb86450052166c18c833f063e155c39986e320b1061625a862b0c4a05840a186130d4e02cc1868145084e286c132802b13be2ccc403818d1e220c3c2fd8021134e22644598873116222a444882cb1a6105e6213918921c505ce0618043096a193431586250aea3cbc1f081678046058621384d507660bd41328fe11df5055e269890d160a037c568802e818712d430980c30086) (ReplayFast.packedGroup 6 0x29c452e90148497060400a42478aa208e2122c0fd184d086602f826304c2097c10c423980be098c130825f0b9617ec00b841f0bc2364c6138443060e18cc32842198432108c07e900e80bf017c1308263047200ac1a1825f0e12024a11cc01700be098412f8c890cd1017e130825f002e014402f4219802e107c2be808f0376013489542098682309a0fdc01502fa00ea017c02f1131016e13180250bf6016c8db41c783da03b208cc865109103b60e38027003200942fd811911e2456c8a880ed0caa17ec13185e122a210ac25d853517b904662ef81c7003200942fd915101da272c08c41ed8bf60e5c8a841c7804a009c37780190bf6454407683970bf6454421582631202193c32a8f4c823b13ec8754117839e3bdc4ff411580f615ac45d40d981b20e7a065c1051f622c240cf81b2810b00ec06587d5194d012602485551ada17cc14780850496152411c40859ada21ec042828f0076045408b887f0366119465389dd00ee0c643928d7f0a92153c84a8d4321ee313c436852f1b36281a08bc87b19a63de443e80c3081a11ac08b41159ada21ec147803b184e21fc0d984651b220cd4044c54f110902166b6828f007620544cb808510f6405c03e8fa51dbe07f40e380b3003a06cc2a484e3000a08241bf886d03f20452042cd6d051e17cc4cb881500760e6c042824b184e06cc044800480931524024411981fa195487640db86b60d8402589b48113145407289130dd623d2042c48b08b101262aa8d6d051e0a2c08e80f5043202140fe80490112145c02885270355012604280f50092036c28b87e11a91036e6b68085051e07f410c80f50516022661382b3019602240df8246810b021412880da8113022441440db9ada0a3c0f68815043203d406d40859ada0a3c0f68815043203d404280db823200ea042cd6d051e205404280f50476036c56487a119a60acc07a8cd31612048c194810503f63ec20f6c0f51ada0a3c0f69017048907b6271821901ea35b4147803b023201f476f80b1003607b430a8d6d051e17cc07a82350196086432485dd1fc60ad41588147049e44dc03e80b306fe0e12127c0f511e508d620f8c2708ae0f8c22a42198516075208ec28b03aa17cc6b6828f043208d4125811d1ada0a3c2f9824b048b048c01d411da02e44dc7e881fd007604540eb8d7f023a357a11ac5f31ada0a3c11c8245046908e609f810121ee219a11ac1231ada0a3c01d422f8d5a013c07642198be635b414785dd045e44dc3528235063208e410c9170847335b41479137047108d66b6828f226e17cc11a4239993a362c46f803a845f17cc6b6828f047208bc11ac03b046a092e7fa8100845f405c7e88fa503fa3604002822f03f235da11cc239048b01f476f80b30ef508e601d823921ee08d44338100847304fc11acc9d11be362a08cc119133d08be6c480051b0e1a2c6c2421d804a006475a8a5484331d7c87642139ab639e2104cd7b1afe0e3c6be41c18382456a102d0a71435080e14c81ff994200ea0f4c5d91109078651a830a824b0734514411983d204940f081190f8907a63f28a6103ba076c6bb41e1824a32b20e5cde519c104564998dab022a36320e3c9971f4a309a0e2c141158a2b9c57f8617160507060128423120106f625c869a837312ac39c410788421b2408341b78ace3f320dac2bf00161ec20d9c0f710fd0686657803a822f34046df81171b31014e0298a128337045c13a4199895610f20c9cf1d19aa152c76f41858bb2283a0bcc2390495055e1ce8b7e828f10a44ec41458c5218744524111806e257a005c61d0015037e019843b0311035e57989fa8173145c3e884e2802b051408980c31332010c0a18147132a179c00a899301be044483c807b08da1d8c2ff40158aa2010c0a191530286010c15f8145022603e40618999028e26542f3895d08de17fc3b78751110601a405c80151a1102e6021864d0286184c0058156802b050c02180c3133225743268577057e147c00a806709c60f5c44f40158286010c32682bf0a3e126c0618145110626640a3895d08de01a44ca85e70bfe1dd4359876f0ea21c3c12882f103ee1f3c3e9819d0a2e093c0f281e1037a06e40bc897b10de33cc06b8337065e091450686bf017200520bcc147132a050c021864d057e09bc3d88157930e25b403d84f713dd051e2a180c31332010c4cd8bc30eea050c24f8992828b20dc061899902ae051c175814482af010c0a190d5132a0b0c0618999133601ec2c0878e828f050c02182891795030e02181570aaa050c02182bf0226030c07cc1fd11fd030e0a180430a9215544ae888300d20a2c4ca8921037e435411a8cd1023a32aa021c043132a051407c81471332030c03d40f9828e2664010817900f6010c4ca894b030a150c4c981930bc22574021899508de334c41b841f01f645fc07c84bf0dc61d944cd41938ace12ec2f0860d1f0a428430988dd216906164ae8a1b12f60d8c0a241478086051a0bcc0430a962652021c1791332008428d817913322adc3ba874d1336252c03d85810a1200c43c781b5126e0b0c2fd804282f3266c28d855512ba05e42fa854f132601ec2c0818503263b143c8873d08c23e843fe896c83270b0c0e08a18830b257450d836312f505e6490894b1336220c0b5c09500f5059e2b48f6882af377c41b41458a86)) (q (ReplayFast.packedGroup 6 0x2204007887681e715bc1d380d989520052055c2d91fc50296771830480c70b7434c4051806e3dac25b802b08f641840b680a48057001c1498051007200ac2208ac100c6029600380170bc2291c4dd406380720144003841f00c602ac0109077014a2bbc0838715134d02ae02f8524805701440158039000e3dac05580fb214e018c06c80f315ba041e5258181157d03ce003802081b339cc13984591d3601e2031c95f05d62a540c08a4080bf0c6437f40518072107c6138445188a126c02f845900c60cb418c837d06be01442d48aeb134e41b406c406388b22a0c22a405f988a309c7bc802b0072001c74d805f02ea28b4498829680bf00e47bc8c45083e309c8ad802b000e005c0a484d70b8642ec2e28c550042018a015c02b044e02bc01c841f00be3dac85386892175017e0038141044e438c0598039002e1bfc8c083191376116425f841f0a4a001c010906d20ee269c582873915ee1e4475d80a4805700e4003841f1ef203cc14b8c45184e017c0e08a3300963a6c01583191692155a079cb73026a2dcc0ff40d996ce0712055c11905d6211204bc01714ea00e428f83f880bf25046134047919224fa01cc03900be011c0038295179501060c682168073005c01c89bb00be001c020834f012e00844d0409780be025c0238118812f001c175405f8082107c2f9839708ad01062a88c270082011c3c54041967618a40238007012e42f4003804712c62c1c613805f03aa025c853813f0776287c2d48040812f094402fc017167618cc5838629000e011c10b8b730342017c02482950341017e85e8296808f00e45838017083e178417680471676309c85386330c52017c04b80ab026223b40f58b6d042e093c11385f701c102ae319801706e604743f0821701b21a4a04bc251083e0bb458391a3008e001c533809706ee429c02f80210aaa010614989a715ba229c02089e2812f107c1768b07234608ec0238c27214e017c59d8629000e0e7c09487b502be116422b832b16fa083c0848021134e26e456e80aa80bf39cc8358458808f017c86a804703d6041c58380f3008e042c1a7841f007217847868e4d0b52178c2f985f7012d03ce7bc8b07021600e400b841f0bc2057c0798577049d03ce58381070b520d3c2f185f3156a025e04b89a6808f0d04521810b06820d3c20f8007002e1784220804702be03cc10e85f3124d03ce319912b03ea02c43e84097a0da050404b405f800e0e5c83980f311c6017a079c341072e41cc079834116f903ce20f82ed000e2ebc4c6823105de07ac079802a82170d3c20f82ed16d9017e7718a3a8073001c30a8b070c26188459d820d0216238c2df841f02be2ccc7fa4007883e17ec02f8207000e00e40a385c70f16250a0a3c0070bc2017c1038039009a051c2fd841f15a5051e59d8c270c42371c4b1836c809b081c0b48007028e01440268c26828f107c2f08147040e17ec51c8006828f462c310841f06f60df42218a290c26051c65e841f0b8e00e402f85fb045e250a0a3c41f000e18847808039048e3de201cc007040e017c8c5917f080600e40a3837b029e18743098a29197a130c472414fa3160dec2fd841f0bc2063c6ad8a990261051e8bf918b0806178423e837f0c423f7201cd17f2316100c003820700be17ec20f85e102be0dcc5a5861d0c2618841228a28800f462c00383970071001e003805f0bf6107c2f08c27088618840a38f0d0ddd00e601c80072316081c519915b06321bbc0158045025900e620f8b071b26297c1aa8262800f001c0a7841f0072110c74f82468073001c0a78b07040e017c2fd8017083e17843198621096e12cc2208dc7049e07ac4b18503003a0c9401c8e9b2065053e103805f0bf6107c2f08c1d0412309c4e6862106a207b45398238808f309c1a8802a800f011c0a7826b002e107c003861f0c4211240c481bb042e2d947ca41bb84d606247e88f948313187c0fb82f104a2085c5378fd10d4a1a7c354818904363d8c0698f2a800f099402f8dc70a5a107c2f08387029e011c7bc800714e606ec1428bbf0b520462003c5fb11b2001c1434265840e05a60a78556808f15dc103814f00be17ec00b841f0bc2099400d801d008e44ac2da82ad0a06462c0b49141050e2efc14c426584ce017c1328dc7040e107c2f0918b04da14d4281426d80be09946e382670a021d7a133c05f04ca17ec2f0814684cb098c20f86210885098e103805f0bf6107c22b8c0b0632100c87b835f04c618743098a29098632f2131c41f0bc2071c274404f809e091a127cf0d0ca1081e2a8805f040e272c6e342078c42469c00586130c3a107c2218347041a042c103918906fa302c122c4ef197908662648edd00f1081e20f8206829f107c10c8245068e0d3c0a78545040f0ba48c4414f848a086402f841f029e081a122c05f0bf6107c2f08245049e0f9c14682830c3a3b341e5424f848a307420f8e9f0432091e0e380fc848b086402f85fb083e17843108dc7063a14ac11ccf0d0a05086602f841f1676309c314862107ce371c47382190a560db210cc14f0aa61d7a02fc5cf04c6017c11c845b04322cec3148c2707ce03f210cc23900be173c22d821904c6091210cc24700be08e410c8f6b22fe429c25f85431e5230cc50b824f09d6175c300876f002a01ec5d189c8849f269c1258a4b14da) (ReplayFast.packedGroup 6 0x4e2a88c470026001c83f8037002e012c2a1857b0bbe143c05b85b50cd218e412f80b88097154462380130af616743158217000e41fc30e85df0a1e012c5ce866104be1c2205cc0070b0612f205bc0e11739004e2a780850526004a033c9a701ae06fc0c089c28027150c2a88f29016e019c8d5803f0025019e2a8803700ce153c2a1800101ae222c00089a7037e274c4f1840d039502de2a188ed03a2153c042829300ce0004059c9a70127222c0df8928811b2aa400a84c1129200c449a4085806e15ec2ef82bf0c9a075405b8085011a02cc0318093123502ce2bd825113da2072049c007097902362bd8251103a02dc0a381d5012602342d184e30a2e0f72049c0b7010a018c86a40858af6094440e857f016e15440a385430a9e193415f80370bbe02fc05984050082002c0da82490c7201e405c811701260a2442680a10109024e0738273058607fa020d1790036024c02040b7a12a153c2a181d50c9a0afc1198bcb052a02dc28b813b06ca02f47b8811c827702dc28b84e30a8619342bd80e1017102de2a8854f17960a542bd864d04a2150c0fa823303aa0afc01b85df11da02dc094803f09c604ec1ee81a70c72109425e40b78402150c11980b70141082601f84e2840315fc86a82c30aa2153c0ffc9650f1e259a0fac23320ca164a0eac5510c9a177c15f861321aa05e4041826f03ea051c0ea41f5a12a150c21390d5175e19342bd82510012126483290f8810b040404241d5a2023bc41ae414380f6231c2b5814300f618347e689a8828700dc2548142838b183c58c4085810a21ea051c3470145070e00780c2837706143b785d70e7216e42e641b188d225ea0c2c1bb0f3e070c0e28bc3156e06ec30284850362216c0ea8a7d1542061454441d588c62ac456f849112a106c601b80071ed606c42d441c5837600dc3028bc312be118c56c8f791ed6462c3cf805e8387152c55b41bb8c0a06ec00381c308d2050a0e1c1c30c02179c5e181c503862f0c2a38966838b154454e41c38376001c30286010bce2f0c0e18469038a152c48880f315f907164af80f311d5070e57880f3121106ee30286010bce2f0c2fe8a570a9629120dcc5e1031e434475f8446834715e489441a1a0ce233a008c011162106260088ae882ff004410a417d8022068a0bac0111cf905b60088682829f00447a8413f80223cda09ac011113504762bd800b17d9042e024865e818706ac2d4408780822162041c4b50cf9020657688ad037e27e203fcb8d161a047c5ba402392ea021c4654011823a053c008880502da1dbc37d8023026a202a011c11d029e0044402856d0186008c17880210102020c03f873d0d9a1bec085832d047a141c1e787dd09e216c425085f9054a204c38987f082171c8409f8c61021504fe0a78011100a0204041841b0842204c2508480821704740a78011100a030c01182f1004203cc40d87bb02fe04fa008c14f023a030c008810a829f0474061802305e20084040808300f62f443a987570ee21cfc3938bc30c023e841968d93029e203c5d9841302dd053e0418a1b1ff904fe003880a823b008c08e8821006e053a08ec0c3027e1d4c3b88bc30c02208c2f3811c827f030c01182f1004205d43ee85f90c1a175c0408083027e150c4118803178615a43b785610d9a1c8427885af186239943f7881104be1adc0dc8808827f030c01182f1004205d43ee813f09e2169c2d886010ede1b34390854300460204041882321de1fbc007881117660ab4404413f818605d43ee80830ac215ac2a188230f7231e409f85750046020404186cd0e4230c43f782bd001e20445d98c091012070c40c41758046020c2b18823006e060440f4023804605b60618bc30fd104762a187dc80471f0c011811c826b020c03f856d187504763b787510fae2f4403d4023826a1dbc0b6811d02ea003c06180670ae61934011907d0a860382011c5df0ae619347d6802302fa25ca011c483004505f606185fd175e26ca0bac76f0e42177c2b9864d1f5a126c01b80150102020c3e6847f09821fa208ec0c30ae60474033820117a608cc40e411d8c9a0aec30a8721001e280408e415582aa014a0b6c2d704be051c403828482d308040558bd2828f0b5c86a41358f7e1dbc09a80370ede1b3400a8081054a0a8c0be8259058623ec01d411d8102020c08e41358d9a02043de84530f7d04763e58bb30f99042e69e8c4d17a1030e0a380c30f6e1f9c2a787ad00fe05a43ee90db0fad030e3f487e702da030c3f38647023a205c040808302161d643ab86d30e4e062401b8135094611fc25f85a11ffa15a48308802826b04743f385dd026a020404187f5102230c47fe87ed093612bc2d6880082171f9c323811d02ea042c0c4c0810106204c2518bb308fe202c25f84e48217020c08541758fce020c39487270da600dc085811d0fce177409f813501021fdc40988211862128c2ec87f10f0e0af42b681c9100905b60c08146823b04743f441498bb22e0a08ec07b029204d408e80810f7e30c43e1411d8fce020c08e41698a921f9a0a4c149028d053e0c0881a82930af40c087e7027e312425880c2828f04d43e1413f88122ee207bc0f7007504d602487e6823b1b443aa810b8ac615243ee410983022922079c56f01e6067c06c8279065a067406c85a91b262a2c7c2860f0c22))) (q (q (ReplayFast.packedGroup 6 0x1774019803d00de1994798809b010202f44db8c111752049c36b806b04d6270461f40bd80ea0e0401e806f0cca3c7c7988ba517d6303408f89f301be31640358bc904d6312c17882e48137004401e8c2118ba301c5f38c5b173e0fa410d813480eb02f403a80e101360e341ca8c66817b01d4070809b00221894316859f00ee466a04dc07501c20044312862d0b3e2cd41c4838f165e01dc59540759672015400885df0bc202f420180d5185a317c1ad89bd063227d41df8b6b11e240145d68b8d013601d45f840d5a37e038205ecc6b01c20e2c63d409b8a7200f203ac1f900e902060088c29163e007c61240658a62155a031c01107ed01562db85bb08a900f601e8055162e076c5eb405583ba276a01ec011163e2f6c0ec8bfa806700cc595803d162d00ce01a803317cd0046032806300aa00442db85bd05060bec8214065802216ec29c852480c70154008851b0bbe026c0d5859900c60bec14e8a6701020ee42ef85dd1c66182c032408197de2e545f18bf717ae0fbc19140658bbe17842af80bc80c700442a580e10bbe026c0d585dd0bc22f7c71982eb12fa118c621405580aa026c49785dd0526177c0d58bdf135a043c87083b9059630d202ac92f0b7a01541158229050901562ef809b222606ac642829d00aa03fc58b4055813616ec008815f01c2177c0d58609053a177c07f40118022177c2db85dd0b763c3c2ab40259c662dea008c0630022177404d85df0356210c8da8299020a049c62140118bba018c2ef809b03561784008803b1c662c5c0908f6e8023026c01285dd0bbe06ac3e383bf00222c5c5eb8bef17be01542cc855701a20bec5fb838117c6088c06e40118136009403180810bbe17841dc8065216e019404d85df00c60414135802508ce004406b800104fa035206bc0250b6e16f417d828681ab026c2ef87c703b2035455484bf20c203cc43640d583b200cc11190010d5e3c7c7d486650bbe17742ab8381145e35145c4837518cd00462ef809b0f8e0efc2ee801080cb026c2ef8063020a1f1c1df85dd004a17844be846700ca004658d8b2300b20bec2cc8557164e2cd459f838101aa131c110801080cb026c2ef8063020a17844be84670f8e0efc012805518860bec06b806900ca07642cc8c031836304411280dd82c6004206bc5df110902062ee85df03560a545918bdf000238cc0ec82eb1109018e2ef809b01ba06ac03180250c5e177461180811c662f5c5f78bf109c2035a040c5990c5e308c2ef809b0356044c2f082eb01c6040c0408495152102062ef8bd709c20202081c5df0bc2304424a808081c7177c0d58c7b18862fc460a8b39190e03441f782fb021e07641dc8033044606241688c5081bb018c012809b0476177c2ee81ab052646f40008c3f17be043c01981d9135a393c1168feb0771018e012809b0c5e177c2de85bb19620a140d5828904563e6c889829d23122ccc86785df0bba16a47198b4d020d009604d8025045216dc2dd87a901ba006c03c8ea503a6095c7688f8700c5009679082290136177c2db85e10b76074c0e7826b00360094014845508ae43dc1c080e30206048c5898105172a066c5bd40e38bc2450a070c0e101c62582073c2c70c362d6436985ab053d038607380e10a9e257c4f084f3021201ec2b38af48213259c076c58100f5039e0708b0b095e12b44ab81bd12b1038e2a480e192ca03840718e3900f604440db896681c725940708e390c32038c4af82eb030a1dbc03d80e722ee2562073cb430309038e01b80e19616259407085d71c72038c0c2876f022a1ce2071c9651c7224642f481151ef50386070800b12bd03864b285d71c720bac0c2877116161fac32b40db8bae2f9205ec2eb14360ff205cc463036102ce3d58678812b175c33c408d8b5206740c2876f0e7a1cd4180406780f6050c49e88b480a715ac03d404b8c1e453a017cc830029004e80280da8017153c04280130a8600bc0258037010a153c0058543000e286c5e6908f1dda2adc3b78739008601ec0ad8569021225dc4a285810061012e0098511034a069c2ef861511b6012a005c053006e0214009804b00ce002c28881a5034e150c2ef8aa3155a337c04682590cc102360c2876f0d9a01ec0468ae10b0243bc49d40678096002c0098511034a069c2ef88da80a7153c0428037211d012e2a780850026150c017cd2d0526000401080b2802700dc04285430a9e004c0108f2905260004033802e80270254555804b002613ec029854307ba023c53180b78aa2193a04ac57b0026012c15e85510a9e0214287835302ae025441e80ed01c6040204ac03703f60214009804b0af60af40ab854f02560a4c0f588ee8107094c8cc404b802602dc012857b0a86012c4ff80b90b3a002c2ef8b65002e020c0a6808509fa02542a8854f006e20f40728eff109902e610b862b0c6e079c2cf905707c102de02580170cd10256009857b097644a2025c0950096004c0478aab14c615442a1864e812b004c1a9850f0096212c0428551007e153c2a1857b1e520a148808025107a04b4101404b8a9e021401089b905ce154401f80130016150c2bd85df009636842ce8211185e18e41ea82931c3e38844828e1d003e336a025c5431e52153c04280210026150c4d380370aa2008422e804b14ae21744f490f1012a2a7a025c99f005d) (ReplayFast.packedGroup 6 0x2cc180406188be30143b787210e1e1da2017c117030221e408f802f160e01840c2876f023a045c2eb8062805f045c254811d10fa2234005802f10d9047e0598885111a045c43f845f0bae30143b7818110f2018e042806300f504760598884822f00540598037110903ce2a8806081ab0bc401540b385d6035405985a881ab06743ad8184806306143bc86df16f23dd401840b385d606143ba80f30afa01ec24b80b305d606143b7873d00f6159c7d0832d01aa003c102811c81ab06143b88117005902ce08f82eb00f6159c079857d0972037406a80b2823f005c07940b3830a1dbc2eb80070165045e2eb81c5008503ce03d82eb030a1dbc39e85051a7a0ee408b82eb030a1dbc39e8d3d033a3e8419687510322047c0798bb70d55047e08b82eb030a1dbc2b38751023e1ffc0ae88c6823f179408f802d05d606143b785670bae269445b411f822e0bac0c2876f0e7a34f40ce81910ace183459480150ee616642664117822e13640798114823b175c39c85b9224d045e28280150abe047408b82c105d606143b781210bae047a090c6130179047e025802c823b0bac0c2876f0e7a1dc42d4819d035a047c2b6850d067204746ec908b117d04762b685d70239047e17585a9033a06b40c2876f0e7a14141848c69117a25c484585f90f5e14f46ec411d865a26fc6db802c822f0bac0c2876f0e7a045c2d4819d0e69045e08b879f005a183c17581850ede14142eb80f30f121ce448181810a41045e28281c2822b060445c411180de06ba087c52d0a6e01aa084c8cd111a24ac4aa81df135104162a6802c820706cc41240a181420e7c07040f58c662eea001c0031e1903a6001826881cb000c0a240e38006225206fc003032903760018acc81af000c29a40d580062a92066c00305ed032600185ac817b000c0e440b980062e4a05ac003228d02b600191448137000c55140818006160a03fc003163901f60018cea80ef000c181407580063b32039c003168101be001818e80db000c31c406b8006174a033c01b003a140a030c03d0a8600f4005806101c200dc05c85d71db617fc3b787750e9a005403d806310c23ccc033406390c221b2030c03d00c2018c03584bb081e3bbc0d1406b807a01845fa40638042193401e85430ae609548964061801600f61758009807a0024491403d81c2000c1758923007a268c5e1876f0d9a01843e38575097233ac69b893880c3000c32682eb13462f0c3b88923057e09442bb89c5005a011401a8057091e24e2022c5d712de0c044df403d800619344d18bc30eda397c3058015007a0afc12885770b0e00b4309826f0c7225f425a896f06620c040ac403d9346005430585e90abe3e22019c34706b2241a016c03d006600b4022898f1102181c48f8549132205ac4c54055866a0382022c05500c20112016c02d007501863cf803c80ab00f401b8988808b26440b7860b0f5e10bc4b54019994e3f4476f807d09de039400c80af230500b6016817b129100f61258033929200b603d8049131e264401688c1006600542f280371312121c4404035800603a2016c035005a01244c781850ede02141288989007a1dcc03d403d8092263c01687af12d615b40dd4035802a00ce26c8049131e26442f2860b214201ec59481b70ad6262404288c0805b01244c782eb13120214460891f005a25e401b80151322182c2f48053207500b601b90a1002a02144608991005a25ac017c02f08d21544070402f8ae2421a016c99120f2150c49a898b016a2202012d09504a2064c3544011833e4452004c26b0041001636c873102da05d402c82708007002401a8003002218c4316802504160012012c43500050016001803f000600cc0128129005e00b400280cd005e177c2ee8e32800b00445bd8b8103f20012016c5dd119500960178033000600442ef86310bba178431681fd1fa2085c016803d004900be2f0857f005e12fc0228aa9113a00bc02280f500aa01840198289000601cc2bf84bf155228d44aa80ad002231441798c2c80c3000c03980110c6218942ee81e1124d015602280ad000600442ef85dd185a155c01f84350a3614cc5b58bf101923052022c033000618bc31285e1006a03840228129171a13bc05c4045800618bc31681fd00c216a2017c02f000616dc2dd839b08a100f600185e102520402017d19d01c2178405c802e806700cc01ac003073610ca019cc3f006a30e40198c42806b30fc0708035070630da01ac0030c5e177c2f0862d008a0d6c1b0831b007e0f82019c00300ee0e6c61b801f871e0382001c0030865002600886250c5a167a001c0750a963ca400180110b7a18c4312800906160a148de400980ea1894008862d0b3e152c0048054800701d400886250c5a167c2a583970006317c63d80350066018c00f81f518e900ce0088c2d00ea152c1c085df0c4a18b40d5818b03ee090c60a4003800601d400886250c5a167c2a581f4800701d41cb806b015a004403a86db0702177c2f080330e0a3d7c001806d00de044c03f8213007901ae00886250c5a04e42cf4033802201d436d83810bbe00cc0d581f70006020403580750702004461489b71849020603a838100220202001c011000600d46108c5d180e316c5cf83e90436047c0bf40819842090c603406b848630344db8c108067004403a86db0702)) (q (ReplayFast.packedGroup 6 0x309a01ac0070116009425d800700a212dc01a81410c1e013c022890b013a0252027c13d004634ca012cc1d004a2cec02783e723160e5c072402f9676462c18c8a870432015a012c081005e307403280cf167645fc8c580fb065a12fc18c8025183a001c0d5812901161a7c02b40cf983a013c7b581fa804b018c0a0803d004a033a032c02f00c6002459d8603011a13cc1968007160e01840408064805f107c01780d51ed645fc249918a81ab050406a860322fe023425f8007010200d401e811b00f5035630a805703f5033e00480210f0a1d0432085a70a0d00be2fd802e801f003c0678053049600d40408037007a002430581490d76169401840cfa0c2092a061c36901c1030620580e0817b0e2407040b5871a0382059c39101c102a61c980e080d301a407040a188ca0382049c39501c1023e23984d6811311cc1dd408788e6052a042c473029900b6265802c80a312cc01640478c2600b201fc5f702e1003e0078045007e15dc03d808f011a0204023802d0112011c016800b028200f4305801300421dfc365800909ea012c00a842700a202142d590ee810b004c025803d058e0084305800b02821ce43c886570e220024761875d04b6010c003804109ba137c252808501c10146009804b007a16cc8774047804200f43058013001605043c287410096011c0738014808f004c005800900a201042a58df101c100fe009804b0016050401e803f001e0114163860b004202043bf878d008e1f7a01fc07b0026012c0058141001200f43058021001e011416380810e721dfc7d9878d0f221b2c1d086430b5612fc01f82a0810b0ddc8c490b3008612fc2f68796804301ec2b58567004200d202bc0e308f9003e03d860d057a1854009800b009600240a0856709ea02043c28755001e00b40b38053017a092a007c0130102002c004807b0282159c30687850e82012c2bb82bd001e03740298057233e0102040c085010e024c455808081270214043847b094600b2044c01701b90216256804081070224018406786660382032c08b0a1501665b7807a809b150c004808b0ff500fe09b915c80531034070402180160022000c0930001004e054803f010a0024128864d0aee004c033859f0afe0302009c0a900420944042864d0aee013401f80a9057e0944042864d0aee004c014801d0fc2149c04187d10b3e02d42c84021857e02142bb8021041101362cf8065014100fe054804d04de0afc05984b7137602d403d80a921aa0734016825105e207dc77288e314ce00fc1de86a90d4a1ba410d80590752034c343813e816709bc0548251010a19342bb90d50b3e155c2988cd90c7502a605482510c9a15dc2cf8405080e1162054c54b04a219342bb859f21f2435202bc0570016035202bc00b00f6002425d8b3b001e015c5b7400980122682049c0090125027e004908e8047002401140958012041a023c009008d02460048118811f0024067408d8012269a045c0091c65021e0048f8c8103002455a406780122812031c0090f810186004869480af00245714053801225d2025c00912a50116004893e8087002449440418012260a01ec009135d00d600488ca80630024445402f8c2a097c035402585862a1a010c03f0ece021a004c031005e0024103802f00420094004803511a207ea01ac02f0c2600c40048bab1db20682010c021001202140168031030a1dbc2eb804b005e002404f8e52805f00bc018c0f3001100be0108009010a06143b68e5f0ede1c840128a1b0bae38e403d8031005e024439c88bf053601ec00a8e530aa20eb4016842d084e3efc2a188c706fe3aec25f8c2a806301ec71c9051119900be03d80150c9a02140c2876f0bae218445b88bf02d2055403085a9011600b2010c02500120084021800b00f615ac08a402180420094017909f030a036c3b7402f804206143b785d7005e06ec39c800f1dd900be06c8025806e002600480c3006a00c40128009160e00bc01e4035806200242af85b8806302cc25484a3005a00c42ca8ab88063009423d8014805f06143b880b30d9e175c1548656804b009401884ad005d00c6059897c805f02cc13f4025801202cc02988c48013002405989a2801301ec03380b30aee00d4012800900420afc128802e804b005c01a857700ce00c41288969004a00be4d5854b0afe2ddc5548041097e3b5a012c57701ba00bc07c80450b52138c05e8f8f011e282401240318aee019c01a8031016624e2018c64b016600c44a64045833a192c5e187750d6600bc2fe87e1008a02f4054855703ca08ec02b857f0b1e1f8c3c7404597861dbc0598a2700c6025201ac0670c9615dc5e1877101660af401a80dd008a00b2033c01500ce02040108251057e19342bb8bc30eda397c2c3802d0c2601b425a85a921aa19340bc8ef081032f0c3b68e5f01020b0c36e84bf00ce035c709802c8103019c06b802d0c26109c25485b9011a10b40888081050a065c0878502822315dc13085b9002e184c04684b509fe01b44c0808f030d035e8108061058602cc00390d50f31019e5e1876d1cbe1dc42f280b30d9e0af408b825f00ce00b48c28c0f0ab22ca2033c11700ce0b0c12f861508720a14213810e80cf045c00785a904be18545e1876d1cbe1b7425f85fb084e02040888c2b01ae019a08bc02122a60084347878e80c7) (q (ReplayFast.packedGroup 6 0x2a002c0010022003c4d1897d000a000c01d800901410016003801112460b2c0068005133a007c009d03701e21e4c2d883f48023001c00880030035004600b80110aee004c00689a9005e24ac0df801d0e761d143a386b50b1a3dd40f1401d8002004c00480211309005e00080130012261402a801d0002003400989a9001201a401d8003125600444c28055000e1cec361913f002e214a008c0010012004c4c28055001a001c46680370022000c034803a8027004c001803b02f6001a008cdb30d62004200bc001005e126c03f87b28027004c0008505000a001c004800d002e40dc3c887930e7a1d2c2c6897f0043015400ecfa100f5005e000891d00aa214a003c009000e003c0134007801a00ac012800109e600a40168055000e00842b780350a1a1cec3a380ed0bde008c0018038800f003c000802700f600a4004802d00aa3e8439d874709ea003401580330bde008c00180170076166480b8006802f000c000803b0aee00bc0138029005a002402a80690142005c07c86f319e601b452d835b07ae03d2003c06901423422002c00d01da26740768887000e1fac2ec801d022617b4076860b007a0b2c3ec80130efe090432086c3043e034c1fd8165029e001479f858b20aa075c756827104ba3d72009c001002500f6076802a800f03b400689248007000c0034039807605ec01d802d0072040401481fb0062002403480a1003100e601c800d0566003c01d8103047e07dc7d880cb1b5e1d1435a8b5a807303dc016400b8016211201bc00b021100d600589f08067002c5704003851a000a018c647000500be3228002805b002c4a3402b8016253a014c00b10f1009e005894c804b002c4aa40238016245a010c00b1171007e38b8922803b002c14880068027286c2518012803705ec01d4013820a000a007c54f000500362a480028017012400140098aaa000a003cf5b000700040018013004202040008bcd007a182c3bf874f00f6001c3ff808c800f02040264003979a012c0108081007a182c32b87110002003c25f80410042060400a8037005a00243cf800d083a014c0a881988003000c04080010012001c00e87fa800f000c00380010012020401580591b25001e00380031b260cb400990790042006a003c0030002002400f800b000d006e00180630102000400d8008800f0204003401d80060004045400b80ce014a003c85300110006003801f00023de42078543183a01440058003003a3e441968043011a183c01881bf0102008400a8053004600a41e88a6716a1007661380018002009428b8b3a8003009400f8003000e150c04680271676007414980a70162074c000401d803e002c20f85730146150c89a802500fa007474b80bf03e10076001801f004e002c22e8025167615cc018864d1f22107c0518543226a16fc07d8113011a001c017812900ee033411b899f061e007405e80b50186031c6598ccf02fa339a017c57300fa04cc8d580a500f1009e00f8003000e00ec7d28295195d009600f89cb088218cc28c800b031a1daa00fc5510a96000c04680390102022c00484f3160e0184438803c8037022c74640038aaa000c2f985490469000e00385f3021615542a78049000e006c0018647096e058427280c9012e133c17381248007006c0fb841f022615542a785f30092001c2bb869b0a9219140b9827714ce18840288441000604a405c813108aa115c0398379064203a425f810d0562023c23a80af044e167c11d801f002a0094013802f0166024c06880c11b6a38dc0be8e06805f00bc0548d5d1a161bc2017cdcf02a6355a013c02905a6019c6ab8e351c92381406283a302f900964a689a31fd6248a00fc05d1ba9007600e8c910126356200ec0bd016a325200dc01b108e007200dc69b003601242a780070c6618a424d80510976183c140859f0afe07a43bf8e5f111a21e481b88748037211c024854f01fe006c00ec41f0be6012478a91130d36014404784548037006c0948f5a8037153c0d5801b0a9e06ac20f85550be600744cf8093003e115c660817300bd007634f841f0be6001c0568075007e1bba00dc555198a37b40548de708821a6a003c0250a9e001c8bf918b08060074144807100362cec31b8051058a023a00dc007003a0094144834f06b204bc220802e800f0094003801b06a60d1c013804701121962013c0250bf6107c019850f00d5006e0128573083e001c2fd80250036009c28c84f9184e006c01280b701f9009e5d581a901fa01bc31084488037006c00e80070c9a013c00d81f2803b0094013801b003a0d6434881310121009e01a8f79004e024201ac0250bf6001c20f803501d6071c02284f91756243a022c035004e016a01ac0fd004f462c8bf8655004a009c4e585fb083e01ac13088d7013d009e2a88025800e0094314849b096e009c02483e7006a00ec0228183002901164d687fa806b009c012862907ce012425b8844804f009402884b70c4217ec20f802704c201d48bf918b050a100c0bb808e804f009400386210bf6107c0dc8025000e014425b8637083e00d4022805704be02448bf80272246459a013c027026207b40e04057a35e45fa022c6210c5217ec022804f235e02140438c2b01de026c14380bb0a76037a027c24d015607ba022c2d705be021a01ac0250976001c01a8f910132) (ReplayFast.packedGroup 2 0x400380050c16000c43f800d0106221c444887d0f3e092a002c88d0007000c008800f001a2672001c0090002001c005801500620014008800f134605ac4918003007601a47d881010031002e00780070a3600444d180ed0016000c491801f0596004a005c01109b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31420 : (runProg 6 (evenMask 217) (s31420,get4 s31420 0) p31420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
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
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h75 h78 h84 h85 h90 h104 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u21 := (R u85 Z1023 85)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s31420 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4523,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u85 Z1103 85),(R Z5499 u117 117),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u71 Z2019 71),(R Z6412 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7594 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1390 u75 75),Z5665,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2320,(R Z6688 u104 104),Z2320,Z2320⟩,Z3388⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5288 u117 117),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1643,(R (R Z5859 u117 117) u127 127),Z1643,Z1643⟩,⟨(R u121 Z2548 121),(R (R Z6874 u104 104) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3689⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1818,Z6126,Z1818,Z1818⟩,⟨Z2836,Z7096,Z2836,Z2836⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4679 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1146 7),Z5530,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),Z6502,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3198 126),(R (R Z7736 u28 28) u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z5136 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1470 u30 30),(R (R Z5704 u117 117) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2356 62),(R Z6738 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3472⟩,⟨⟨(R u16 Z557 16),(R (R Z5320 u26 26) u90 90),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u65 Z1698 65),Z5988,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,(R Z6896 u104 104),Z2632,Z2632⟩,Z3735⟩,⟨⟨(R Z885 u26 26),(R (R Z5406 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1871,(R Z6206 u75 75),Z1871,Z1871⟩,⟨(R u57 Z2935 57),(R Z7220 u75 75),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3947⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4798 u26 26) u90 90) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1203,Z5596,Z1203,Z1203⟩,⟨Z2180,(R (R Z6552 u28 28) u104 104),Z2180,Z2180⟩,⟨(R Z3234 u64 64),(R Z7793 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z5200 u26 26) u90 90),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5737 u127 127),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2404,Z6798,Z2404,Z2404⟩,Z3550⟩,⟨⟨Z638,(R (R (R Z5339 u26 26) u90 90) u127 127),Z638,Z638⟩,⟨Z1740,Z6028,Z1740,Z1740⟩,⟨Z2665,(R Z6927 u104 104),Z2665,Z2665⟩,Z3780⟩,⟨⟨Z935,(R Z5439 u117 117),Z935,Z935⟩,⟨Z1925,Z6262,Z1925,Z1925⟩,⟨(R u121 Z2955 121),(R (R Z7289 u75 75) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4262 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4883,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1276 121),Z5632,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2255,Z6620,Z2255,Z2255⟩,Z3339⟩,⟨⟨Z387,Z5247,Z387,Z387⟩,⟨Z1590,(R Z5788 u127 127),Z1590,Z1590⟩,⟨(R u16 Z2472 16),(R (R Z6843 u28 28) u104 104),(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3620⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z5358 u26 26) u90 90),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1762,Z6074,Z1762,Z1762⟩,⟨(R Z2744 u21 21),(R Z7040 u75 75),(R Z2744 u21 21),(R Z2744 u21 21)⟩,Z3825⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5460 u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1974 u104 104),(R Z6364 u28 28),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7518 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R (R Z4298 u26 26) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4567,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u85 Z1108 85),Z5509,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R Z2024 u104 104),Z6420,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3124,(R Z7613 u104 104),Z3124,Z3124⟩⟩,⟨⟨Z270,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z270,Z270⟩,⟨Z1426,(R Z5671 u127 127),Z1426,Z1426⟩,⟨Z2332,Z6708,Z2332,Z2332⟩,Z3427⟩,⟨⟨Z514,(R Z5297 u127 127),Z514,Z514⟩,⟨(R Z1655 u80 80),Z5954,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2582 u52 52),(R Z6880 u108 108),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3694⟩,⟨⟨(R u1 Z814 1),(R (R Z5391 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1823,Z6146,Z1823,Z1823⟩,⟨Z2843,(R Z7102 u104 104),Z2843,Z2843⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4784 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1161 71),(R Z5541 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6514 u104 104),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3202 126),(R (R Z7743 u28 28) u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z5155 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1476,Z5711,Z1476,Z1476⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6750 u75 75),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3501⟩,⟨⟨Z586,(R (R Z5325 u26 26) u90 90),Z586,Z586⟩,⟨(R u65 Z1704 65),Z5996,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2640 116),(R Z6906 u75 75),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3741⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5411 u26 26) u90 90) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1885,(R (R Z6214 u75 75) u104 104),Z1885,Z1885⟩,⟨(R u57 Z2940 57),(R (R Z7243 u75 75) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4022⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4836,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1210,Z5603,Z1210,Z1210⟩,⟨Z2187,Z6576,Z2187,Z2187⟩,⟨(R u126 Z3303 126),(R Z7803 u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1558,(R Z5746 u127 127),Z1558,Z1558⟩,⟨(R Z2427 u43 43),(R Z6808 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3579⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R (R Z5344 u26 26) u90 90),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨Z1749,(R Z6036 u75 75),Z1749,Z1749⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6964,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3786⟩,⟨⟨Z942,Z5446,Z942,Z942⟩,⟨Z1937,Z6270,Z1937,Z1937⟩,⟨(R u121 Z2959 121),(R Z7353 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4274 u26 26) u90 90)⟩⟩,⟨⟨⟨Z161,Z4892,Z161,Z161⟩,⟨(R Z1282 u90 90),Z5641,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2259,(R Z6636 u104 104),Z2259,Z2259⟩,Z3353⟩,⟨⟨(R u65 Z418 65),Z5256,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1602 u127 127),(R (R Z5834 u117 117) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6852 u108 108),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3642⟩,⟨⟨(R u7 Z719 7),(R (R Z5363 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1771,(R Z6084 u104 104),Z1771,Z1771⟩,⟨(R u62 Z2780 62),Z7055,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3837⟩,⟨⟨(R u85 Z1051 85),Z5466,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R u7 Z1981 7),Z6376,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),(R Z7547 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4311 u26 26) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4627,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1116,Z5519,Z1116,Z1116⟩,⟨Z2052,(R Z6430 u104 104),Z2052,Z2052⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7698,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R Z5100 u84 84),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5687,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2342,Z6724,Z2342,Z2342⟩,Z3445⟩,⟨⟨(R Z519 u43 43),(R Z5306 u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1659,(R Z5964 u75 75),Z1659,Z1659⟩,⟨(R u116 Z2590 116),Z6887,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3710⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5396 u26 26) u90 90) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1831,Z6166,Z1831,Z1831⟩,⟨(R u120 Z2858 120),(R Z7148 u108 108),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4788 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R Z5562 u117 117),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨Z2136,Z6524,Z2136,Z2136⟩,⟨(R u126 Z3206 126),(R (R (R Z7759 u28 28) u104 104) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z5188 u84 84) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u85 Z1484 85),(R Z5716 u127 127),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R u126 Z2377 126),(R Z6757 u75 75),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3509⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R (R Z5329 u26 26) u90 90),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1723,Z6004,Z1723,Z1723⟩,⟨(R u116 Z2645 116),(R (R Z6912 u75 75) u104 104),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3756⟩,⟨⟨(R Z915 u90 90),Z5419,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1899,(R Z6230 u75 75),Z1899,Z1899⟩,⟨(R u57 Z2946 57),(R Z7266 u75 75),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4845 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u120 Z1223 120),Z5611,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6586 u108 108),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3317,(R (R Z7823 u104 104) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z341 7),Z5215,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1572,(R Z5767 u127 127),Z1572,Z1572⟩,⟨(R u107 Z2434 107),(R Z6814 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3594⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1753,Z6049,Z1753,Z1753⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6993 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3803⟩,⟨⟨(R Z967 u84 84),(R Z5450 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1950,(R Z6280 u108 108),Z1950,Z1950⟩,⟨(R u121 Z2963 121),Z7377,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4286 u26 26) u90 90)⟩⟩,⟨⟨⟨Z166,(R Z5067 u84 84),Z166,Z166⟩,⟨(R Z1362 u28 28),(R Z5652 u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2264 u43 43),(R Z6654 u104 104),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3372⟩,⟨⟨(R u65 Z431 65),Z5262,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1606,(R Z5842 u127 127),Z1606,Z1606⟩,⟨Z2507,(R Z6858 u104 104),Z2507,Z2507⟩,Z3649⟩,⟨⟨(R u7 Z725 7),(R (R Z5368 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1791 u43 43),Z6098,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u62 Z2792 62),Z7061,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3860⟩,⟨⟨(R (R u85 (R Z1073 u69 69) 85) u117 117),Z5482,(R (R u85 (R Z1073 u69 69) 85) u117 117),(R (R u85 (R Z1073 u69 69) 85) u117 117)⟩,⟨(R u7 Z1990 7),(R Z6386 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),Z7581,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4407 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4651,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,Z5525,Z1129,Z1129⟩,⟨(R Z2056 u56 56),Z6440,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u62 Z3191 62),(R (R Z7723 u104 104) u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z5125 u84 84),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5696,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2347,Z6732,Z2347,Z2347⟩,Z3456⟩,⟨⟨Z550,(R (R Z5315 u26 26) u90 90),Z550,Z550⟩,⟨(R u65 Z1689 65),Z5976,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,Z6892,Z2611,Z2611⟩,Z3725⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R (R Z5401 u26 26) u90 90),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1848,(R Z6184 u75 75),Z1848,Z1848⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R Z7163 u104 104) u108 108),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4793 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1175 71),(R (R Z5583 u117 117) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2157,(R Z6542 u28 28),Z2157,Z2157⟩,⟨(R u126 Z3210 126),Z7776,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5195 u26 26) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1496,Z5732,Z1496,Z1496⟩,⟨(R u126 Z2388 126),Z6772,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3531⟩,⟨⟨(R u14 Z603 14),(R (R Z5334 u26 26) u90 90),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1729,(R Z6014 u108 108),Z1729,Z1729⟩,⟨(R u116 Z2649 116),Z6923,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3763⟩,⟨⟨Z921,Z5429,Z921,Z921⟩,⟨(R (R Z1921 u69 69) u117 117),Z6244,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u121 Z2951 121),(R (R Z7273 u75 75) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4231⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4861,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1235,(R Z5616 u127 127),Z1235,Z1235⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),Z6602,(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨Z3322,(R (R Z7845 u104 104) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z361 71),Z5228,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1581,(R Z5778 u127 127),Z1581,Z1581⟩,⟨Z2454,(R Z6835 u108 108),Z2454,Z2454⟩,Z3613⟩,⟨⟨(R u16 (R u14 Z667 14) 16),(R (R Z5353 u26 26) u90 90),(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,⟨Z1758,Z6060,Z1758,Z1758⟩,⟨Z2722,(R Z7017 u104 104),Z2722,Z2722⟩,Z3809⟩,⟨⟨Z973,Z5456,Z973,Z973⟩,⟨Z1969,Z6352,Z1969,Z1969⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7494,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4293 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z5075 u26 26) u84 84) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1372,(R Z5659 u117 117),Z1372,Z1372⟩,⟨Z2313,Z6672,Z2313,Z2313⟩,Z3382⟩,⟨⟨Z470,Z5270,Z470,Z470⟩,⟨Z1634,(R (R Z5849 u117 117) u127 127),Z1634,Z1634⟩,⟨(R u121 Z2535 121),Z6868,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3670⟩,⟨⟨(R u16 (R u14 Z761 14) 16),(R (R Z5374 u26 26) u90 90),(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨(R u107 Z1802 107),Z6108,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u126 Z2815 126),Z7084,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3864⟩,⟨⟨Z1088,Z5488,Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z6400,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3059 121),(R Z7590 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4531,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 Z1104 85),(R Z5502 u127 127),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u71 Z2021 71),Z6414,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7596 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1391 u75 75),Z5666,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2323,(R Z6690 u108 108),Z2323,Z2323⟩,Z3390⟩,⟨⟨(R Z490 u90 90),Z5292,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1650,(R Z5862 u127 127),Z1650,Z1650⟩,⟨(R Z2556 u117 117),(R Z6875 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3690⟩,⟨⟨(R u16 Z777 16),(R (R Z5380 u26 26) u90 90),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1819,(R Z6130 u28 28),Z1819,Z1819⟩,⟨Z2837,(R Z7097 u28 28),Z2837,Z2837⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4691 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1148 7),(R Z5531 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z6508,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3199 126),(R (R Z7737 u28 28) u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z5137 u84 84) u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1471 u21 21) u30 30),(R Z5707 u127 127),(R (R Z1471 u21 21) u30 30),(R (R Z1471 u21 21) u30 30)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6741,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3489⟩,⟨⟨(R u16 Z559 16),(R (R Z5321 u26 26) u90 90),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨(R u65 Z1700 65),(R Z5990 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2634 u52 52),(R Z6897 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3737⟩,⟨⟨Z887,(R (R (R Z5407 u26 26) u90 90) u127 127),Z887,Z887⟩,⟨Z1873,(R Z6208 u75 75),Z1873,Z1873⟩,⟨(R u57 Z2936 57),(R (R Z7223 u75 75) u108 108),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z3986 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4822 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1205 u56 56),(R Z5597 u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2183 u108 108),(R (R Z6554 u28 28) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3235 u64 64),(R Z7798 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z334,(R (R Z5201 u26 26) u90 90),Z334,Z334⟩,⟨Z1553,(R Z5739 u117 117),Z1553,Z1553⟩,⟨Z2409,Z6799,Z2409,Z2409⟩,Z3572⟩,⟨⟨Z641,(R (R Z5340 u26 26) u90 90),Z641,Z641⟩,⟨Z1743,Z6030,Z1743,Z1743⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6928 u108 108),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3782⟩,⟨⟨Z938,Z5441,Z938,Z938⟩,⟨Z1928,Z6264,Z1928,Z1928⟩,⟨(R u121 Z2956 121),(R Z7322 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4263 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,(R Z4885 u117 117),Z141,Z141⟩,⟨(R u121 Z1277 121),(R Z5634 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2256,Z6628,Z2256,Z2256⟩,Z3341⟩,⟨⟨(R u1 Z389 1),Z5248,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1591,Z5821,Z1591,Z1591⟩,⟨(R Z2475 u64 64),(R (R Z6844 u28 28) u108 108),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3632⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R (R Z5359 u26 26) u90 90) u117 117),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1763,Z6076,Z1763,Z1763⟩,⟨(R Z2745 u21 21),(R (R Z7043 u28 28) u75 75),(R Z2745 u21 21),(R Z2745 u21 21)⟩,Z3830⟩,⟨⟨(R (R Z995 u28 28) u52 52),Z5462,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1975,Z6366,Z1975,Z1975⟩,⟨Z3018,(R Z7522 u28 28),Z3018,Z3018⟩,(R (R (R Z4299 u26 26) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4575 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u85 Z1110 85),Z5513,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨Z2035,Z6424,Z2035,Z2035⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7614 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z286,(R (R (R Z5086 u26 26) u84 84) u90 90),Z286,Z286⟩,⟨Z1427,Z5681,Z1427,Z1427⟩,⟨Z2334,Z6713,Z2334,Z2334⟩,Z3428⟩,⟨⟨(R Z515 u43 43),(R Z5299 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1656 u80 80),Z5956,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2585,Z6882,Z2585,Z2585⟩,Z3696⟩,⟨⟨(R u65 Z840 65),(R (R Z5392 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1825,(R Z6150 u104 104),Z1825,Z1825⟩,⟨(R Z2848 u56 56),(R Z7103 u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3879⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4785 u26 26) u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z1163 71),Z5544,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6516 u104 104),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3203 126),(R (R Z7749 u28 28) u104 104),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z5171 u84 84) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u85 Z1478 85),Z5712,(R u85 Z1478 85),(R u85 Z1478 85)⟩,⟨(R u62 Z2365 62),(R Z6751 u75 75),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3503⟩,⟨⟨(R (R Z593 u75 75) u80 80),(R (R (R Z5326 u26 26) u90 90) u127 127),(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨Z1706,Z5998,Z1706,Z1706⟩,⟨(R u116 Z2642 116),(R Z6909 u75 75),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3750⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5413 u26 26) u90 90) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1893,(R (R Z6216 u75 75) u104 104),Z1893,Z1893⟩,⟨(R u57 Z2941 57),(R (R Z7244 u75 75) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4837 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u120 Z1212 120),Z5606,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2188 u108 108),Z6578,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z7808 u104 104) u108 108),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5206 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1560,(R Z5748 u117 117),Z1560,Z1560⟩,⟨(R u107 Z2428 107),Z6810,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3589⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R (R Z5345 u26 26) u90 90),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨Z1750,Z6040,Z1750,Z1750⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6967 u108 108),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3787⟩,⟨⟨Z943,Z5447,Z943,Z943⟩,⟨Z1943,Z6272,Z1943,Z1943⟩,⟨(R u121 Z2960 121),(R Z7355 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4275 u26 26) u90 90)⟩⟩,⟨⟨⟨Z162,(R (R Z4900 u117 117) u127 127),Z162,Z162⟩,⟨Z1341,(R Z5646 u127 127),Z1341,Z1341⟩,⟨Z2260,(R Z6638 u108 108),Z2260,Z2260⟩,Z3355⟩,⟨⟨(R u65 Z421 65),(R Z5257 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1603 u127 127),(R Z5837 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2504 u80 80) u104 104),Z6853,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,Z3644⟩,⟨⟨(R u7 Z720 7),(R (R Z5365 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1787 u43 43),(R Z6086 u108 108),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u62 Z2781 62),(R Z7058 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3854⟩,⟨⟨(R u85 Z1054 85),Z5467,(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R u7 Z1984 7),Z6378,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3029 57),(R Z7548 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4635 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1119,Z5521,Z1119,Z1119⟩,⟨(R Z2053 u56 56),(R Z6432 u104 104),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7705,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R Z5103 u84 84),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5689 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2344,Z6725,Z2344,Z2344⟩,Z3449⟩,⟨⟨Z546,(R Z5308 u117 117),Z546,Z546⟩,⟨(R u1 Z1663 1),Z5966,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2596,Z6888,Z2596,Z2596⟩,Z3712⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R (R Z5397 u26 26) u90 90),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1833,(R Z6172 u75 75),Z1833,Z1833⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7153 u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4789 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R Z5565 u127 127),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨Z2140,Z6532,Z2140,Z2140⟩,⟨(R u126 Z3207 126),Z7769,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5192 u84 84) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1485,Z5726,Z1485,Z1485⟩,⟨(R u126 Z2380 126),(R (R Z6759 u75 75) u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3512⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),(R (R Z5330 u26 26) u90 90),(R (R (R Z597 u75 75) u80 80) u108 108),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,⟨Z1724,Z6008,Z1724,Z1724⟩,⟨(R u116 Z2646 116),Z6918,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3757⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5423,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1902,(R Z6232 u75 75),Z1902,Z1902⟩,⟨(R u57 Z2947 57),(R (R Z7267 u75 75) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨Z88,Z4847,Z88,Z88⟩,⟨(R u120 Z1224 120),Z5612,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),(R Z6588 u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨Z3318,(R Z7824 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z5216,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1574,Z5772,Z1574,Z1574⟩,⟨(R u107 Z2438 107),Z6815,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3596⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R (R Z5350 u26 26) u90 90),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1755,Z6050,Z1755,Z1755⟩,⟨(R u116 Z2706 116),(R Z6995 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3805⟩,⟨⟨(R Z968 u84 84),Z5452,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1957,Z6284,Z1957,Z1957⟩,⟨(R u121 Z2964 121),(R Z7378 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4287 u26 26) u90 90)⟩⟩,⟨⟨⟨Z185,(R Z5071 u84 84),Z185,Z185⟩,⟨(R Z1363 u28 28),Z5653,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,(R Z6656 u104 104),Z2295,Z2295⟩,Z3373⟩,⟨⟨(R Z436 u75 75),(R Z5264 u117 117),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u16 Z1614 16),Z5845,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u57 Z2509 57),(R Z6859 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3651⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5369 u26 26) u90 90) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1793 107),Z6100,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7063 u104 104),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3861⟩,⟨⟨(R (R u85 (R Z1074 u69 69) 85) u117 117),Z5483,(R (R u85 (R Z1074 u69 69) 85) u117 117),(R (R u85 (R Z1074 u69 69) 85) u117 117)⟩,⟨(R u7 Z1992 7),Z6390,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7584 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,Z4421⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4659 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1135 7),Z5526,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,Z6446,Z2083,Z2083⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7729 u108 108),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z5130 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1447,(R Z5697 u127 127),Z1447,Z1447⟩,⟨Z2348,Z6734,Z2348,Z2348⟩,Z3458⟩,⟨⟨(R u16 Z551 16),(R (R Z5316 u26 26) u90 90),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u65 Z1692 65),Z5978,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z6893,Z2613,Z2613⟩,Z3727⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R (R (R Z5402 u26 26) u90 90) u127 127),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R u116 Z1854 116),(R Z6192 u75 75),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z7167 u108 108),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,Z3895⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4794 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1182,(R Z5586 u127 127),Z1182,Z1182⟩,⟨Z2159,(R Z6544 u28 28),Z2159,Z2159⟩,⟨Z3231,(R Z7777 u104 104),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5196 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u126 Z1530 126),Z5733,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2391 126),(R Z6775 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3534⟩,⟨⟨(R u14 Z606 14),(R (R Z5335 u26 26) u90 90),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1734,(R Z6016 u108 108),Z1734,Z1734⟩,⟨Z2655,Z6924,Z2655,Z2655⟩,Z3775⟩,⟨⟨Z922,Z5431,Z922,Z922⟩,⟨(R (R Z1922 u69 69) u117 117),Z6252,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2952 121),(R (R Z7274 u75 75) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4864 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1248 57),Z5625,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z6606,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,Z3326⟩,⟨⟨(R u71 Z363 71),(R Z5231 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1582,(R Z5782 u127 127),Z1582,Z1582⟩,⟨Z2459,(R Z6839 u28 28),Z2459,Z2459⟩,Z3615⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z5355 u26 26) u90 90),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1759,(R Z6062 u28 28),Z1759,Z1759⟩,⟨Z2740,(R Z7018 u108 108),Z2740,Z2740⟩,Z3821⟩,⟨⟨Z976,Z5457,Z976,Z976⟩,⟨(R Z1971 u104 104),Z6358,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7497 u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4294 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R (R Z5076 u26 26) u84 84) u90 90),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1376,Z5661,Z1376,Z1376⟩,⟨Z2316,(R (R Z6674 u104 104) u108 108),Z2316,Z2316⟩,Z3384⟩,⟨⟨Z481,(R Z5273 u117 117),Z481,Z481⟩,⟨Z1637,(R Z5852 u127 127),Z1637,Z1637⟩,⟨(R u121 Z2541 121),(R Z6869 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3672⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R (R Z5375 u26 26) u90 90),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨(R u107 Z1805 107),Z6114,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 Z2816 126),Z7087,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3866⟩,⟨⟨Z1089,Z5492,Z1089,Z1089⟩,⟨(R u7 Z1997 7),Z6406,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7591 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,Z4474⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4539 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 Z1105 85),(R (R Z5505 u117 117) u127 127),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u71 Z2022 71),Z6416,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7607 u104 104),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z247,(R (R (R Z5082 u26 26) u84 84) u90 90),Z247,Z247⟩,⟨(R Z1392 u75 75),(R Z5668 u117 117),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2325,(R Z6692 u108 108),Z2325,Z2325⟩,Z3422⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5294 u117 117),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1653 u80 80),(R (R Z5871 u117 117) u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2560,(R Z6877 u104 104),Z2560,Z2560⟩,Z3691⟩,⟨⟨(R u16 Z783 16),(R (R (R Z5381 u26 26) u90 90) u127 127),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1820,(R Z6131 u28 28),Z1820,Z1820⟩,⟨Z2839,Z7099,Z2839,Z2839⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1149 7),Z5537,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),Z6510,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3200 126),(R Z7741 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z5142 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1472 u21 21) u30 30),Z5709,(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨(R u62 Z2360 62),(R Z6743 u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3498⟩,⟨⟨Z561,(R (R Z5322 u26 26) u90 90),Z561,Z561⟩,⟨(R u65 Z1701 65),(R Z5992 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2635 u52 52),Z6898,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3738⟩,⟨⟨Z897,(R (R (R Z5408 u26 26) u90 90) u117 117),Z897,Z897⟩,⟨Z1876,(R Z6210 u75 75),Z1876,Z1876⟩,⟨(R u57 Z2938 57),(R Z7240 u75 75),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3997⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4832,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1206 u56 56),Z5598,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2185 u108 108),(R Z6568 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7799 u108 108),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5202 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1554,Z5741,Z1554,Z1554⟩,⟨(R Z2423 u43 43),(R Z6801 u104 104),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3574⟩,⟨⟨Z644,(R (R Z5341 u26 26) u90 90),Z644,Z644⟩,⟨Z1744,Z6032,Z1744,Z1744⟩,⟨(R u116 Z2694 116),Z6952,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3783⟩,⟨⟨Z940,Z5443,Z940,Z940⟩,⟨Z1931,Z6266,Z1931,Z1931⟩,⟨(R u121 Z2957 121),Z7325,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4266 u26 26) u90 90)⟩⟩,⟨⟨⟨Z158,Z4887,Z158,Z158⟩,⟨(R u121 Z1279 121),Z5636,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2257,Z6632,Z2257,Z2257⟩,Z3351⟩,⟨⟨(R u1 Z398 1),Z5251,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1600,(R Z5822 u127 127),Z1600,Z1600⟩,⟨(R (R Z2501 u104 104) u108 108),Z6849,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3633⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z5361 u26 26) u90 90),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1764,Z6080,Z1764,Z1764⟩,⟨Z2772,(R (R Z7049 u75 75) u108 108),Z2772,Z2772⟩,Z3833⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5463 u127 127),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1976 u104 104),Z6368,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z3019 57),(R (R Z7526 u28 28) u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4306 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4582,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1113,Z5516,Z1113,Z1113⟩,⟨Z2041,Z6426,Z2041,Z2041⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7623 u104 104) u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z289,(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),Z289,Z289⟩,⟨Z1430,Z5685,Z1430,Z1430⟩,⟨Z2336,Z6715,Z2336,Z2336⟩,Z3430⟩,⟨⟨(R Z517 u43 43),Z5301,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1657 u80 80),Z5958,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2586 u52 52),(R Z6884 u75 75),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3707⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R (R (R Z5393 u26 26) u90 90) u117 117),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1827,(R Z6154 u108 108),Z1827,Z1827⟩,⟨(R Z2850 u56 56),(R Z7124 u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3880⟩⟩,⟨⟨⟨Z35,(R (R Z4786 u26 26) u90 90),Z35,Z35⟩,⟨(R u71 Z1165 71),Z5545,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),(R Z6518 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),(R (R Z7750 u28 28) u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z5172 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1479,(R Z5713 u117 117),Z1479,Z1479⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6753 u75 75),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3505⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),(R (R Z5327 u26 26) u90 90),(R (R (R Z594 u75 75) u80 80) u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,⟨Z1712,Z6000,Z1712,Z1712⟩,⟨(R u116 Z2643 116),(R Z6910 u75 75),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3753⟩,⟨⟨(R Z913 u84 84),(R (R (R (R Z5414 u26 26) u90 90) u117 117) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1894,(R (R Z6218 u75 75) u108 108),Z1894,Z1894⟩,⟨(R u57 Z2942 57),(R (R (R Z7253 u28 28) u75 75) u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4839,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u120 Z1217 120),Z5609,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u107 Z2226 107),Z6580,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7809 u104 104),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R (R Z5207 u26 26) u90 90) u127 127),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1566,(R (R Z5749 u117 117) u127 127),Z1566,Z1566⟩,⟨Z2431,Z6811,Z2431,Z2431⟩,Z3591⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R (R Z5346 u26 26) u90 90),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1751,Z6046,Z1751,Z1751⟩,⟨(R u116 Z2700 116),Z6985,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3789⟩,⟨⟨(R Z964 u84 84),Z5448,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1945,(R Z6276 u104 104),Z1945,Z1945⟩,⟨(R u121 Z2961 121),Z7370,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4283 u26 26) u90 90)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5057 u26 26) u84 84) u90 90),Z163,Z163⟩,⟨Z1352,(R Z5648 u117 117),Z1352,Z1352⟩,⟨Z2261,Z6644,Z2261,Z2261⟩,Z3357⟩,⟨⟨(R u65 Z422 65),Z5258,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1604 u127 127),Z5838,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u108 108),Z6856,(R (R (R Z2505 u80 80) u104 104) u108 108),(R (R (R Z2505 u80 80) u104 104) u108 108)⟩,Z3645⟩,⟨⟨(R u7 Z722 7),(R (R Z5366 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1788,Z6090,Z1788,Z1788⟩,⟨(R u62 Z2789 62),Z7059,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3858⟩,⟨⟨(R u85 (R Z1070 u69 69) 85),Z5468,(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R u7 Z1986 7),Z6380,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3031 57),(R (R Z7557 u104 104) u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4391⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4646 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1121,Z5522,Z1121,Z1121⟩,⟨(R Z2054 u56 56),(R Z6434 u108 108),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7712,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z296 u69 69),(R Z5107 u84 84),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5691,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2345,(R Z6726 u104 104),Z2345,Z2345⟩,Z3451⟩,⟨⟨(R u16 Z547 16),(R (R Z5309 u117 117) u127 127),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R u1 Z1666 1),Z5968,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2598 116),Z6890,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3713⟩,⟨⟨(R u65 Z851 65),(R (R Z5398 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1836,(R Z6178 u75 75),Z1836,Z1836⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7154 u108 108),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4791 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1172 71),(R Z5571 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2149,(R Z6534 u28 28),Z2149,Z2149⟩,⟨(R u126 Z3208 126),(R Z7771 u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5193 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u85 Z1487 85),Z5730,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u126 Z2382 126),(R (R Z6760 u75 75) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3515⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z5332 u26 26) u90 90),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1726,(R Z6010 u104 104),Z1726,Z1726⟩,⟨(R u116 Z2647 116),Z6919,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3760⟩,⟨⟨Z917,Z5426,Z917,Z917⟩,⟨(R Z1919 u69 69),Z6238,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z2948 57),(R (R Z7268 u75 75) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4848 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u120 Z1228 120),(R Z5613 u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),Z6592,(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨Z3319,(R Z7826 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z5218 u117 117),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1577,(R Z5773 u127 127),Z1577,Z1577⟩,⟨(R u107 Z2440 107),(R Z6829 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3609⟩,⟨⟨(R u14 Z657 14),(R (R (R Z5351 u26 26) u90 90) u127 127),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1756,Z6052,Z1756,Z1756⟩,⟨(R u120 (R u116 Z2709 116) 120),(R (R Z6996 u28 28) u104 104),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3806⟩,⟨⟨Z969,(R Z5453 u127 127),Z969,Z969⟩,⟨Z1959,Z6292,Z1959,Z1959⟩,⟨Z2965,(R Z7379 u108 108),Z2965,Z2965⟩,(R (R Z4290 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (R Z5073 u26 26) u84 84) u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1366 u28 28),Z5655,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2304,(R Z6658 u108 108),Z2304,Z2304⟩,Z3375⟩,⟨⟨Z440,Z5266,Z440,Z440⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5846 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),(R Z6864 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3661⟩,⟨⟨(R u71 Z746 71),(R (R Z5371 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1796 107),(R Z6102 u75 75),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7064 u108 108),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3862⟩,⟨⟨(R (R u85 (R Z1075 u69 69) 85) u117 117),(R Z5484 u117 117),(R (R u85 (R Z1075 u69 69) 85) u117 117),(R (R u85 (R Z1075 u69 69) 85) u117 117)⟩,⟨(R u7 Z1993 7),Z6392,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),(R Z7588 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4666,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1137 7),Z5527,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),Z6448,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3195 126),(R Z7733 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z5131 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1459,(R Z5701 u127 127),Z1459,Z1459⟩,⟨(R u62 Z2351 62),Z6735,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3469⟩,⟨⟨(R u16 Z553 16),(R (R Z5317 u26 26) u90 90),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨(R u65 Z1694 65),Z5980,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2626,Z6894,Z2626,Z2626⟩,Z3729⟩,⟨⟨Z864,(R (R Z5403 u26 26) u90 90),Z864,Z864⟩,⟨(R u116 Z1860 116),(R Z6200 u75 75),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z7181 u75 75),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4795 u26 26) u90 90) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1187,Z5588,Z1187,Z1187⟩,⟨Z2161,(R Z6546 u28 28),Z2161,Z2161⟩,⟨(R Z3232 u64 64),(R Z7778 u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5197 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u126 Z1535 126),(R Z5734 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2396 u78 78),Z6776,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3545⟩,⟨⟨(R u14 Z609 14),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1735,Z6020,Z1735,Z1735⟩,⟨Z2658,Z6925,Z2658,Z2658⟩,Z3776⟩,⟨⟨Z924,Z5435,Z924,Z924⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6256 u28 28),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 Z2953 121),(R (R Z7278 u75 75) u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4255 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4866,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1251 57),Z5630,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2253,(R Z6610 u104 104),Z2253,Z2253⟩,Z3328⟩,⟨⟨(R u71 Z366 71),Z5236,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1584,(R Z5784 u117 117),Z1584,Z1584⟩,⟨(R u16 Z2461 16),(R Z6840 u28 28),(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3616⟩,⟨⟨Z705,(R (R Z5356 u26 26) u90 90),Z705,Z705⟩,⟨Z1760,(R Z6064 u28 28),Z1760,Z1760⟩,⟨(R Z2741 u21 21),(R (R Z7027 u104 104) u108 108),(R Z2741 u21 21),(R Z2741 u21 21)⟩,Z3823⟩,⟨⟨Z982,Z5458,Z982,Z982⟩,⟨(R Z1972 u104 104),Z6360,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7512 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4295 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R (R Z5077 u26 26) u84 84) u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1388 u75 75),(R Z5662 u127 127),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2318,(R Z6680 u104 104),Z2318,Z2318⟩,Z3385⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z5275,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1639,(R Z5856 u127 127),Z1639,Z1639⟩,⟨(R u121 Z2542 121),(R Z6870 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3675⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R (R Z5376 u26 26) u90 90),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨(R u107 Z1808 107),Z6118,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u126 Z2818 126),(R Z7090 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3868⟩,⟨⟨(R (R Z1101 u21 21) u30 30),(R Z5495 u117 117),(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,⟨(R u71 Z2016 71),Z6408,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3071,(R (R Z7592 u28 28) u104 104),Z3071,Z3071⟩,Z4490⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4562,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 Z1107 85),(R Z5508 u127 127),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u71 Z2023 71),Z6418,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3120 u108 108),(R Z7608 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u14 Z267 14),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1393 u75 75),Z5670,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2326,(R Z6698 u108 108),Z2326,Z2326⟩,Z3425⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z5296,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1654,Z5942,Z1654,Z1654⟩,⟨(R Z2581 u52 52),(R Z6878 u108 108),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3692⟩,⟨⟨Z811,(R (R Z5390 u26 26) u90 90),Z811,Z811⟩,⟨Z1822,Z6138,Z1822,Z1822⟩,⟨Z2842,Z7100,Z2842,Z2842⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4768 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R Z5538 u117 117),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6512,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3201 126),(R Z7742 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z5146 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u85 Z1475 85),Z5710,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u62 Z2362 62),(R Z6744 u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3500⟩,⟨⟨(R u16 Z564 16),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨(R u65 Z1703 65),Z5994,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2637 u52 52),Z6900,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3739⟩,⟨⟨Z909,(R (R Z5410 u26 26) u90 90),Z909,Z909⟩,⟨Z1879,(R Z6212 u75 75),Z1879,Z1879⟩,⟨(R u57 Z2939 57),(R Z7241 u75 75),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4834 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1207 u56 56),Z5601,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2186 u108 108),Z6572,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3302 126),Z7800,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z5203 u26 26) u90 90),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1557,(R Z5742 u127 127),Z1557,Z1557⟩,⟨(R Z2426 u43 43),(R Z6802 u108 108),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3575⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R (R Z5342 u26 26) u90 90),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨Z1746,(R Z6034 u75 75),Z1746,Z1746⟩,⟨(R u116 Z2695 116),(R Z6961 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3784⟩,⟨⟨Z941,Z5444,Z941,Z941⟩,⟨Z1934,Z6268,Z1934,Z1934⟩,⟨(R u121 Z2958 121),Z7346,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4270 u26 26) u90 90)⟩⟩,⟨⟨⟨Z160,(R Z4888 u127 127),Z160,Z160⟩,⟨(R u121 Z1280 121),(R Z5637 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2258,(R Z6634 u104 104),Z2258,Z2258⟩,Z3352⟩,⟨⟨(R u1 Z402 1),(R Z5254 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1601 u127 127),Z5826,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R (R Z2502 u80 80) u104 104) u108 108),(R Z6851 u104 104),(R (R (R Z2502 u80 80) u104 104) u108 108),(R (R (R Z2502 u80 80) u104 104) u108 108)⟩,Z3635⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5362 u26 26) u90 90) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,(R Z6082 u104 104),Z1765,Z1765⟩,⟨(R u62 Z2777 62),Z7054,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3835⟩,⟨⟨(R u85 Z1050 85),Z5465,(R u85 Z1050 85),(R u85 Z1050 85)⟩,⟨Z1977,Z6370,Z1977,Z1977⟩,⟨(R u57 Z3020 57),(R Z7541 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4307 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4587 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1114,(R Z5517 u117 117),Z1114,Z1114⟩,⟨Z2048,Z6428,Z2048,Z2048⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7629 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z292,(R Z5094 u84 84),Z292,Z292⟩,⟨Z1439,(R Z5686 u127 127),Z1439,Z1439⟩,⟨Z2339,Z6723,Z2339,Z2339⟩,Z3443⟩,⟨⟨(R Z518 u43 43),(R Z5302 u127 127),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1658 u80 80),(R Z5962 u75 75),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u116 Z2589 116),Z6885,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3708⟩,⟨⟨(R u65 Z845 65),(R (R Z5395 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1829,Z6158,Z1829,Z1829⟩,⟨(R u120 Z2857 120),(R (R Z7133 u28 28) u108 108),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4787 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R u71 Z1167 71) 85),Z5559,(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u121 Z2128 121),(R Z6520 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3205 126),(R (R Z7754 u28 28) u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z5176 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u85 Z1481 85),Z5715,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R (R Z6754 u28 28) u75 75),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3506⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),(R (R Z5328 u26 26) u90 90),(R (R (R Z595 u75 75) u80 80) u108 108),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨Z1714,Z6002,Z1714,Z1714⟩,⟨(R u116 Z2644 116),(R Z6911 u75 75),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3754⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5417 u26 26) u90 90) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1898,(R Z6224 u75 75),Z1898,Z1898⟩,⟨(R u57 Z2945 57),(R Z7265 u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4842,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1222,Z5610,Z1222,Z1222⟩,⟨(R u107 Z2232 107),(R Z6584 u104 104),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3306 126),Z7822,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z340 7),Z5211,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1571,(R Z5752 u127 127),Z1571,Z1571⟩,⟨(R u107 Z2432 107),(R Z6813 u104 104),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3593⟩,⟨⟨(R Z651 u69 69),(R (R Z5347 u26 26) u90 90),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1752,Z6048,Z1752,Z1752⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6992 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3801⟩,⟨⟨(R Z966 u84 84),Z5449,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1949,(R Z6278 u108 108),Z1949,Z1949⟩,⟨(R u121 Z2962 121),(R Z7372 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4285 u26 26) u90 90)⟩⟩,⟨⟨⟨Z164,(R Z5062 u84 84),Z164,Z164⟩,⟨Z1358,(R (R Z5649 u117 117) u127 127),Z1358,Z1358⟩,⟨Z2262,Z6652,Z2262,Z2262⟩,Z3359⟩,⟨⟨(R u65 Z430 65),Z5261,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1605 u127 127),Z5841,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u108 108),Z6857,(R (R (R Z2506 u80 80) u104 104) u108 108),(R (R (R Z2506 u80 80) u104 104) u108 108)⟩,Z3647⟩,⟨⟨(R u7 Z723 7),(R (R Z5367 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1790 u43 43),Z6092,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u62 Z2790 62),Z7060,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3859⟩,⟨⟨(R (R u85 (R Z1072 u69 69) 85) u117 117),Z5471,(R (R u85 (R Z1072 u69 69) 85) u117 117),(R (R u85 (R Z1072 u69 69) 85) u117 117)⟩,⟨(R u7 Z1987 7),(R Z6382 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3033 57),(R Z7578 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4647 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1128,Z5524,Z1128,Z1128⟩,⟨(R Z2055 u56 56),(R Z6436 u108 108),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 Z3181 62),(R Z7713 u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R (R Z5114 u84 84) u127 127),(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨(R Z1445 u84 84),(R Z5692 u127 127),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2346,(R Z6731 u75 75),Z2346,Z2346⟩,Z3452⟩,⟨⟨Z548,(R (R Z5314 u26 26) u90 90),Z548,Z548⟩,⟨(R u1 Z1672 1),Z5974,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2602 116),(R Z6891 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3715⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1847 116),(R Z6180 u75 75),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z7158 u104 104),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4792 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1174 71),(R Z5580 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2151,(R Z6538 u28 28),Z2151,Z2151⟩,⟨(R u126 Z3209 126),(R Z7772 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5194 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u85 Z1490 85),(R Z5731 u127 127),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u126 Z2386 126),(R Z6761 u75 75),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3528⟩,⟨⟨Z599,(R (R Z5333 u26 26) u90 90),Z599,Z599⟩,⟨Z1727,(R Z6012 u104 104),Z1727,Z1727⟩,⟨(R u116 Z2648 116),(R Z6922 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3762⟩,⟨⟨Z919,(R Z5427 u117 117),Z919,Z919⟩,⟨(R (R Z1920 u69 69) u117 117),Z6240,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u121 Z2949 121),(R Z7272 u75 75),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4191 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4860,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1229 u84 84),Z5615,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),Z6600,(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨Z3321,(R Z7827 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z344 7),Z5227,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1580,Z5777,Z1580,Z1580⟩,⟨(R Z2451 u127 127),Z6832,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3610⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R (R Z5352 u26 26) u90 90),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1757,Z6057,Z1757,Z1757⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7011 u104 104),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3808⟩,⟨⟨Z971,Z5454,Z971,Z971⟩,⟨Z1968,Z6350,Z1968,Z1968⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7491 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4291 u26 26) u90 90)⟩⟩,⟨⟨⟨Z189,(R (R (R Z5074 u26 26) u84 84) u90 90),Z189,Z189⟩,⟨Z1369,Z5656,Z1369,Z1369⟩,⟨Z2310,Z6664,Z2310,Z2310⟩,Z3380⟩,⟨⟨(R u14 Z453 14),(R Z5267 u127 127),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1633,(R Z5848 u117 117),Z1633,Z1633⟩,⟨(R u57 Z2518 57),(R Z6865 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3663⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5372 u26 26) u90 90) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 Z1799 107),(R Z6104 u75 75),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7082,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3863⟩,⟨⟨Z1076,(R Z5487 u127 127),Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z6398,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7589 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4671 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1139 7),(R Z5528 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6500,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3197 126),(R Z7735 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z5134 u84 84) u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z5703 u117 117),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R u62 Z2354 62),Z6737,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3471⟩,⟨⟨Z555,(R (R Z5319 u26 26) u90 90),Z555,Z555⟩,⟨(R u65 Z1695 65),Z5986,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2631,Z6895,Z2631,Z2631⟩,Z3733⟩,⟨⟨Z877,(R (R (R Z5404 u26 26) u90 90) u117 117),Z877,Z877⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6202 u75 75),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u120 (R Z2928 u104 104) 120),(R (R Z7217 u28 28) u75 75),(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩,Z3915⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4797 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1193,Z5591,Z1193,Z1193⟩,⟨Z2162,(R (R Z6550 u28 28) u104 104),Z2162,Z2162⟩,⟨(R Z3233 u64 64),(R (R Z7787 u104 104) u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5198 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u126 Z1541 126),Z5736,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2401,(R Z6796 u28 28),Z2401,Z2401⟩,Z3547⟩,⟨⟨Z625,(R (R Z5338 u26 26) u90 90),Z625,Z625⟩,⟨Z1739,Z6026,Z1739,Z1739⟩,⟨Z2659,Z6926,Z2659,Z2659⟩,Z3778⟩,⟨⟨Z926,Z5438,Z926,Z926⟩,⟨Z1924,Z6260,Z1924,Z1924⟩,⟨(R u121 Z2954 121),(R (R (R Z7283 u75 75) u104 104) u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4259 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4867 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1274 121),(R Z5631 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2254,(R Z6614 u108 108),Z2254,Z2254⟩,Z3333⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z5243 u117 117),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1585,(R (R Z5785 u117 117) u127 127),Z1585,Z1585⟩,⟨(R u16 Z2463 16),(R Z6841 u28 28),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3619⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z5357 u26 26) u90 90),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1761,Z6068,Z1761,Z1761⟩,⟨(R Z2743 u21 21),(R Z7039 u75 75),(R Z2743 u21 21),(R Z2743 u21 21)⟩,Z3824⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5459,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1973 u104 104),(R Z6362 u28 28),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7515,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R (R Z4297 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1389,Z5664,Z1389,Z1389⟩,⟨Z2319,(R Z6686 u104 104),Z2319,Z2319⟩,Z3386⟩,⟨⟨(R Z488 u78 78),Z5285,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1641,(R Z5858 u117 117),Z1641,Z1641⟩,⟨(R u121 Z2547 121),Z6871,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3677⟩,⟨⟨(R u16 (R u14 Z773 14) 16),(R (R Z5377 u26 26) u90 90),(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1814,Z6120,Z1814,Z1814⟩,⟨Z2825,(R Z7091 u108 108),Z2825,Z2825⟩,Z3873⟩,⟨⟨(R Z1102 u30 30),(R Z5498 u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2018 71),(R Z6410 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z7593 u28 28) u108 108),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R Z4498 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31420 ok31420)
